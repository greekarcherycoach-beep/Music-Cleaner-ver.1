#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]
use calamine::{open_workbook_auto, Reader};
use eframe::egui::{self, RichText};
use lofty::{Accessor, AudioFile, Tag, TaggedFileExt};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{mpsc, Arc};
use std::{fs, thread};
use unicode_normalization::UnicodeNormalization;
use walkdir::WalkDir;

const Q: &str = "_Διπλότυπα_καραντίνα";
const BK: &str = "_Αντίγραφα_ασφαλείας";
const ISS: [(&str, &str); 7] = [
    ("dup", "Αντίγραφο (n)"), ("bad", "Φθαρμένοι χαρακτήρες"), ("noart", "Χωρίς καλλιτέχνη / « - »"),
    ("va", "Various Artists"), ("sp", "Χωρίς κενό μετά την παύλα"), ("rev", "Αντίστροφη σειρά"), ("mb", "Πρόταση MusicBrainz (ελέγξτε)"),
];

const AUDIO: [&str; 8] = ["mp3", "flac", "m4a", "aac", "ogg", "opus", "wav", "wma"];
fn is_junk(p: &Path) -> bool {
    let n = p.file_name().map(|x| x.to_string_lossy().to_lowercase()).unwrap_or_default();
    matches!(n.as_str(), "thumbs.db" | "desktop.ini" | ".ds_store")
        || p.extension().map_or(false, |e| matches!(e.to_string_lossy().to_lowercase().as_str(), "url" | "nfo" | "sfv"))
}
fn has_suffix(n: &str) -> bool {
    let s = match n.rfind('.') { Some(d) => &n[..d], None => n };
    let b = s.as_bytes(); let l = b.len();
    l > 4 && b[l - 1] == b')' && b[l - 3] == b'(' && b[l - 2].is_ascii_digit() && b[l - 4] == b' '
}
fn mb_lookup(title: &str) -> Option<String> {
    let q = format!("recording:\"{}\"", title.replace('"', ""));
    let j: serde_json::Value = ureq::get("https://musicbrainz.org/ws/2/recording")
        .set("User-Agent", "mp3-katharismos/1.0").query("fmt", "json").query("limit", "10").query("query", &q)
        .call().ok()?.into_json().ok()?;
    let mut found: Vec<String> = vec![];
    for r in j["recordings"].as_array()? {
        if r["score"].as_i64().unwrap_or(0) < 95 || key(r["title"].as_str().unwrap_or("")) != key(title) { continue; }
        let a: String = r["artist-credit"].as_array().map(|v| v.iter().map(|c| format!("{}{}", c["name"].as_str().unwrap_or(""), c["joinphrase"].as_str().unwrap_or(""))).collect()).unwrap_or_default();
        if !a.is_empty() && !va(&a) { found.push(a); }
    }
    let k: HashSet<String> = found.iter().map(|x| key(x)).collect();
    if k.len() == 1 { found.into_iter().next() } else { None }
}

#[derive(Clone, Default)]
struct F { path: PathBuf, name: String, size: u64, br: u32, secs: u32, title: String, artist: String, h1: String, h2: String, root: usize, mt: u64 }
#[derive(Clone, Copy, PartialEq)]
enum S { N, K, D }
#[derive(Clone)]
struct It { f: usize, s: S, pre: S, same: bool, cmp: u8 }
struct Row { f: usize, iss: Vec<&'static str>, del: bool, orig: Option<usize>, nn: String, ext: String, on: bool, tag: bool, unc: bool, cmp: u8, done: bool }
#[derive(Default)]
struct Data { files: Vec<F>, ga: Vec<Vec<It>>, gb: Vec<Vec<It>>, gc: Vec<Vec<It>>, gd: Vec<Vec<It>>, rows: Vec<Row>, junk: Vec<(PathBuf, u64)> }
#[derive(Clone, Default)]
struct Xl { a: Vec<Vec<(String, bool)>>, b: Vec<Vec<String>> }

fn nfc(s: &str) -> String { s.nfc().collect() }
fn key(s: &str) -> String { nfc(s).to_lowercase().split_whitespace().collect::<Vec<_>>().join(" ") }
fn va(s: &str) -> bool { s.to_lowercase().contains("various artists") }
fn bad(s: &str) -> bool { s.contains('?') || s.contains('\u{FFFD}') }
fn parts(s: &str) -> Vec<String> {
    let t = s.to_lowercase().replace(" feat. ", ",").replace(" ft. ", ",").replace(" and ", ",").replace([';', '&'], ",");
    t.split(',').map(|x| x.trim().to_string()).filter(|x| !x.is_empty()).collect()
}
fn fix_sp(s: &str) -> String {
    let c: Vec<char> = s.chars().collect();
    let (mut o, mut i) = (String::new(), 0);
    while i < c.len() {
        if c[i] == '-' {
            let prev = i > 0 && c[i - 1] == ' ';
            let next = i + 1 < c.len() && c[i + 1] == ' ';
            let pw = i > 0 && !c[i - 1].is_whitespace() && c[i - 1] != '-';
            let nw = i + 1 < c.len() && !c[i + 1].is_whitespace() && c[i + 1] != '-';
            if prev && nw { o.push_str("- "); i += 1; continue; }
            if pw && next { o.push_str(" -"); i += 1; continue; }
        }
        o.push(c[i]); i += 1;
    }
    o
}

fn read_info(p: &Path) -> F {
    let mut f = F { path: p.into(), name: nfc(&p.file_name().unwrap().to_string_lossy()), size: fs::metadata(p).map(|m| m.len()).unwrap_or(0), ..Default::default() };
    f.mt = fs::metadata(p).and_then(|m| m.modified()).ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map(|d| d.as_secs()).unwrap_or(0);
    if let Ok(t) = lofty::read_from_path(p) {
        let pr = t.properties();
        f.br = pr.audio_bitrate().unwrap_or(0);
        f.secs = pr.duration().as_secs() as u32;
        if let Some(tag) = t.primary_tag().or_else(|| t.first_tag()) {
            f.title = tag.title().map(|x| x.to_string()).unwrap_or_default();
            f.artist = tag.artist().map(|x| x.to_string()).unwrap_or_default();
        }
    }
    f
}

fn hashes(p: &Path) -> (String, String) {
    let Ok(b) = fs::read(p) else { return Default::default() };
    let g = |i: usize| (b[i] & 127) as usize;
    let mut s = if b.len() > 10 && &b[..3] == b"ID3" { 10 + ((g(6) << 21) | (g(7) << 14) | (g(8) << 7) | g(9)) } else { 0 };
    let mut e = b.len();
    if e > 128 && &b[e - 128..e - 125] == b"TAG" { e -= 128; }
    s = s.min(e);
    (blake3::hash(&b).to_hex().to_string(), blake3::hash(&b[s..e]).to_hex().to_string())
}

fn load_xlsx(p: &Path) -> Result<Xl, String> {
    let mut wb = open_workbook_auto(p).map_err(|e| e.to_string())?;
    let names = wb.sheet_names().to_vec();
    let pick = |want: &str, fb: usize| names.iter().find(|n| nfc(n).trim() == want).cloned().or_else(|| names.get(fb).cloned()).ok_or("Λείπει φύλλο".to_string());
    let (na, nb) = (pick("Ακριβή αντίγραφα", 1)?, pick("Εκδόσεις", 2)?);
    let mut xl = Xl::default();
    let mut order: HashMap<String, usize> = HashMap::new();
    for r in wb.worksheet_range(&na).map_err(|e| e.to_string())?.rows().skip(1) {
        if r.len() < 3 { continue; }
        let (g, n, a) = (r[0].to_string(), nfc(&r[1].to_string()), r[2].to_string().to_lowercase());
        if n.is_empty() { continue; }
        let i = *order.entry(g).or_insert_with(|| { xl.a.push(vec![]); xl.a.len() - 1 });
        xl.a[i].push((n, a.starts_with("κρ")));
    }
    order.clear();
    for r in wb.worksheet_range(&nb).map_err(|e| e.to_string())?.rows().skip(1) {
        if r.len() < 2 { continue; }
        let (g, n) = (r[0].to_string(), nfc(&r[1].to_string()));
        let i = *order.entry(g).or_insert_with(|| { xl.b.push(vec![]); xl.b.len() - 1 });
        xl.b[i].push(n);
    }
    Ok(xl)
}

fn analyze(i: usize, files: &[F], idx: &HashMap<String, Vec<usize>>, arts: &HashSet<String>) -> Option<Row> {
    let f = &files[i];
    let dot = f.name.rfind('.').filter(|&d| d > 0)?;
    let ext = f.name[dot..].to_string();
    let mut s = f.name[..dot].to_string();
    let b = s.as_bytes();
    let n = b.len();
    if n > 4 && b[n - 1] == b')' && b[n - 3] == b'(' && b[n - 2].is_ascii_digit() && b[n - 2] != b'0' && b[n - 4] == b' ' {
        let base = s[..n - 4].to_string();
        let o = idx.get(&format!("{base}{ext}")).and_then(|v| v.iter().find(|&&x| x != i)).copied();
        return Some(Row { f: i, iss: vec!["dup"], del: o.is_some(), orig: o, nn: base, ext, on: true, tag: false, unc: false, cmp: 0, done: false });
    }
    let ta = if bad(&f.artist) { "" } else { f.artist.as_str() };
    let tt = if bad(&f.title) { "" } else { f.title.as_str() };
    let (mut iss, mut unc) = (vec![], false);
    if bad(&s) { iss.push("bad"); if !ta.is_empty() && !tt.is_empty() { s = format!("{tt} - {ta}"); } else { unc = true; } }
    let s2 = fix_sp(&s);
    if s2 != s { if !iss.contains(&"bad") { iss.push("sp"); } s = s2; }
    if !s.contains(" - ") {
        iss.push("noart");
        if !ta.is_empty() && !va(ta) { s = format!("{s} - {ta}"); } else { unc = true; }
    } else {
        let (fi, li) = (s.find(" - ").unwrap(), s.rfind(" - ").unwrap());
        let (l1, r1, l2, r2) = (s[..fi].to_string(), s[fi + 3..].to_string(), s[..li].to_string(), s[li + 3..].to_string());
        let ina = |x: &str| arts.contains(&key(x)) || parts(x).iter().any(|y| arts.contains(&key(y)));
        let m = |x: &str, k: &str| key(x) == k || parts(x).iter().any(|y| key(y) == k);
        let (mut rev, mut dec) = (false, false);
        if !ta.is_empty() && !va(ta) {
            let k = key(ta);
            if m(&r2, &k) { dec = true; } else if m(&l1, &k) { rev = true; dec = true; }
        }
        if !dec {
            if va(&l1) && !va(&r2) { rev = true; } else if va(&r2) {} else if ina(&l1) && !ina(&r2) { rev = true; }
        }
        let (title, artist) = if rev { iss.push("rev"); s = format!("{r1} - {l1}"); (r1, l1) } else { (l2, r2) };
        if va(&artist) {
            iss.push("va");
            if !ta.is_empty() && !va(ta) { s = format!("{title} - {ta}"); } else { unc = true; }
        }
    }
    if iss.is_empty() { return None; }
    Some(Row { f: i, iss, del: false, orig: None, nn: s, ext, on: !unc, tag: false, unc, cmp: 0, done: false })
}

fn scan(roots: Vec<PathBuf>, xl: Xl, prog: Arc<AtomicUsize>, total: Arc<AtomicUsize>) -> Data {
    let all: Vec<PathBuf> = roots.iter().flat_map(|root| WalkDir::new(root).into_iter()
        .filter_entry(|e| { let n = e.file_name().to_string_lossy(); !(e.file_type().is_dir() && (n == Q || n == BK)) })
        .filter_map(|e| e.ok())
        .filter(|e| e.file_type().is_file())
        .map(|e| e.into_path())).collect();
    let mut all = all; all.sort(); all.dedup();
    let paths: Vec<PathBuf> = all.iter().filter(|p| p.extension().map_or(false, |x| AUDIO.iter().any(|a| x.eq_ignore_ascii_case(a)))).cloned().collect();
    let junk: Vec<(PathBuf, u64)> = all.iter().filter(|p| is_junk(p)).map(|p| (p.clone(), fs::metadata(p).map(|m| m.len()).unwrap_or(0))).collect();
    let rank = |p: &Path| roots.iter().position(|r| p.starts_with(r)).unwrap_or(99);
    total.store(paths.len() * 2, Relaxed);
    prog.store(0, Relaxed);
    let mut files: Vec<F> = paths.par_iter().map(|p| { prog.fetch_add(1, Relaxed); read_info(p) }).collect();
    files.iter_mut().for_each(|f| f.root = rank(&f.path));
    let mut idx: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, f) in files.iter().enumerate() { idx.entry(f.name.clone()).or_default().push(i); }
    for v in idx.values_mut() { v.sort_by_key(|&i| (rank(&files[i].path), files[i].path.components().count(), files[i].path.clone())); }
    let mut ga = vec![];
    for g in &xl.a {
        let mut order: Vec<&String> = vec![];
        let mut role: HashMap<&String, (u32, u32)> = HashMap::new();
        for (n, k) in g { let r = role.entry(n).or_insert_with(|| { order.push(n); (0, 0) }); if *k { r.0 += 1 } else { r.1 += 1 } }
        let mut items: Vec<It> = vec![];
        for n in order {
            let (k, d) = role[n];
            let ps = idx.get(n).cloned().unwrap_or_default();
            let np = ps.len() as u32;
            for (j, f) in ps.into_iter().enumerate() {
                let s = if k > 0 && d == 0 { S::K } else if d > 0 && k == 0 { if np <= d { S::D } else { S::N } } else if j == 0 { S::K } else { S::D };
                items.push(It { f, s, pre: s, same: k > 0 && d > 0 && np > 1, cmp: 0 });
            }
        }
        if !items.iter().any(|x| x.pre == S::K) { items.iter_mut().for_each(|x| { x.pre = S::N; x.s = S::N; }); }
        if !items.is_empty() { ga.push(items); }
    }
    let gb: Vec<Vec<It>> = xl.b.iter().map(|g| {
        let mut seen = HashSet::new();
        g.iter().filter(|n| seen.insert((*n).clone())).flat_map(|n| idx.get(n).cloned().unwrap_or_default())
            .map(|f| It { f, s: S::N, pre: S::N, same: false, cmp: 0 }).collect::<Vec<_>>()
    }).filter(|g| g.len() > 1).collect();
    let mut arts = HashSet::new();
    for f in &files { if !f.artist.is_empty() && !va(&f.artist) && !bad(&f.artist) { arts.insert(key(&f.artist)); parts(&f.artist).iter().for_each(|p| { arts.insert(key(p)); }); } }
    let mut rows: Vec<Row> = (0..files.len()).filter_map(|i| analyze(i, &files, &idx, &arts)).collect();
    let mut need: HashSet<usize> = ga.iter().flatten().map(|x| x.f).collect();
    for r in &rows { if let Some(o) = r.orig { need.insert(r.f); need.insert(o); } }
    let need: Vec<usize> = need.into_iter().collect();
    total.store(files.len() + need.len(), Relaxed);
    let hs: Vec<(usize, (String, String))> = need.par_iter().map(|&i| { prog.fetch_add(1, Relaxed); (i, hashes(&files[i].path)) }).collect();
    for (i, (a, b)) in hs { files[i].h1 = a; files[i].h2 = b; }
    let cmp = |a: &F, b: &F| if a.h1.is_empty() { 3 } else if a.h1 == b.h1 { 1 } else if a.h2 == b.h2 { 2 } else { 3 };
    for g in ga.iter_mut() {
        if let Some(k) = g.iter().find(|x| x.pre == S::K).map(|x| x.f) {
            for x in g.iter_mut() { if x.f != k { x.cmp = cmp(&files[x.f], &files[k]); if x.same && x.cmp == 3 { x.pre = S::N; x.s = S::N; } } }
        }
    }
    for r in rows.iter_mut() { if let Some(o) = r.orig { r.cmp = cmp(&files[r.f], &files[o]); if r.cmp == 3 { r.on = false; } } }
    let mut by_size: HashMap<u64, Vec<usize>> = HashMap::new();
    for (i, f) in files.iter().enumerate() { if f.size > 0 { by_size.entry(f.size).or_default().push(i); } }
    let cand: Vec<usize> = by_size.values().filter(|v| v.len() > 1).flatten().copied().filter(|&i| files[i].h1.is_empty()).collect();
    total.fetch_add(cand.len(), Relaxed);
    let hs2: Vec<(usize, (String, String))> = cand.par_iter().map(|&i| { prog.fetch_add(1, Relaxed); (i, hashes(&files[i].path)) }).collect();
    for (i, (a, b)) in hs2 { files[i].h1 = a; files[i].h2 = b; }
    let mut by_h: HashMap<String, Vec<usize>> = HashMap::new();
    for v in by_size.values().filter(|v| v.len() > 1) { for &i in v { if !files[i].h1.is_empty() { by_h.entry(files[i].h1.clone()).or_default().push(i); } } }
    let mut gc: Vec<Vec<It>> = by_h.into_values().filter(|v| v.len() > 1).map(|mut v| {
        v.sort_by_key(|&i| (rank(&files[i].path), has_suffix(&files[i].name), files[i].path.components().count(), files[i].path.clone()));
        v.into_iter().enumerate().map(|(j, f)| { let s = if j == 0 { S::K } else { S::D }; It { f, s, pre: s, same: false, cmp: 1 } }).collect()
    }).collect();
    gc.sort_by_key(|g| files[g[0].f].path.clone());
    let mut by_t: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, f) in files.iter().enumerate() { if !f.title.is_empty() && !f.artist.is_empty() { by_t.entry(format!("{}|{}", key(&f.title), key(&f.artist))).or_default().push(i); } }
    let mut gd: Vec<Vec<It>> = by_t.into_values()
        .filter(|v| v.len() > 1 && !v.iter().all(|&i| !files[i].h1.is_empty() && files[i].h1 == files[v[0]].h1))
        .map(|mut v| {
            v.sort_by_key(|&i| (std::cmp::Reverse(files[i].br), std::cmp::Reverse(files[i].size)));
            v.into_iter().enumerate().map(|(j, f)| { let s = if j == 0 { S::K } else { S::N }; It { f, s, pre: s, same: false, cmp: 0 } }).collect()
        }).collect();
    gd.sort_by_key(|g| key(&files[g[0].f].title));
    Data { files, ga, gb, gc, gd, rows, junk }
}

fn quarantine(root: &Path, p: &Path, base: &str, mv: bool) -> std::io::Result<PathBuf> {
    let to = root.join(base).join(p.strip_prefix(root).unwrap_or(p));
    fs::create_dir_all(to.parent().unwrap())?;
    if mv { if fs::rename(p, &to).is_err() { fs::copy(p, &to)?; fs::remove_file(p)?; } } else { fs::copy(p, &to)?; }
    Ok(to)
}

fn write_tags(p: &Path, title: &str, artist: &str) -> Result<(), String> {
    let mut tf = lofty::read_from_path(p).map_err(|e| e.to_string())?;
    if tf.primary_tag().is_none() { let t = tf.primary_tag_type(); tf.insert_tag(Tag::new(t)); }
    let tag = tf.primary_tag_mut().ok_or("Δεν υπάρχει tag")?;
    tag.set_title(title.to_string());
    tag.set_artist(artist.to_string());
    tf.save_to_path(p).map_err(|e| e.to_string())
}

struct App {
    roots: Vec<PathBuf>, vf: usize, side: bool, fsel: HashSet<PathBuf>, fsub: bool, fq: String, rule: u8, pat: String, thr_br: u32, q_br: u32, q_sec: u32, xl: Xl, xl_name: String, data: Data, tab: usize, q: String, flt: String, status: String,
    rx: Option<mpsc::Receiver<Data>>, prog: Arc<AtomicUsize>, total: Arc<AtomicUsize>,
    undo: Vec<(PathBuf, PathBuf)>, log: Vec<Vec<String>>, perm: bool,
    qsel: HashSet<usize>, jsel: HashSet<usize>, qflt: u8, ask: u8,
    mb_rx: Option<mpsc::Receiver<(usize, String, Option<String>)>>, mb_total: usize, mb_done: usize, mb_found: usize,
}

impl App {
    fn new(cc: &eframe::CreationContext) -> Self {
        let mut fd = egui::FontDefinitions::default();
        if let Ok(b) = fs::read("C:\\Windows\\Fonts\\segoeui.ttf") {
            fd.font_data.insert("seg".into(), egui::FontData::from_owned(b));
            fd.families.get_mut(&egui::FontFamily::Proportional).unwrap().insert(0, "seg".into());
        }
        cc.egui_ctx.set_fonts(fd);
        App { roots: vec![], vf: usize::MAX, side: false, fsel: HashSet::new(), fsub: true, fq: String::new(), rule: 0, pat: String::new(), thr_br: 192, q_br: 128, q_sec: 45, xl: Xl::default(), xl_name: String::new(), data: Data::default(), tab: 0, q: String::new(), flt: "all".into(), status: "Επιλέξτε φάκελο μουσικής.".into(),
              rx: None, prog: Arc::new(AtomicUsize::new(0)), total: Arc::new(AtomicUsize::new(1)), undo: vec![], log: vec![], perm: false, qsel: HashSet::new(), jsel: HashSet::new(), qflt: 9, ask: 0, mb_rx: None, mb_total: 0, mb_done: 0, mb_found: 0 }
    }
    fn start_scan(&mut self) {
        if self.roots.is_empty() { return; }
        let root = self.roots.clone();
        let (tx, rx) = mpsc::channel();
        let (xl, p, t) = (self.xl.clone(), self.prog.clone(), self.total.clone());
        t.store(1, Relaxed); p.store(0, Relaxed);
        thread::spawn(move || { let _ = tx.send(scan(root, xl, p, t)); });
        self.rx = Some(rx);
        self.status = "Σάρωση…".into();
    }
    fn selected_dels(&self) -> Vec<usize> {
        let mut v: Vec<usize> = vec![];
        for g in self.data.ga.iter().chain(self.data.gb.iter()).chain(self.data.gc.iter()).chain(self.data.gd.iter()) { for x in g { if x.s == S::D { v.push(x.f); } } }
        v.extend(self.qsel.iter().copied());
        for r in &self.data.rows { if r.on && r.del && !r.done { v.push(r.f); } }
        v.sort(); v.dedup(); v
    }
    fn execute(&mut self) {
        if self.roots.is_empty() { return; }
        if self.data.ga.iter().chain(self.data.gb.iter()).chain(self.data.gc.iter()).chain(self.data.gd.iter()).any(|g| !g.is_empty() && g.iter().all(|x| x.s == S::D)) {
            self.status = "Σε κάποια ομάδα έχουν επιλεγεί για διαγραφή ΟΛΑ τα αρχεία. Αφήστε ένα «Κράτα».".into();
            return;
        }
        let (mut ok, mut er) = (0, 0);
        self.log = vec![vec!["Ενέργεια".into(), "Από".into(), "Σε".into(), "Σημείωση".into()]];
        let dels = self.selected_dels();
        let mut gone: HashSet<usize> = HashSet::new();
        for i in dels {
            let p = self.data.files[i].path.clone();
            let r = if self.perm { fs::remove_file(&p).map(|_| None) } else { quarantine(&self.root_of(&p), &p, Q, true).map(Some) };
            match r {
                Ok(to) => { ok += 1; gone.insert(i); self.log.push(vec![if self.perm { "Διαγραφή" } else { "Καραντίνα" }.into(), p.display().to_string(), to.as_ref().map(|t| t.display().to_string()).unwrap_or_default(), "".into()]);
                            if let Some(t) = to { self.undo.push((p, t)); } }
                Err(e) => { er += 1; self.log.push(vec!["Σφάλμα".into(), p.display().to_string(), "".into(), e.to_string()]); }
            }
        }
        let js: Vec<usize> = self.jsel.iter().copied().collect();
        let mut jfail: HashSet<usize> = HashSet::new();
        for j in js {
            let p = self.data.junk[j].0.clone();
            let r = if self.perm { fs::remove_file(&p).map(|_| None::<PathBuf>) } else { quarantine(&self.root_of(&p), &p, Q, true).map(Some) };
            match r {
                Ok(to) => { ok += 1; self.log.push(vec!["Άχρηστο".into(), p.display().to_string(), "".into(), "".into()]); if let Some(t) = to { self.undo.push((p, t)); } }
                Err(e) => { er += 1; jfail.insert(j); self.log.push(vec!["Σφάλμα".into(), p.display().to_string(), "".into(), e.to_string()]); }
            }
        }
        { let js = std::mem::take(&mut self.jsel); let mut k = 0; self.data.junk.retain(|_| { let keep = !js.contains(&k) || jfail.contains(&k); k += 1; keep }); }
        for ri in 0..self.data.rows.len() {
            let r = &self.data.rows[ri];
            if !r.on || r.del || r.done { continue; }
            let (fi, nn, ext, tag) = (r.f, r.nn.trim().to_string(), r.ext.clone(), r.tag);
            let p = self.data.files[fi].path.clone();
            let rt = self.root_of(&p);
            let res: Result<(), String> = (|| {
                if nn.is_empty() || nn.chars().any(|c| "<>:\"/\\|?*".contains(c) || c.is_control()) { return Err("μη έγκυρο όνομα".into()); }
                let newp = p.with_file_name(format!("{nn}{ext}"));
                if tag {
                    let li = nn.rfind(" - ").filter(|&l| l > 0 && l + 3 < nn.len()).ok_or("χρειάζεται «Τίτλος - Καλλιτέχνης» για τα tags")?;
                    quarantine(&rt, &p, BK, false).map_err(|e| e.to_string())?;
                    write_tags(&p, &nn[..li], &nn[li + 3..])?;
                }
                if newp != p {
                    if newp.exists() { return Err("υπάρχει ήδη αρχείο με αυτό το όνομα".into()); }
                    fs::rename(&p, &newp).map_err(|e| e.to_string())?;
                    self.undo.push((p.clone(), newp.clone()));
                    let f = &mut self.data.files[fi];
                    f.name = nfc(&format!("{nn}{ext}")); f.path = newp;
                }
                Ok(())
            })();
            match res {
                Ok(()) => { ok += 1; self.data.rows[ri].done = true; self.log.push(vec!["Διόρθωση".into(), p.display().to_string(), self.data.files[fi].path.display().to_string(), "".into()]); }
                Err(e) => { er += 1; self.log.push(vec!["Σφάλμα".into(), p.display().to_string(), "".into(), e]); }
            }
        }
        for g in self.data.ga.iter_mut().chain(self.data.gb.iter_mut()).chain(self.data.gc.iter_mut()).chain(self.data.gd.iter_mut()) { g.retain(|x| !gone.contains(&x.f)); }
        self.qsel.retain(|i| !gone.contains(i));
        for r in self.data.rows.iter_mut() { if gone.contains(&r.f) { r.done = true; } }
        self.status = format!("Ολοκληρώθηκε: {ok} ενέργειες, {er} σφάλματα.");
    }
    fn undo_all(&mut self) {
        let mut n = 0;
        while let Some((from, to)) = self.undo.pop() {
            if to.exists() && !from.exists() {
                if let Some(d) = from.parent() { let _ = fs::create_dir_all(d); }
                if fs::rename(&to, &from).is_ok() { n += 1; }
            }
        }
        self.status = format!("Αναίρεση: {n} αρχεία επαναφέρθηκαν. Κάντε νέα σάρωση. (Οι αλλαγές tags επαναφέρονται από το «{BK}».)");
    }
    fn export(&self) {
        if let Some(p) = rfd::FileDialog::new().set_file_name("καταγραφή.csv").save_file() {
            let s: String = self.log.iter().map(|r| r.iter().map(|c| format!("\"{}\"", c.replace('"', "\"\""))).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join("\r\n");
            let _ = fs::write(p, format!("\u{FEFF}{s}"));
        }
    }
}

fn in_sel(fsel: &HashSet<PathBuf>, sub: bool, p: &Path) -> bool {
    fsel.iter().any(|f| if sub { p.starts_with(f) } else { p.parent() == Some(f.as_path()) })
}
fn qcat(f: &F, tb: u32, ts: u32) -> Option<u8> { if f.size == 0 || f.br == 0 { Some(2) } else if f.secs < ts { Some(1) } else if f.br < tb { Some(0) } else { None } }

fn reveal(p: &Path) { let _ = opener::reveal(p); }

impl eframe::App for App {
    fn update(&mut self, ctx: &egui::Context, _: &mut eframe::Frame) {
        if let Some(rx) = &self.rx {
            if let Ok(d) = rx.try_recv() {
                self.status = format!("{} αρχεία ήχου · Α:{} Β:{} ομάδες · {} ομάδες ίδιων αρχείων · {} ίδια τραγούδια · {} προτάσεις ονομάτων · {} άχρηστα", d.files.len(), d.ga.len(), d.gb.len(), d.gc.len(), d.gd.len(), d.rows.len(), d.junk.len());
                self.data = d; self.rx = None; self.qsel.clear(); self.jsel.clear(); self.fsel.clear();
            } else {
                let (p, t) = (self.prog.load(Relaxed), self.total.load(Relaxed).max(1));
                self.status = format!("Επεξεργασία {p}/{t}…");
                ctx.request_repaint_after(std::time::Duration::from_millis(100));
            }
        }
        if let Some(rx) = self.mb_rx.take() {
            let mut fin = false;
            loop {
                match rx.try_recv() {
                    Ok((i, t, r)) => { self.mb_done += 1; if let Some(a) = r { let row = &mut self.data.rows[i]; row.nn = format!("{t} - {a}"); row.unc = false; row.tag = true; row.iss.push("mb"); self.mb_found += 1; } }
                    Err(mpsc::TryRecvError::Empty) => break,
                    Err(_) => { fin = true; break; }
                }
            }
            self.status = format!("MusicBrainz {}/{} · {} προτάσεις{}", self.mb_done, self.mb_total, self.mb_found, if fin { " — τέλος. Ελέγξτε και επιλέξτε." } else { "" });
            if !fin { self.mb_rx = Some(rx); ctx.request_repaint_after(std::time::Duration::from_millis(300)); }
        }
        egui::TopBottomPanel::top("top").show(ctx, |ui| {
            ui.horizontal_wrapped(|ui| {
                if ui.button("Προσθήκη φακέλων…").clicked() { if let Some(v) = rfd::FileDialog::new().pick_folders() { for p in v { if !self.roots.contains(&p) { self.roots.push(p); } } } }
                if ui.button("Φόρτωση xlsx…").clicked() {
                    if let Some(p) = rfd::FileDialog::new().add_filter("Excel", &["xlsx"]).pick_file() {
                        match load_xlsx(&p) { Ok(x) => { self.xl_name = p.file_name().unwrap().to_string_lossy().into(); self.xl = x; } Err(e) => self.status = format!("Σφάλμα xlsx: {e}") }
                    }
                }
                if ui.add_enabled(!self.roots.is_empty() && self.rx.is_none(), egui::Button::new("Σάρωση")).clicked() { self.start_scan(); }
                ui.label(if self.xl_name.is_empty() { "χωρίς xlsx".to_string() } else { self.xl_name.clone() });
            });
            ui.horizontal(|ui| {
                for (i, n) in ["Α. Αντίγραφα (xlsx)", "Β. Εκδόσεις (xlsx)", "Ίδια αρχεία (αυτόματα)", "Ίδιο τραγούδι", "Διόρθωση ονομάτων / tags", "Ποιότητα & άχρηστα"].iter().enumerate() { ui.selectable_value(&mut self.tab, i, *n); }
                ui.label("Αναζήτηση:"); ui.text_edit_singleline(&mut self.q);
                ui.toggle_value(&mut self.side, "Μαζικές ενέργειες ανά φάκελο");
            });
            ui.horizontal_wrapped(|ui| {
                let mut rm = None;
                for (i, r) in self.roots.iter().enumerate() { if ui.small_button(format!("× {}", r.display())).on_hover_text("Αφαίρεση από τη λίστα").clicked() { rm = Some(i); } }
                if let Some(i) = rm { self.roots.remove(i); self.vf = usize::MAX; }
                if self.roots.len() > 1 {
                    let cur = if self.vf == usize::MAX { "Όλοι οι φάκελοι".to_string() } else { self.roots.get(self.vf).map(|r| r.display().to_string()).unwrap_or_default() };
                    egui::ComboBox::from_label("Προβολή").selected_text(cur).show_ui(ui, |ui| {
                        ui.selectable_value(&mut self.vf, usize::MAX, "Όλοι οι φάκελοι");
                        for (i, r) in self.roots.iter().enumerate() { ui.selectable_value(&mut self.vf, i, r.display().to_string()); }
                    });
                }
            });
            ui.label(&self.status);
        });
        let sd = self.selected_dels(); let ndel = sd.len();
        let freed: u64 = sd.iter().map(|&i| self.data.files[i].size).sum::<u64>() + self.jsel.iter().map(|&j| self.data.junk[j].1).sum::<u64>();
        egui::TopBottomPanel::bottom("bot").show(ctx, |ui| {
            ui.horizontal_wrapped(|ui| {
                ui.label(format!("{ndel} αρχεία · {:.2} GB", freed as f64 / 1073741824.0));
                ui.checkbox(&mut self.perm, "Οριστική διαγραφή (αντί καραντίνας)");
                if ui.add_enabled(!self.roots.is_empty(), egui::Button::new("Εκτέλεση")).clicked() { self.ask = 1; }
                if ui.add_enabled(!self.undo.is_empty(), egui::Button::new("Αναίρεση")).clicked() { self.undo_all(); }
                if ui.add_enabled(!self.log.is_empty(), egui::Button::new("Εξαγωγή καταγραφής")).clicked() { self.export(); }
                if ui.button("Άνοιγμα φακέλων επιλεγμένων").clicked() {
                    let mut seen = HashSet::new();
                    for i in self.selected_dels().into_iter().take(40) {
                        let p = &self.data.files[i].path;
                        if seen.insert(p.parent().map(|x| x.to_path_buf())) && seen.len() <= 8 { reveal(p); }
                    }
                }
                if ui.button("Φάκελοι καραντίνας").clicked() { for r in &self.roots { let q = r.join(Q); if q.exists() { let _ = opener::open(q); } } }
                if ui.button("Άδειοι φάκελοι").clicked() { self.empty_dirs(); }
                if ui.button("Επαναφορά καραντίνας").clicked() { self.restore_q(); }
                if ui.button("Άδειασμα καραντίνας").clicked() { self.ask = 2; }
            });
        });
        if self.side { egui::SidePanel::right("fold").resizable(true).default_width(340.0).show(ctx, |ui| { egui::ScrollArea::vertical().show(ui, |ui| { self.folder_panel(ui); }); }); }
        egui::CentralPanel::default().show(ctx, |ui| {
            let q = self.q.to_lowercase();
            if self.tab < 4 {
                let vf = self.vf;
                let d = &mut self.data;
                let (files, groups) = (&d.files, match self.tab { 0 => &mut d.ga, 1 => &mut d.gb, 2 => &mut d.gc, _ => &mut d.gd });
                let mut lines: Vec<(usize, usize)> = vec![];
                for (gi, g) in groups.iter().enumerate() {
                    if !q.is_empty() && !g.iter().any(|x| files[x.f].name.to_lowercase().contains(&q)) { continue; }
                    if vf != usize::MAX && !g.iter().any(|x| files[x.f].root == vf) { continue; }
                    lines.push((gi, usize::MAX));
                    for ii in 0..g.len() { lines.push((gi, ii)); }
                }
                egui::ScrollArea::vertical().auto_shrink([false; 2]).show_rows(ui, 24.0, lines.len(), |ui, range| {
                    for li in range {
                        let (gi, ii) = lines[li];
                        if ii == usize::MAX { ui.label(RichText::new(format!("Ομάδα {} · {} αρχεία", gi + 1, groups[gi].len())).weak()); continue; }
                        let (mxb, mxs) = (groups[gi].iter().map(|x| files[x.f].br).max().unwrap_or(0), groups[gi].iter().map(|x| files[x.f].size).max().unwrap_or(0));
                        let it = &mut groups[gi][ii];
                        let f = &files[it.f];
                        ui.horizontal(|ui| {
                            ui.selectable_value(&mut it.s, S::K, "Κράτα");
                            ui.selectable_value(&mut it.s, S::D, "Διαγραφή");
                            ui.selectable_value(&mut it.s, S::N, "–");
                            let mut t = RichText::new(format!("{} kbps · {:.2} MB · {}:{:02}", f.br, f.size as f64 / 1048576.0, f.secs / 60, f.secs % 60));
                            if f.br == mxb || f.size == mxs { t = t.strong(); }
                            ui.label(t);
                            ui.label(match it.cmp { 1 => "Πανομοιότυπο", 2 => "Ίδιος ήχος, άλλα tags", 3 => "Διαφορετικό περιεχόμενο", _ => "" });
                            if ui.small_button("Φάκελος").clicked() { reveal(&f.path); }
                            if ui.small_button("Άνοιγμα").clicked() { let _ = opener::open(&f.path); }
                            ui.label(&f.name).on_hover_text(f.path.display().to_string());
                        });
                    }
                });
            } else if self.tab == 4 {
                let cnt = |k: &str| self.data.rows.iter().filter(|r| !r.done && (k == "all" || r.iss.contains(&k))).count();
                ui.horizontal_wrapped(|ui| {
                    let all = format!("Όλα ({})", cnt("all"));
                    if ui.selectable_label(self.flt == "all", all).clicked() { self.flt = "all".into(); }
                    for (k, l) in ISS { if ui.selectable_label(self.flt == k, format!("{l} ({})", cnt(k))).clicked() { self.flt = k.into(); } }
                });
                let flt = self.flt.clone();
                let vis: Vec<usize> = (0..self.data.rows.len()).filter(|&i| { let r = &self.data.rows[i]; !r.done && (self.vf == usize::MAX || self.data.files[r.f].root == self.vf) && (flt == "all" || r.iss.contains(&flt.as_str())) && (q.is_empty() || self.data.files[r.f].name.to_lowercase().contains(&q) || r.nn.to_lowercase().contains(&q)) }).collect();
                ui.horizontal(|ui| {
                    if ui.button("Επιλογή ορατών").clicked() { for &i in &vis { self.data.rows[i].on = true; } }
                    if ui.button("Αποεπιλογή ορατών").clicked() { for &i in &vis { self.data.rows[i].on = false; } }
                    if ui.add_enabled(self.mb_rx.is_none(), egui::Button::new("Εύρεση καλλιτεχνών (MusicBrainz)")).clicked() { self.mb_start(); }
                    if ui.button("Μόνο σίγουρες").clicked() { for &i in &vis { let r = &mut self.data.rows[i]; r.on = !r.unc && r.cmp != 3; } }
                });
                let d = &mut self.data;
                egui::ScrollArea::vertical().auto_shrink([false; 2]).show_rows(ui, 26.0, vis.len(), |ui, range| {
                    for vi in range {
                        let r = &mut d.rows[vis[vi]];
                        let f = &d.files[r.f];
                        ui.horizontal(|ui| {
                            ui.checkbox(&mut r.on, "");
                            ui.label(r.iss.iter().map(|k| ISS.iter().find(|x| x.0 == *k).unwrap().1).collect::<Vec<_>>().join(", "));
                            if r.del {
                                ui.label(format!("Διαγραφή αντιγράφου: {}", f.name));
                                ui.label(match r.cmp { 1 => "Πανομοιότυπο", 2 => "Ίδιος ήχος, άλλα tags", 3 => "Διαφορετικό περιεχόμενο", _ => "" });
                            } else {
                                ui.label(&f.name);
                                ui.label("→");
                                if ui.add(egui::TextEdit::singleline(&mut r.nn).desired_width(340.0)).changed() {
                                    r.on = true;
                                    if r.iss.iter().any(|k| ["va", "noart", "bad"].contains(k)) { r.tag = true; }
                                }
                                ui.checkbox(&mut r.tag, "tags");
                                if r.unc { ui.colored_label(egui::Color32::LIGHT_RED, "συμπληρώστε χειροκίνητα"); }
                            }
                            if ui.small_button("Φάκελος").clicked() { reveal(&f.path); }
                            if ui.small_button("Άνοιγμα").clicked() { let _ = opener::open(&f.path); }
                        });
                    }
                });
            } else { self.quality_ui(ui, &q); }
        });
        self.ask_window(ctx, ndel, freed);
    }
}

impl App {
    fn mb_start(&mut self) {
        let jobs: Vec<(usize, String)> = self.data.rows.iter().enumerate()
            .filter(|(_, r)| !r.done && r.unc && !r.del && (r.iss.contains(&"va") || r.iss.contains(&"noart")) && !r.iss.contains(&"mb"))
            .map(|(i, r)| (i, if r.iss.contains(&"va") { r.nn.rfind(" - ").map(|l| r.nn[..l].to_string()).unwrap_or(r.nn.clone()) } else { r.nn.clone() })).collect();
        if jobs.is_empty() { self.status = "Δεν υπάρχουν εκκρεμείς εγγραφές για αναζήτηση.".into(); return; }
        let (tx, rx) = mpsc::channel();
        self.mb_total = jobs.len(); self.mb_done = 0; self.mb_found = 0; self.mb_rx = Some(rx);
        thread::spawn(move || { for (i, t) in jobs { let r = mb_lookup(&t); if tx.send((i, t, r)).is_err() { break; } thread::sleep(std::time::Duration::from_millis(1100)); } });
    }
    fn each_group(&mut self, f: impl Fn(&mut Vec<It>, &[F]) -> bool) -> usize {
        let (q, vf) = (self.q.to_lowercase(), self.vf);
        let d = &mut self.data;
        let files = &d.files;
        let groups = match self.tab { 0 => &mut d.ga, 1 => &mut d.gb, 2 => &mut d.gc, _ => &mut d.gd };
        let mut n = 0;
        for g in groups.iter_mut() {
            if !q.is_empty() && !g.iter().any(|x| files[x.f].name.to_lowercase().contains(&q)) { continue; }
            if vf != usize::MAX && !g.iter().any(|x| files[x.f].root == vf) { continue; }
            if f(g, files) { n += 1; }
        }
        n
    }
    fn each_row(&mut self, f: impl Fn(&mut Row, &F)) -> usize {
        let (flt, q, vf) = (self.flt.clone(), self.q.to_lowercase(), self.vf);
        let d = &mut self.data;
        let files = &d.files;
        let mut n = 0;
        for r in d.rows.iter_mut() {
            let fl = &files[r.f];
            if r.done || (flt != "all" && !r.iss.contains(&flt.as_str())) || (vf != usize::MAX && fl.root != vf)
                || (!q.is_empty() && !fl.name.to_lowercase().contains(&q) && !r.nn.to_lowercase().contains(&q)) { continue; }
            f(r, fl); n += 1;
        }
        n
    }
    fn bulk_q2(&mut self, mode: u8) {
        let (vf, fl, p, q) = (self.vf, self.qflt, self.pat.to_lowercase(), self.q.to_lowercase());
        let mut n = 0;
        for (i, f) in self.data.files.iter().enumerate() {
            match qcat(f, self.q_br, self.q_sec) { Some(c) if fl == 9 || c == fl => {} _ => continue }
            if (vf != usize::MAX && f.root != vf) || (!q.is_empty() && !f.name.to_lowercase().contains(&q)) { continue; }
            if mode == 1 { if !p.is_empty() && f.path.to_string_lossy().to_lowercase().contains(&p) { self.qsel.insert(i); n += 1; } }
            else { if !self.qsel.remove(&i) { self.qsel.insert(i); } n += 1; }
        }
        if fl == 9 || fl == 3 {
            for (j, (pa, _)) in self.data.junk.iter().enumerate() {
                if vf != usize::MAX && self.roots.iter().position(|r| pa.starts_with(r)).unwrap_or(99) != vf { continue; }
                if mode == 1 { if !p.is_empty() && pa.to_string_lossy().to_lowercase().contains(&p) { self.jsel.insert(j); n += 1; } }
                else { if !self.jsel.remove(&j) { self.jsel.insert(j); } n += 1; }
            }
        }
        self.status = format!("{n} αρχεία επεξεργάστηκαν.");
    }
    fn file_panel(&mut self, ui: &mut egui::Ui) {
        ui.heading("Μαζικές επιλογές αρχείων");
        ui.add(egui::TextEdit::singleline(&mut self.pat).hint_text("Κείμενο στο όνομα ή τη διαδρομή…"));
        let has = !self.pat.is_empty();
        match self.tab {
            0..=3 => {
                let rules = ["Υψηλότερο bitrate", "Μεγαλύτερο μέγεθος", "Μεγαλύτερη διάρκεια", "Πιο πρόσφατο αρχείο", "Παλαιότερο αρχείο", "Όνομα χωρίς «(n)», ρηχότερος φάκελος"];
                egui::ComboBox::from_label("«Καλύτερο» κατά").selected_text(rules[self.rule as usize]).show_ui(ui, |ui| { for (i, r) in rules.iter().enumerate() { ui.selectable_value(&mut self.rule, i as u8, *r); } });
                let rule = self.rule;
                for del in [true, false] {
                    let label = if del { "Κράτα το καλύτερο · διαγραφή των υπολοίπων" } else { "Κράτα το καλύτερο · υπόλοιπα (–)" };
                    if ui.button(label).clicked() {
                        let n = self.each_group(move |g, files| {
                            if g.len() < 2 { return false; }
                            let key = |x: &It| { let f = &files[x.f]; match rule {
                                0 => (f.br as u64, f.size), 1 => (f.size, 0), 2 => (f.secs as u64, 0), 3 => (f.mt, 0), 4 => (u64::MAX - f.mt, 0),
                                _ => ((!has_suffix(&f.name)) as u64 * 1000 + 500u64.saturating_sub(f.path.components().count() as u64), 0) } };
                            let b = g.iter().enumerate().max_by_key(|(i, x)| (key(x), std::cmp::Reverse(*i))).map(|(i, _)| i).unwrap();
                            for (i, x) in g.iter_mut().enumerate() { x.s = if i == b { S::K } else if del { S::D } else { S::N }; }
                            true
                        });
                        self.status = format!("Κανόνας εφαρμόστηκε σε {n} ομάδες.");
                    }
                }
                ui.horizontal(|ui| { ui.label("Bitrate κάτω από"); ui.add(egui::DragValue::new(&mut self.thr_br).clamp_range(32..=1411).suffix(" kbps")); });
                if ui.button("Διαγραφή χαμηλότερων (όπου υπάρχει καλύτερο)").clicked() {
                    let t = self.thr_br;
                    let n = self.each_group(move |g, files| {
                        let good: Vec<bool> = g.iter().map(|x| files[x.f].br >= t).collect();
                        if !good.iter().any(|&b| b) || good.iter().all(|&b| b) { return false; }
                        for (x, &ok) in g.iter_mut().zip(&good) { x.s = if ok { S::K } else { S::D }; }
                        true
                    });
                    self.status = format!("Εφαρμόστηκε σε {n} ομάδες.");
                }
                for mode in [1u8, 2] {
                    let label = if mode == 1 { "Κράτα όσα ταιριάζουν στο κείμενο" } else { "Διαγραφή όσων ταιριάζουν στο κείμενο" };
                    if ui.add_enabled(has, egui::Button::new(label)).clicked() {
                        let pt = self.pat.to_lowercase();
                        let n = self.each_group(move |g, files| {
                            let m: Vec<bool> = g.iter().map(|x| files[x.f].path.to_string_lossy().to_lowercase().contains(&pt)).collect();
                            let nm = m.iter().filter(|&&b| b).count();
                            if nm == 0 || (mode == 2 && nm == g.len()) { return false; }
                            for (x, &h) in g.iter_mut().zip(&m) { if h { x.s = if mode == 1 { S::K } else { S::D }; } }
                            true
                        });
                        self.status = format!("Εφαρμόστηκε σε {n} ομάδες.");
                    }
                }
                ui.horizontal_wrapped(|ui| {
                    if ui.button("Αντιστροφή").clicked() {
                        let n = self.each_group(|g, _| {
                            let inv: Vec<S> = g.iter().map(|x| match x.s { S::K => S::D, S::D => S::K, S::N => S::N }).collect();
                            if inv.iter().all(|&s| s == S::D) { return false; }
                            for (x, s) in g.iter_mut().zip(inv) { x.s = s; }
                            true
                        });
                        self.status = format!("Αντιστροφή σε {n} ομάδες.");
                    }
                    if ui.button("Όλα (–)").clicked() { let n = self.each_group(|g, _| { g.iter_mut().for_each(|x| x.s = S::N); true }); self.status = format!("Καθαρίστηκαν {n} ομάδες."); }
                    if ui.button("Προεπιλογή οδηγιών").clicked() { let n = self.each_group(|g, _| { g.iter_mut().for_each(|x| x.s = x.pre); true }); self.status = format!("Επαναφέρθηκαν {n} ομάδες."); }
                });
            }
            4 => {
                if ui.add_enabled(has, egui::Button::new("Επιλογή όσων ταιριάζουν στο κείμενο")).clicked() {
                    let pt = self.pat.to_lowercase();
                    let n = self.each_row(move |r, f| { if !r.unc && r.cmp != 3 && f.path.to_string_lossy().to_lowercase().contains(&pt) { r.on = true; } });
                    self.status = format!("{n} γραμμές ελέγχθηκαν.");
                }
                if ui.button("Αντιστροφή επιλογής ορατών").clicked() { self.each_row(|r, _| { if r.on { r.on = false; } else if !r.unc && r.cmp != 3 { r.on = true; } }); }
                if ui.button("Γράψιμο στα tags: ενεργό για τα ορατά").clicked() { self.each_row(|r, _| { if !r.del { r.tag = true; } }); }
                if ui.button("Γράψιμο στα tags: ανενεργό για τα ορατά").clicked() { self.each_row(|r, _| { r.tag = false; }); }
            }
            _ => {
                if ui.add_enabled(has, egui::Button::new("Επιλογή όσων ταιριάζουν στο κείμενο")).clicked() { self.bulk_q2(1); }
                if ui.button("Αντιστροφή επιλογής ορατών").clicked() { self.bulk_q2(2); }
            }
        }
    }
    fn tab_files(&self) -> Vec<&Path> {
        let d = &self.data;
        match self.tab {
            0..=3 => { let g = match self.tab { 0 => &d.ga, 1 => &d.gb, 2 => &d.gc, _ => &d.gd }; g.iter().flatten().map(|x| d.files[x.f].path.as_path()).collect() }
            4 => d.rows.iter().filter(|r| !r.done).map(|r| d.files[r.f].path.as_path()).collect(),
            _ => { let mut v: Vec<&Path> = d.files.iter().filter(|f| qcat(f, self.q_br, self.q_sec).is_some()).map(|f| f.path.as_path()).collect(); v.extend(d.junk.iter().map(|(p, _)| p.as_path())); v }
        }
    }
    fn folder_panel(&mut self, ui: &mut egui::Ui) {
        ui.heading("Μαζικές ενέργειες ανά φάκελο");
        ui.label(RichText::new("Επιλέξτε πολλούς φακέλους και εφαρμόστε μια ενέργεια σε όλα τα αποτελέσματα της καρτέλας.").weak());
        ui.horizontal(|ui| { ui.checkbox(&mut self.fsub, "Και υποφάκελοι"); if ui.button("Καθαρισμός").clicked() { self.fsel.clear(); } });
        ui.add(egui::TextEdit::singleline(&mut self.fq).hint_text("Φίλτρο φακέλων…"));
        let mut cnt: BTreeMap<PathBuf, usize> = BTreeMap::new();
        for p in self.tab_files() {
            for a in p.ancestors().skip(1) {
                if !self.roots.iter().any(|r| a.starts_with(r)) { break; }
                *cnt.entry(a.to_path_buf()).or_default() += 1;
            }
        }
        let fq = self.fq.to_lowercase();
        let vis: Vec<(PathBuf, usize)> = cnt.into_iter().filter(|(d, _)| fq.is_empty() || d.to_string_lossy().to_lowercase().contains(&fq)).collect();
        if ui.button("Επιλογή όλων των ορατών").clicked() { for (d, _) in &vis { self.fsel.insert(d.clone()); } }
        egui::ScrollArea::vertical().max_height(220.0).show_rows(ui, 22.0, vis.len(), |ui, range| {
            for i in range {
                let (d, n) = &vis[i];
                let base = self.roots.iter().find(|r| d.starts_with(r)).and_then(|r| r.parent()).unwrap_or(Path::new(""));
                let rel = d.strip_prefix(base).unwrap_or(d).display().to_string();
                let mut on = self.fsel.contains(d);
                if ui.checkbox(&mut on, format!("{rel} ({n})")).changed() { if on { self.fsel.insert(d.clone()); } else { self.fsel.remove(d); } }
            }
        });
        ui.separator();
        ui.label(format!("{} φάκελοι επιλεγμένοι", self.fsel.len()));
        let has = !self.fsel.is_empty();
        match self.tab {
            0..=3 => {
                if ui.add_enabled(has, egui::Button::new("Κράτα στους επιλεγμένους · διαγραφή αλλού")).clicked() { self.bulk_groups(1); }
                if ui.add_enabled(has, egui::Button::new("Διαγραφή στους επιλεγμένους · κράτα αλλού")).clicked() { self.bulk_groups(2); }
                if ui.add_enabled(has, egui::Button::new("Αποεπιλογή (–) στους επιλεγμένους")).clicked() { self.bulk_groups(3); }
            }
            4 => {
                if ui.add_enabled(has, egui::Button::new("Επιλογή διορθώσεων στους επιλεγμένους")).clicked() { self.bulk_rows(true); }
                if ui.add_enabled(has, egui::Button::new("Αποεπιλογή στους επιλεγμένους")).clicked() { self.bulk_rows(false); }
            }
            _ => {
                if ui.add_enabled(has, egui::Button::new("Επιλογή για αφαίρεση στους επιλεγμένους")).clicked() { self.bulk_quality(true); }
                if ui.add_enabled(has, egui::Button::new("Αποεπιλογή στους επιλεγμένους")).clicked() { self.bulk_quality(false); }
            }
        }
        if ui.add_enabled(has, egui::Button::new("Άνοιγμα επιλεγμένων φακέλων")).clicked() { for d in self.fsel.iter().take(8) { let _ = opener::open(d); } }
        ui.separator();
        self.file_panel(ui);
    }
    fn bulk_groups(&mut self, mode: u8) {
        let (sub, q, vf) = (self.fsub, self.q.to_lowercase(), self.vf);
        let fsel = &self.fsel;
        let d = &mut self.data;
        let files = &d.files;
        let groups = match self.tab { 0 => &mut d.ga, 1 => &mut d.gb, 2 => &mut d.gc, _ => &mut d.gd };
        let mut n = 0;
        for g in groups.iter_mut() {
            if !q.is_empty() && !g.iter().any(|x| files[x.f].name.to_lowercase().contains(&q)) { continue; }
            if vf != usize::MAX && !g.iter().any(|x| files[x.f].root == vf) { continue; }
            let hin: Vec<bool> = g.iter().map(|x| in_sel(fsel, sub, &files[x.f].path)).collect();
            let nin = hin.iter().filter(|&&b| b).count();
            if nin == 0 || (mode != 3 && nin == g.len()) { continue; }
            for (x, &h) in g.iter_mut().zip(&hin) {
                match mode { 1 => x.s = if h { S::K } else { S::D }, 2 => x.s = if h { S::D } else { S::K }, _ => if h { x.s = S::N } }
            }
            n += 1;
        }
        self.status = format!("Εφαρμόστηκε σε {n} ομάδες (μόνο όπου υπάρχουν αρχεία και μέσα και έξω από τους επιλεγμένους φακέλους).");
    }
    fn bulk_rows(&mut self, on: bool) {
        let (flt, q, vf, sub) = (self.flt.clone(), self.q.to_lowercase(), self.vf, self.fsub);
        let fsel = &self.fsel;
        let d = &mut self.data;
        let files = &d.files;
        let mut n = 0;
        for r in d.rows.iter_mut() {
            let f = &files[r.f];
            if r.done || (flt != "all" && !r.iss.contains(&flt.as_str())) || (vf != usize::MAX && f.root != vf)
                || (!q.is_empty() && !f.name.to_lowercase().contains(&q) && !r.nn.to_lowercase().contains(&q)) || !in_sel(fsel, sub, &f.path) { continue; }
            if on && (r.unc || r.cmp == 3) { continue; }
            r.on = on; n += 1;
        }
        self.status = format!("{n} γραμμές {}.", if on { "επιλέχθηκαν (εκτός όσων θέλουν χειροκίνητη συμπλήρωση ή δεν είναι ίδια)" } else { "αποεπιλέχθηκαν" });
    }
    fn bulk_quality(&mut self, on: bool) {
        let (vf, sub, fl) = (self.vf, self.fsub, self.qflt);
        let mut n = 0;
        for (i, f) in self.data.files.iter().enumerate() {
            match qcat(f, self.q_br, self.q_sec) { Some(c) if fl == 9 || c == fl => {} _ => continue }
            if (vf != usize::MAX && f.root != vf) || !in_sel(&self.fsel, sub, &f.path) { continue; }
            if on { self.qsel.insert(i); } else { self.qsel.remove(&i); }
            n += 1;
        }
        if fl == 9 || fl == 3 {
            for (j, (p, _)) in self.data.junk.iter().enumerate() {
                if (vf != usize::MAX && self.roots.iter().position(|r| p.starts_with(r)).unwrap_or(99) != vf) || !in_sel(&self.fsel, sub, p) { continue; }
                if on { self.jsel.insert(j); } else { self.jsel.remove(&j); }
                n += 1;
            }
        }
        self.status = format!("{n} αρχεία {}.", if on { "επιλέχθηκαν για αφαίρεση" } else { "αποεπιλέχθηκαν" });
    }
    fn root_of(&self, p: &Path) -> PathBuf {
        self.roots.iter().filter(|r| p.starts_with(r)).max_by_key(|r| r.components().count()).cloned()
            .unwrap_or_else(|| p.parent().map(|x| x.to_path_buf()).unwrap_or_default())
    }
    fn rk(&self, p: &Path) -> usize { self.roots.iter().position(|r| p.starts_with(r)).unwrap_or(99) }
    fn empty_dirs(&mut self) {
        let mut n = 0;
        for root in &self.roots {
            for e in WalkDir::new(root).contents_first(true).into_iter().filter_map(|e| e.ok()) {
                if e.file_type().is_dir() && e.path() != root.as_path() && fs::remove_dir(e.path()).is_ok() { n += 1; }
            }
        }
        self.status = format!("Αφαιρέθηκαν {n} άδειοι φάκελοι.");
    }
    fn restore_q(&mut self) {
        let mut n = 0;
        for root in &self.roots {
            let q = root.join(Q);
            for e in WalkDir::new(&q).into_iter().filter_map(|e| e.ok()).filter(|e| e.file_type().is_file()) {
                let to = root.join(e.path().strip_prefix(&q).unwrap());
                if !to.exists() {
                    if let Some(d) = to.parent() { let _ = fs::create_dir_all(d); }
                    if fs::rename(e.path(), &to).is_ok() { n += 1; }
                }
            }
        }
        self.status = format!("Επαναφέρθηκαν {n} αρχεία από τις καραντίνες. Κάντε νέα σάρωση.");
    }
    fn ask_window(&mut self, ctx: &egui::Context, n: usize, freed: u64) {
        if self.ask == 0 { return; }
        let msg = if self.ask == 1 {
            format!("Θα αφαιρεθούν {n} αρχεία ({:.2} GB) {} και θα εφαρμοστούν οι επιλεγμένες διορθώσεις ονομάτων/tags. Συνέχεια;", freed as f64 / 1073741824.0, if self.perm { "ΟΡΙΣΤΙΚΑ" } else { "στην καραντίνα" })
        } else { "Ο φάκελος καραντίνας θα διαγραφεί ΟΡΙΣΤΙΚΑ. Συνέχεια;".to_string() };
        let mut act = 0;
        egui::Window::new("Επιβεβαίωση").collapsible(false).resizable(false).anchor(egui::Align2::CENTER_CENTER, [0.0, 0.0]).show(ctx, |ui| {
            ui.label(msg);
            ui.horizontal(|ui| { if ui.button("Ναι").clicked() { act = 1; } if ui.button("Ακύρωση").clicked() { act = 2; } });
        });
        if act > 0 {
            let a = self.ask; self.ask = 0;
            if act == 1 {
                if a == 1 { self.execute(); }
                else { for r in self.roots.clone() { let _ = fs::remove_dir_all(r.join(Q)); } self.undo.clear(); self.status = "Οι καραντίνες αδειάστηκαν.".into(); }
            }
        }
    }
    fn quality_ui(&mut self, ui: &mut egui::Ui, q: &str) {
        ui.horizontal(|ui| {
            ui.label("Bitrate κάτω από");
            let a = ui.add(egui::DragValue::new(&mut self.q_br).clamp_range(32..=512).suffix(" kbps")).changed();
            ui.label("· Διάρκεια κάτω από");
            let b = ui.add(egui::DragValue::new(&mut self.q_sec).clamp_range(5..=600).suffix(" s")).changed();
            if a || b { self.qsel.clear(); }
        });
        let (tb, ts) = (self.q_br, self.q_sec);
        let cat = |f: &F| qcat(f, tb, ts);
        let names = ["Χαμηλό bitrate", "Πολύ σύντομο", "Μη αναγνώσιμο / κενό"];
        let d = &self.data;
        let mut all: Vec<(u8, usize)> = vec![];
        for (i, f) in d.files.iter().enumerate() { if self.vf != usize::MAX && f.root != self.vf { continue; } if let Some(c) = cat(f) { if q.is_empty() || f.name.to_lowercase().contains(q) { all.push((c, i)); } } }
        for (j, (p, _)) in d.junk.iter().enumerate() { if self.vf != usize::MAX && self.rk(p) != self.vf { continue; } if q.is_empty() || p.to_string_lossy().to_lowercase().contains(q) { all.push((3, j)); } }
        ui.horizontal_wrapped(|ui| {
            if ui.selectable_label(self.qflt == 9, format!("Όλα ({})", all.len())).clicked() { self.qflt = 9; }
            for (k, l) in names.iter().chain(["Άχρηστα αρχεία (Thumbs.db, .nfo, .url…)"].iter()).enumerate() {
                if ui.selectable_label(self.qflt == k as u8, format!("{l} ({})", all.iter().filter(|x| x.0 == k as u8).count())).clicked() { self.qflt = k as u8; }
            }
        });
        let list: Vec<(u8, usize)> = all.into_iter().filter(|x| self.qflt == 9 || x.0 == self.qflt).collect();
        ui.horizontal(|ui| {
            if ui.button("Επιλογή ορατών").clicked() { for &(k, i) in &list { if k == 3 { self.jsel.insert(i); } else { self.qsel.insert(i); } } }
            if ui.button("Αποεπιλογή ορατών").clicked() { for &(k, i) in &list { if k == 3 { self.jsel.remove(&i); } else { self.qsel.remove(&i); } } }
        });
        egui::ScrollArea::vertical().auto_shrink([false; 2]).show_rows(ui, 24.0, list.len(), |ui, range| {
            for li in range {
                let (k, i) = list[li];
                ui.horizontal(|ui| {
                    if k == 3 {
                        let (p, sz) = &d.junk[i];
                        let mut on = self.jsel.contains(&i);
                        if ui.checkbox(&mut on, "").changed() { if on { self.jsel.insert(i); } else { self.jsel.remove(&i); } }
                        ui.label(format!("Άχρηστο · {:.0} KB", *sz as f64 / 1024.0));
                        ui.label(p.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default());
                        if ui.small_button("Φάκελος").clicked() { reveal(p); }
                    } else {
                        let f = &d.files[i];
                        let mut on = self.qsel.contains(&i);
                        if ui.checkbox(&mut on, "").changed() { if on { self.qsel.insert(i); } else { self.qsel.remove(&i); } }
                        ui.label(names[k as usize]);
                        ui.label(format!("{} kbps · {:.2} MB · {}:{:02}", f.br, f.size as f64 / 1048576.0, f.secs / 60, f.secs % 60));
                        if ui.small_button("Φάκελος").clicked() { reveal(&f.path); }
                        if ui.small_button("Άνοιγμα").clicked() { let _ = opener::open(&f.path); }
                        ui.label(&f.name).on_hover_text(f.path.display().to_string());
                    }
                });
            }
        });
    }
}

fn main() -> eframe::Result<()> {
    let opts = eframe::NativeOptions { viewport: egui::ViewportBuilder::default().with_inner_size([1180.0, 720.0]), ..Default::default() };
    eframe::run_native("MP3 Καθαρισμός", opts, Box::new(|cc| Box::new(App::new(cc))))
}
