//! cones [--xz FILE.cnf.xz | --cnf FILE.cnf] [--name S] [--hash S] [--max-inputs 40] [--third-cap 4096] [--modes main,third]
//!       [--sweep K] [--sweep-work 2e10] [--sweep-secs 300] [--cert-dir DIR]
//!
//! The formula (from the file, or stdin without one) under the reading the
//! sim tactic would use (mode main) and under the reading from the
//! constants with the cap (mode third): the inputs each constraint's cone
//! depends on, and the GF(2) rank of the linear constraints on the inputs.
//! With --sweep K, the K smallest distinct cones within the input limit
//! and the joint cone are swept as sub-formulas, each within the work and
//! time limits; a refutation's certificate and sub-formula go to DIR.
//! One JSON line a mode, with the name and hash given.
use std::io::{BufRead, BufReader, Read};

fn read_cnf<R: Read>(r: R) -> (usize, Vec<Vec<i32>>) {
    let f = BufReader::with_capacity(1 << 20, r);
    let (mut nv, mut cls, mut cur) = (0usize, Vec::new(), Vec::new());
    for line in f.lines() {
        let line = line.expect("cannot read the formula");
        if line.starts_with('c') || line.trim().is_empty() {
            continue;
        }
        if line.starts_with('p') {
            nv = line.split_whitespace().nth(2).expect("the p line has no variable count").parse().expect("the variable count is a number");
            continue;
        }
        for t in line.split_whitespace() {
            let l: i32 = t.parse().expect("a literal is a number");
            if l == 0 {
                cls.push(std::mem::take(&mut cur));
            } else {
                cur.push(l);
            }
        }
    }
    if !cur.is_empty() {
        cls.push(cur);
    }
    (nv, cls)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut xz: Option<String> = None;
    let mut cnf: Option<String> = None;
    let mut name = String::new();
    let mut hash = String::new();
    let mut max_inputs = 40usize;
    let mut third_cap = 4096usize;
    let mut modes = "main,third".to_string();
    let mut sweep = cones::sim_cones::SweepOpt { k: 0, work: 2e10, secs: 300, cert_dir: None, stem: String::new() };
    let mut i = 1;
    while i < a.len() {
        let val = || a.get(i + 1).unwrap_or_else(|| panic!("{} needs a value", a[i])).clone();
        match a[i].as_str() {
            "--xz" => xz = Some(val()),
            "--cnf" => cnf = Some(val()),
            "--name" => name = val(),
            "--hash" => hash = val(),
            "--max-inputs" => max_inputs = val().parse().expect("--max-inputs is a number"),
            "--third-cap" => third_cap = val().parse().expect("--third-cap is a number"),
            "--modes" => modes = val(),
            "--sweep" => sweep.k = val().parse().expect("--sweep is a number"),
            "--sweep-work" => sweep.work = val().parse().expect("--sweep-work is a number"),
            "--sweep-secs" => sweep.secs = val().parse().expect("--sweep-secs is a number"),
            "--cert-dir" => sweep.cert_dir = Some(val()),
            other => panic!("unknown argument {}", other),
        }
        i += 2;
    }
    let (nv, cls) = if let Some(path) = xz {
        let mut child = std::process::Command::new("xz").args(["-dc", &path]).stdout(std::process::Stdio::piped())
            .spawn().expect("cannot run xz");
        let out = read_cnf(child.stdout.take().unwrap());
        let status = child.wait().expect("xz did not run");
        assert!(status.success(), "xz failed on {}", path);
        out
    } else if let Some(path) = cnf {
        read_cnf(std::fs::File::open(&path).unwrap_or_else(|e| panic!("cannot open {}: {}", path, e)))
    } else {
        read_cnf(std::io::stdin().lock())
    };
    sweep.stem = if hash.is_empty() { name.clone() } else { hash.clone() };
    for mode in modes.split(',') {
        let json = cones::sim_cones::run(nv, &cls, mode, max_inputs, third_cap, &sweep);
        // the name and hash first, then the measurement's fields
        println!("{{\"name\":{},\"hash\":{},{}", json_escape(&name), json_escape(&hash), &json[1..]);
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 32 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
