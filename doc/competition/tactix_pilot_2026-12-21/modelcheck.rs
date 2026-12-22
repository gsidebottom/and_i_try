// modelcheck: does the model a solver printed satisfy every clause of a DIMACS CNF?
//
// usage: modelcheck FORMULA SOLVER_OUTPUT
//   FORMULA        a DIMACS CNF file; a name ending in .xz is read through `xz -dc`
//   SOLVER_OUTPUT  the solver's standard output, in the SAT competition's format:
//                  the literals of the model are on the lines that start with "v"
// stdout: one line, "MODEL OK ..." or "MODEL FAILS ...".  Exit code 0 for OK, 1 for a
// failure, 2 for an input it cannot read.
//
// A variable the model does not mention makes no literal true, so a model that leaves
// variables out can only fail more often.  The count of such variables is printed.
//
// Cost: one pass over the output and one over the formula; work and span O(L) for L
// literals, space O(n) for n variables.
use std::io::{BufRead, BufReader, Read};
use std::process::{Command, Stdio};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: modelcheck FORMULA SOLVER_OUTPUT");
        std::process::exit(2);
    }
    // the model
    let out = match std::fs::File::open(&args[2]) {
        Ok(f) => BufReader::new(f),
        Err(e) => {
            println!("MODEL UNREADABLE cannot open the solver output: {e}");
            std::process::exit(2);
        }
    };
    let mut val: Vec<i8> = Vec::new(); // 0 not mentioned, 1 true, -1 false
    let mut mentioned = 0usize;
    let mut status = String::new();
    for line in out.lines() {
        let Ok(line) = line else { continue };
        if let Some(rest) = line.strip_prefix("s ") {
            status = rest.trim().to_string();
        }
        if !(line.starts_with("v ") || line == "v") {
            continue;
        }
        for tok in line[1..].split_whitespace() {
            let Ok(l) = tok.parse::<i64>() else {
                println!("MODEL UNREADABLE a model line holds {tok:?}");
                std::process::exit(2);
            };
            if l == 0 {
                continue;
            }
            let v = l.unsigned_abs() as usize;
            if v >= val.len() {
                val.resize(v + 1, 0);
            }
            let s: i8 = if l > 0 { 1 } else { -1 };
            if val[v] != 0 && val[v] != s {
                println!("MODEL FAILS variable {v} has both values");
                std::process::exit(1);
            }
            if val[v] == 0 {
                mentioned += 1;
            }
            val[v] = s;
        }
    }
    if status != "SATISFIABLE" {
        println!("MODEL UNREADABLE the status line is {status:?}, not SATISFIABLE");
        std::process::exit(2);
    }
    // the formula
    let reader: Box<dyn Read> = if args[1].ends_with(".xz") {
        let child = Command::new("xz").arg("-dc").arg(&args[1]).stdout(Stdio::piped()).spawn();
        match child {
            Ok(mut c) => Box::new(c.stdout.take().unwrap()),
            Err(e) => {
                println!("MODEL UNREADABLE cannot run xz: {e}");
                std::process::exit(2);
            }
        }
    } else {
        match std::fs::File::open(&args[1]) {
            Ok(f) => Box::new(f),
            Err(e) => {
                println!("MODEL UNREADABLE cannot open the formula: {e}");
                std::process::exit(2);
            }
        }
    };
    let mut nvars = 0usize;
    let mut declared = 0usize;
    let mut clauses = 0usize;
    let mut sat = false;
    let mut open = false; // a clause has started
    for line in BufReader::with_capacity(1 << 20, reader).lines() {
        let Ok(line) = line else {
            println!("MODEL UNREADABLE the formula is not text");
            std::process::exit(2);
        };
        let t = line.trim_start();
        if t.starts_with('c') || t.starts_with('%') {
            continue;
        }
        if t.starts_with('p') {
            let f: Vec<&str> = t.split_whitespace().collect();
            if f.len() >= 4 {
                nvars = f[2].parse().unwrap_or(0);
                declared = f[3].parse().unwrap_or(0);
            }
            continue;
        }
        for tok in t.split_whitespace() {
            let Ok(l) = tok.parse::<i64>() else {
                println!("MODEL UNREADABLE the formula holds {tok:?}");
                std::process::exit(2);
            };
            if l == 0 {
                clauses += 1;
                if !sat {
                    println!("MODEL FAILS clause {clauses} has no true literal");
                    std::process::exit(1);
                }
                sat = false;
                open = false;
                continue;
            }
            open = true;
            let v = l.unsigned_abs() as usize;
            if v < val.len() && val[v] != 0 && (val[v] > 0) == (l > 0) {
                sat = true;
            }
        }
    }
    if open {
        println!("MODEL UNREADABLE the last clause of the formula has no closing 0");
        std::process::exit(2);
    }
    if declared != 0 && declared != clauses {
        println!("MODEL UNREADABLE the formula declares {declared} clauses and holds {clauses}");
        std::process::exit(2);
    }
    let unmentioned = nvars.saturating_sub(mentioned);
    println!("MODEL OK {clauses} clauses, {nvars} variables, {unmentioned} not in the model");
}
