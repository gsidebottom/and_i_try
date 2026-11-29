// Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
//
//! `linp_check_rs FORMULA.cnf CERTIFICATE`: the LINP checker verified with
//! Verus, [`certcheck::linp::check`].  Prints `s VERIFIED UNSAT` and exits 0
//! when the certificate checks, prints `s NOT VERIFIED` and exits 1 when it
//! does not, and exits 2 on a file it cannot read.
//!
//! Trusted besides the checker: the DIMACS reader `certcheck::cnf::parse_cnf`
//! and this function's reading of the two files.

use certcheck::cnf::parse_cnf;
use certcheck::linp::{check, parse_cert};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: linp_check_rs FORMULA.cnf CERTIFICATE");
        std::process::exit(2);
    }
    let read = |path: &str| match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            std::process::exit(2);
        }
    };
    let (cnf_text, cert_text) = (read(&args[1]), read(&args[2]));
    match (parse_cnf(&cnf_text), parse_cert(&cert_text)) {
        (Ok(f), Ok(c)) => {
            if check(&f, &c) {
                println!(
                    "c linp_check_rs: {} clauses, modulus {}, {} field variables, {} equations",
                    f.len(),
                    c.p,
                    c.vars.len(),
                    c.eqs.len()
                );
                println!("s VERIFIED UNSAT");
                std::process::exit(0);
            } else {
                println!("s NOT VERIFIED");
                std::process::exit(1);
            }
        }
        (Err(e), _) => {
            eprintln!("formula: {e}");
            std::process::exit(2);
        }
        (_, Err(e)) => {
            eprintln!("certificate: {e}");
            std::process::exit(2);
        }
    }
}
