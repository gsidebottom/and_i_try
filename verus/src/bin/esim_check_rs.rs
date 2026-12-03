// Copyright (c) 2026 Greg Sidebottom. Released under Apache 2.0.
//
//! `esim_check_rs [--threads N] [--keep-order] FORMULA.cnf CERTIFICATE`: the
//! ESIM checker verified with Verus, [`certcheck::esim::check`], or with
//! `--threads N` [`certcheck::esim::check_threads`], which divides the sweep
//! among N threads.  Prints `s VERIFIED UNSAT` and exits 0
//! when the certificate checks, prints `s NOT VERIFIED` and exits 1 when it
//! does not, and exits 2 on a file it cannot read.
//!
//! Before the check, [`certcheck::esim::sweep_order`] puts the certificate's
//! inputs in an order that suits the sweep from block to block; with
//! `--keep-order` they stay in the certificate's order.  The check is
//! verified for every certificate, so the order changes the time and not
//! what an answer means.
//!
//! Trusted besides the checker: the DIMACS reader `certcheck::cnf::parse_cnf`
//! and this function's reading of the two files.

use certcheck::cnf::parse_cnf;
use certcheck::esim::{check, check_threads, parse_esim, sweep_order};
use std::sync::Arc;

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    // --threads N: the sweep on N threads; 0 is one for each processor.
    // Without the option the sweep runs on this thread alone.
    let mut threads: usize = 1;
    if args.len() >= 3 && args[1] == "--threads" {
        threads = match args[2].parse() {
            Ok(0) => std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1),
            Ok(n) => n,
            Err(_) => {
                eprintln!("--threads takes a number");
                std::process::exit(2);
            }
        };
        args.drain(1..3);
    }
    // --keep-order: the inputs stay in the certificate's order
    let mut order = true;
    if args.len() >= 2 && args[1] == "--keep-order" {
        order = false;
        args.remove(1);
    }
    if args.len() != 3 {
        eprintln!("usage: esim_check_rs [--threads N] [--keep-order] FORMULA.cnf CERTIFICATE");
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
    match (parse_cnf(&cnf_text), parse_esim(&cert_text)) {
        (Ok(f), Ok(mut c)) => {
            // the inputs in an order that suits the sweep: the checker is
            // sound for the certificate in any order
            if order {
                sweep_order(&mut c);
            }
            println!(
                "c esim_check_rs: {} clauses, {} inputs, {} constants, {} gates, {} test clauses",
                f.len(),
                c.inputs.len(),
                c.consts.len(),
                c.gates.len(),
                c.tests.len()
            );
            let ok = if threads <= 1 { check(&f, &c) } else { check_threads(&Arc::new(f), &Arc::new(c), threads) };
            if ok {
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
