//! simab new|old FILE.cnf [THREADS] [CERT_OUT]
//!
//! The sim tactic on a formula: its answer, the patterns tested, the words of
//! a row and the word operations of its sweep (new only), and the process's CPU seconds,
//! elapsed seconds, processor cycles and instructions.  A model is tested
//! against every clause.  A certificate has passed the solver's static
//! checks and goes to CERT_OUT.
//!
//! Cycles compare two runs where seconds do not: at background priority an
//! efficiency core runs at one of two clock rates, 2.5 times apart.
//!
//! SIMAB_SECS: stop the sweep after that many seconds (default 7200).  With
//! 0 the sweep stops at its first block: its word operations without doing it.
//! SIMAB_WORK: the work limit, word operations a thread (default 1e12).
//! SIMAB_ROW: the words of a row as a power of two (new only; default 7, 128 words).
//! SIMAB_BLOCK: the bytes of a block above which its rows are halved (new only; default 4 MiB).
//! SIMAB_GPU: `interpreted` or `compiled`, the sweep on the GPU with that kernel
//! (new only, macOS), also where the CPU would be faster; the line ends with the
//! GPU sweep's note in brackets.
use simab::hydra_star::model_satisfies;
use std::io::{BufRead, BufReader, Write};

unsafe extern "C" {
    fn clock_gettime_nsec_np(clock_id: u32) -> u64;
    fn getpid() -> i32;
    fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut RusageInfoV4) -> i32;
}

/// `struct rusage_info_v4` of <sys/resource.h>: a UUID and 35 counters, the
/// instructions and the cycles at places 29 and 30.
#[repr(C)]
struct RusageInfoV4 {
    uuid: [u8; 16],
    counters: [u64; 35],
}

/// The process's instructions and cycles so far.
fn instructions_and_cycles() -> (u64, u64) {
    let mut info = RusageInfoV4 { uuid: [0; 16], counters: [0; 35] };
    let rc = unsafe { proc_pid_rusage(getpid(), 4, &mut info) }; // RUSAGE_INFO_V4
    assert_eq!(rc, 0, "proc_pid_rusage failed");
    (info.counters[29], info.counters[30])
}

/// The process's CPU seconds (CLOCK_PROCESS_CPUTIME_ID).
fn cpu() -> f64 {
    unsafe { clock_gettime_nsec_np(12) as f64 * 1e-9 }
}

fn read_cnf(path: &str) -> (usize, Vec<Vec<i32>>) {
    let f = BufReader::new(std::fs::File::open(path).expect("cannot open the formula"));
    let (mut nv, mut cls, mut cur) = (0usize, Vec::new(), Vec::new());
    for line in f.lines() {
        let line = line.unwrap();
        if line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            nv = line.split_whitespace().nth(2).unwrap().parse().unwrap();
            continue;
        }
        for t in line.split_whitespace() {
            let l: i32 = t.parse().unwrap();
            if l == 0 {
                cls.push(std::mem::take(&mut cur));
            } else {
                cur.push(l);
            }
        }
    }
    (nv, cls)
}

fn env_or<T: std::str::FromStr>(name: &str, default: T) -> T {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

/// One version of the tactic on the formula.  `$work` turns its statistics
/// into the text on the sweep's word operations.
macro_rules! run {
    ($sim:path, $work:expr, $gpu:expr, $tune:expr, $nv:expr, $cls:expr, $threads:expr, $cert_out:expr) => {{
        use $sim as sim;
        let deadline = Some(std::time::Instant::now() + std::time::Duration::from_secs(env_or("SIMAB_SECS", 7200)));
        let max_work = $threads as f64 * env_or("SIMAB_WORK", 1.0e12);
        let mut opt = sim::SimOptions { threads: $threads, max_work, deadline, ..sim::SimOptions::default() };
        $tune(&mut opt);
        match sim::solve($nv, $cls, &opt) {
            sim::Sim::NotApplicable(why) => format!("not applicable: {}", why),
            sim::Sim::Sat { model, stats } => {
                assert!(model_satisfies(&model, $cls), "the model does not satisfy the formula");
                format!("SAT inputs {} tested {:.3e} of {:.3e}{}", stats.inputs, stats.tested, stats.patterns, $gpu(&stats))
            }
            sim::Sim::Exhausted { stats, cert } => {
                cert.check_static($cls).expect("the certificate fails the static checks");
                if let Some(out) = $cert_out {
                    let mut w = std::io::BufWriter::new(std::fs::File::create(out).expect("cannot create the certificate"));
                    cert.write(&mut w).unwrap();
                    w.flush().unwrap();
                }
                format!("UNSAT inputs {} gates {} tests {}{}{}", stats.inputs, cert.gates.len(), cert.tests.len(), $work(&stats), $gpu(&stats))
            }
            sim::Sim::Timeout { stats } => {
                format!("timeout inputs {} tested {:.3e} of {:.3e}{}{}", stats.inputs, stats.tested, stats.patterns, $work(&stats), $gpu(&stats))
            }
        }
    }};
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 || !["new", "old"].contains(&a[1].as_str()) {
        eprintln!("usage: simab new|old FILE.cnf [THREADS] [CERT_OUT]");
        std::process::exit(2);
    }
    let threads: usize = a.get(3).map(|s| s.parse().expect("THREADS is a number")).unwrap_or(1);
    let cert_out = a.get(4);
    let (nv, cls) = read_cnf(&a[2]);
    let (c0, t0) = (cpu(), std::time::Instant::now());
    let line = if a[1] == "new" {
        let work = |s: &simab::hydra_star::sim::SimStats| {
            format!(" row {} work {:.4e} of {:.4e} ({:.1}%)", s.row_words, s.work, s.full_work, 100.0 * s.work / s.full_work)
        };
        let gpu = |s: &simab::hydra_star::sim::SimStats| s.gpu.as_ref().map(|g| format!(" [{}]", g)).unwrap_or_default();
        let tune = |o: &mut simab::hydra_star::sim::SimOptions| {
            o.row_log2 = env_or("SIMAB_ROW", o.row_log2);
            o.block_bytes = env_or("SIMAB_BLOCK", o.block_bytes);
            o.gpu = match std::env::var("SIMAB_GPU").as_deref() {
                Ok("interpreted") => Some(simab::hydra_star::sim::GpuKernel::Interpreted),
                Ok("compiled") => Some(simab::hydra_star::sim::GpuKernel::Compiled),
                _ => None,
            };
            // the GPU sweeps whatever the work, small sweeps too
            o.gpu_only_if_faster = false;
        };
        run!(simab::hydra_star::sim, work, gpu, tune, nv, &cls, threads, cert_out)
    } else {
        #[cfg(feature = "old")]
        {
            run!(simab::sim_old, |_: &simab::sim_old::SimStats| String::new(), |_: &simab::sim_old::SimStats| String::new(),
                 |_: &mut simab::sim_old::SimOptions| (), nv, &cls, threads, cert_out)
        }
        #[cfg(not(feature = "old"))]
        {
            eprintln!("simab: built without the feature `old` (see Cargo.toml)");
            std::process::exit(2);
        }
    };
    let (instructions, cycles) = instructions_and_cycles();
    println!("{} {} cpu {:.3} wall {:.3} cycles {:.4e} instructions {:.4e}", a[1], line, cpu() - c0, t0.elapsed().as_secs_f64(),
             cycles as f64, instructions as f64);
}
