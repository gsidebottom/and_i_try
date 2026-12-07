//! One pass over the clauses that every `hydra_star` tactic shares.
//!
//! The profile is a handful of counters: clause counts by length and by
//! number of negative literals, the unit clauses, and totals.  Each tactic
//! has a predicate on the profile that is *necessary* for it to apply, so a
//! formula no tactic can use costs one pass and nothing more, and a tactic
//! the profile admits pays for its own closer look at the clauses.

/// Clause lengths up to this are counted by (length, negative literals).
pub const SIG_MAX: usize = 8;
/// Clause lengths up to this are counted by (length, parity of negatives),
/// and by all-positive / all-negative.
pub const PAR_MAX: usize = 20;

#[derive(Clone, Debug)]
pub struct Profile {
    pub nvars: usize,
    pub nclauses: usize,
    /// Total literal occurrences.
    pub lits: usize,
    /// Highest variable index that occurs in a clause.
    pub max_var: usize,
    /// Number of distinct variables that occur in a clause.
    pub vars_used: usize,
    /// `sig[len][negs]`: clauses with `len` literals, `negs` of them negative (`len <= SIG_MAX`).
    pub sig: [[u32; SIG_MAX + 1]; SIG_MAX + 1],
    /// `par[len][q]`: clauses with `len` literals whose number of negative
    /// literals has parity `q` (`len <= PAR_MAX`).
    pub par: [[u32; 2]; PAR_MAX + 1],
    /// Clauses of each length with no negative literal (`len <= PAR_MAX`).
    pub all_pos: [u32; PAR_MAX + 1],
    /// Clauses of each length with no positive literal (`len <= PAR_MAX`).
    pub all_neg: [u32; PAR_MAX + 1],
    /// Clauses longer than `PAR_MAX`, by polarity class.
    pub long_pos: usize,
    pub long_neg: usize,
    pub long_mixed: usize,
    /// Clauses with literals of both polarities (any length).
    pub mixed: usize,
    pub max_len: usize,
    pub units: Vec<i32>,
    /// The formula contains the empty clause.
    pub empty: bool,
}

impl Profile {
    /// The one pass.
    pub fn scan(nvars: usize, clauses: &[Vec<i32>]) -> Profile {
        let mut p = Profile {
            nvars,
            nclauses: clauses.len(),
            lits: 0,
            max_var: 0,
            vars_used: 0,
            sig: [[0; SIG_MAX + 1]; SIG_MAX + 1],
            par: [[0; 2]; PAR_MAX + 1],
            all_pos: [0; PAR_MAX + 1],
            all_neg: [0; PAR_MAX + 1],
            long_pos: 0,
            long_neg: 0,
            long_mixed: 0,
            mixed: 0,
            max_len: 0,
            units: Vec::new(),
            empty: false,
        };
        let mut seen = vec![0u64; nvars / 64 + 1];
        for c in clauses {
            let len = c.len();
            if len == 0 {
                p.empty = true;
                continue;
            }
            let mut negs = 0usize;
            let mut mv = 0u32;
            for &l in c {
                negs += (l < 0) as usize;
                let v = l.unsigned_abs();
                mv = mv.max(v);
                if let Some(w) = seen.get_mut(v as usize / 64) {
                    *w |= 1u64 << (v % 64);
                }
            }
            p.lits += len;
            p.max_var = p.max_var.max(mv as usize);
            p.max_len = p.max_len.max(len);
            if negs != 0 && negs != len {
                p.mixed += 1;
            }
            if len == 1 {
                p.units.push(c[0]);
            }
            if len <= SIG_MAX {
                p.sig[len][negs] += 1;
            }
            if len <= PAR_MAX {
                p.par[len][negs & 1] += 1;
                if negs == 0 {
                    p.all_pos[len] += 1;
                } else if negs == len {
                    p.all_neg[len] += 1;
                }
            } else if negs == 0 {
                p.long_pos += 1;
            } else if negs == len {
                p.long_neg += 1;
            } else {
                p.long_mixed += 1;
            }
        }
        p.vars_used = seen.iter().map(|w| w.count_ones() as usize).sum();
        p
    }

    /// Clauses with `len` literals (`len <= PAR_MAX`).
    pub fn of_len(&self, len: usize) -> usize {
        if len <= PAR_MAX { (self.par[len][0] + self.par[len][1]) as usize } else { 0 }
    }

    /// Necessary for the linear-equations-modulo-p tactic: every clause is
    /// all-positive or all-negative, there are no units, and the positive
    /// clauses all have one length p >= 3 (the one-hot groups).  Returns p.
    pub fn linmod_possible(&self) -> Option<usize> {
        if self.empty || self.mixed != 0 || !self.units.is_empty() || self.long_pos != 0 {
            return None;
        }
        let mut p = None;
        for len in 1..=PAR_MAX {
            if self.all_pos[len] > 0 {
                if p.is_some() {
                    return None;
                }
                p = Some(len);
            }
        }
        let p = p?;
        let negatives: u64 = self.all_neg.iter().map(|&x| x as u64).sum::<u64>() + self.long_neg as u64;
        if p < 3 || self.all_pos[p] < 2 || negatives == 0 {
            return None;
        }
        Some(p)
    }

    /// Necessary for the exhaustive-simulation tactic: a formula small enough
    /// to read gates from, with a clause of three literals, and enough short
    /// clauses to define all but `max_inputs` of its variables.  A gate
    /// defines at most one variable and uses two clauses or more.  No two
    /// gates share a clause of three to five literals, and the gates with
    /// only clauses of two literals have two or more each and share none
    /// with each other (an AND gate and an equivalence can share one), so
    /// there are at most `threes + fours + fives + twos / 2` gates.
    /// Where there are unit clauses the count proves nothing, because unit
    /// propagation can fix any number of variables, and it is skipped.
    pub fn sim_possible(&self, max_inputs: usize) -> bool {
        /// Reading gates takes a hash-table entry a clause; beyond this the
        /// look costs more than it is likely to return.
        const MAX_CLAUSES: usize = 1_000_000;
        if self.empty || self.nclauses == 0 || self.nclauses > MAX_CLAUSES || self.of_len(3) == 0 {
            return false;
        }
        let gates_at_most = self.of_len(3) + self.of_len(4) + self.of_len(5) + self.of_len(2) / 2;
        !self.units.is_empty() || self.vars_used <= gates_at_most + max_inputs
    }

    /// Necessary for the XOR stage to recover anything: a unit clause, or
    /// for some arity k at least 2^(k-1) clauses of length k whose negative
    /// literals share a parity (a complete XOR encoding has exactly that).
    pub fn xor_possible(&self) -> bool {
        if !self.units.is_empty() {
            return true;
        }
        (2..=PAR_MAX).any(|k| {
            let need = 1u64 << (k - 1);
            self.par[k][0] as u64 >= need || self.par[k][1] as u64 >= need
        })
    }

    /// A one-line description for the log.
    pub fn describe(&self) -> String {
        let mut lens: Vec<String> = Vec::new();
        for len in 1..=PAR_MAX {
            let n = self.of_len(len);
            if n > 0 {
                lens.push(format!("{}:{}", len, n));
            }
        }
        let long = self.long_pos + self.long_neg + self.long_mixed;
        if long > 0 {
            lens.push(format!(">{}:{}", PAR_MAX, long));
        }
        format!("{} vars, {} clauses, by length {{{}}}, {} mixed-polarity, {} units",
                self.nvars, self.nclauses, lens.join(" "), self.mixed, self.units.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_and_predicates() {
        // one-hot ternary variable (1,2,3) and (4,5,6), one forbidden pair
        let cls = vec![
            vec![1, 2, 3], vec![-1, -2], vec![-1, -3], vec![-2, -3],
            vec![4, 5, 6], vec![-4, -5], vec![-4, -6], vec![-5, -6],
            vec![-1, -4],
        ];
        let p = Profile::scan(6, &cls);
        assert_eq!(p.nclauses, 9);
        assert_eq!(p.sig[3][0], 2);
        assert_eq!(p.sig[2][2], 7);
        assert_eq!(p.mixed, 0);
        assert_eq!(p.linmod_possible(), Some(3));
        assert_eq!(p.vars_used, 6);
        // two clauses of three literals and seven of two: at most 5 gates for 6 variables
        assert!(p.sim_possible(1) && !p.sim_possible(0));
        // a 3-XOR: four clauses of one parity
        let x = vec![vec![1, 2, 3], vec![1, -2, -3], vec![-1, 2, -3], vec![-1, -2, 3]];
        let q = Profile::scan(3, &x);
        assert!(q.xor_possible());
        assert_eq!(q.linmod_possible(), None);
        // three clauses of mixed parity cannot hold an XOR
        let y = vec![vec![1, 2, 3], vec![-1, 2, 3], vec![1, 2, -3]];
        assert!(!Profile::scan(3, &y).xor_possible());
    }
}
