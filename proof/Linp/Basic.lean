/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Cnf

/-!
# LINP: unsatisfiability by an inconsistent linear system modulo `p`

A LINP certificate shows that a CNF formula is unsatisfiable because its
clauses contain a system of linear equations modulo `p` that has no solution.

This file has the certificate and the executable checker `Linp.check`.  With
`SatCert/Cnf.lean`, which defines formulas and unsatisfiability, it uses
nothing beyond Lean's core library.  The proof that the checker is
sound, `Linp.check_sound`, is in `Linp/Sound.lean`.

The certificate names

1. *field variables*: lists of `p` literals of the formula, literal `a`
   meaning "the variable has value `a`".  The checker needs only that one of
   them is true in every model: a clause of the formula all of whose literals
   are among them, or two of them that are complementary;
2. *equations* `sum coef_i * var_i = rhs (mod p)`, and for every tuple of
   values that violates an equation a clause of the formula every literal of
   which is the negation of "var_i has value a_i" for some `i`;
3. a *multiplier* per equation such that the multiplied equations sum to
   `0 = c (mod p)` with `c` not `0`.

The checker never asks that `p` be prime, that a field variable have exactly
one true literal, or that the equations be all the formula says.
-/

namespace Linp

open SatCert

/-- A field variable: `lits[a]` is the literal that means "value `a`".
`alo` is the 1-based index of a clause whose literals are all among `lits`,
or `0` when `lits` contains a complementary pair instead. -/
structure FieldVar where
  alo : Nat
  lits : List Lit

/-- An equation `sum coef * var = rhs (mod p)` with its multiplier in the
refutation and one clause index (1-based) per violating tuple of values, the
tuples in lexicographic order, first term most significant. -/
structure Equation where
  mult : Nat
  rhs : Nat
  /-- (field variable, 0-based; coefficient) -/
  terms : List (Nat × Nat)
  hints : List Nat

structure Cert where
  p : Nat
  vars : Array FieldVar
  eqs : List Equation

/-- A field variable has `p` literals, and one of them is true in every
model: by a clause of the formula inside them, or by a complementary pair. -/
def checkVar (f : Cnf) (p : Nat) (v : FieldVar) : Bool :=
  v.lits.length == p &&
  (if v.alo = 0 then
    v.lits.any (fun l => l != 0 && v.lits.contains (-l))
   else
    match clauseAt f v.alo with
    | some c => c.all (fun l => v.lits.contains l)
    | none => false)

/-- The literal of field variable `x` for value `a`, if both exist. -/
def valueLit (vars : Array FieldVar) (x a : Nat) : Option Lit :=
  match vars[x]? with
  | some v => v.lits[a]?
  | none => none

/-- `l` is the negation of "the variable of term i has value t_i" for some `i`. -/
def negatesSome (vars : Array FieldVar) : List (Nat × Nat) → List Nat → Lit → Bool
  | (x, _) :: ts, a :: as, l => valueLit vars x a == some (-l) || negatesSome vars ts as l
  | _, _, _ => false

/-- Every literal of `c` is false when the terms' variables take the values `t`. -/
def forbids (vars : Array FieldVar) (terms : List (Nat × Nat)) (t : List Nat) (c : Clause) : Bool :=
  c.all (negatesSome vars terms t)

/-- `sum coef_i * t_i`. -/
def dotTerms : List (Nat × Nat) → List Nat → Nat
  | (_, c) :: ts, a :: as => c * a + dotTerms ts as
  | _, _ => 0

/-- All tuples of `k` values below `p`, in lexicographic order. -/
def tuples (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range p).flatMap (fun a => (tuples p k).map (fun t => a :: t))

/-- Walk the tuples; each one that violates the equation consumes one hint,
which must name a clause that forbids it.  No hint may be left over. -/
def checkTuples (f : Cnf) (vars : Array FieldVar) (p rhs : Nat) (terms : List (Nat × Nat)) :
    List (List Nat) → List Nat → Bool
  | [], hints => hints.isEmpty
  | t :: ts, hints =>
    if dotTerms terms t % p = rhs % p then
      checkTuples f vars p rhs terms ts hints
    else
      match hints with
      | [] => false
      | h :: hs =>
        (match clauseAt f h with
         | some c => forbids vars terms t c
         | none => false) && checkTuples f vars p rhs terms ts hs

/-- An equation's variables exist and every violating tuple is forbidden by a clause. -/
def checkEq (f : Cnf) (vars : Array FieldVar) (p : Nat) (e : Equation) : Bool :=
  e.terms.all (fun t => t.1 < vars.size) &&
  checkTuples f vars p e.rhs e.terms (tuples p e.terms.length) e.hints

/-- Add `m` times an equation's terms into the coefficient totals, modulo `p`. -/
def addTerms (p m : Nat) : Array Nat → List (Nat × Nat) → Array Nat
  | acc, [] => acc
  | acc, (x, c) :: ts => addTerms p m (acc.modify x (fun v => (v + m * c) % p)) ts

/-- The multiplied equations summed: each variable's total coefficient and
the total right-hand side, modulo `p`. -/
def combine (p : Nat) : Array Nat → Nat → List Equation → Array Nat × Nat
  | acc, r, [] => (acc, r)
  | acc, r, e :: es => combine p (addTerms p e.mult acc e.terms) ((r + e.mult * e.rhs) % p) es

/-- The checker.  `true` means the formula is unsatisfiable (`check_sound`). -/
def check (f : Cnf) (c : Cert) : Bool :=
  decide (2 ≤ c.p) &&
  c.vars.all (checkVar f c.p) &&
  c.eqs.all (checkEq f c.vars c.p) &&
  (let s := combine c.p (Array.replicate c.vars.size 0) 0 c.eqs
   s.1.all (fun v => v == 0) && s.2 != 0)

end Linp
