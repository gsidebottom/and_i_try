/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/

/-!
# CNF formulas and what it means to be unsatisfiable

The definitions every certificate checker of this directory is stated in.
A checker's soundness theorem has the form

    check f certificate = true → Unsatisfiable f

and the words on the right are defined here, in a dozen lines over Lean's
core library.
-/

namespace SatCert

/-- A literal in DIMACS form: a nonzero integer, negative for a negated variable. -/
abbrev Lit := Int

abbrev Clause := List Lit

/-- A formula: its clauses in file order. -/
abbrev Cnf := Array Clause

/-- An assignment gives every variable (a positive number) a truth value. -/
abbrev Assignment := Nat → Bool

/-- The truth value of a literal.  `0` is not a literal and is never true. -/
def litTrue (a : Assignment) (l : Lit) : Bool :=
  if 0 < l then a l.natAbs else if l < 0 then !(a l.natAbs) else false

/-- A clause is true when one of its literals is. -/
def clauseTrue (a : Assignment) (c : Clause) : Bool :=
  c.any (litTrue a)

/-- `a` satisfies `f`: every clause of `f` is true under `a`. -/
def Satisfies (a : Assignment) (f : Cnf) : Prop :=
  ∀ c ∈ f, clauseTrue a c = true

/-- No assignment satisfies `f`. -/
def Unsatisfiable (f : Cnf) : Prop :=
  ∀ a : Assignment, ¬ Satisfies a f

/-- Clause `i` of the formula, numbered from 1. -/
def clauseAt (f : Cnf) (i : Nat) : Option Clause :=
  if i = 0 then none else f[i - 1]?

end SatCert
