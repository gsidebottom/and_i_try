/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Cnf

/-!
# ESIM: unsatisfiability by exhaustive simulation of a circuit

An ESIM certificate shows that a CNF formula is unsatisfiable because its
clauses spell out a circuit with few inputs, and no input pattern passes
every clause.  The checker tries every pattern.

The certificate names

1. *constants*: literals true in every model, in an order in which each is
   forced by a clause of the formula whose other literals are false by the
   constants before it (unit propagation);
2. *inputs*: the variables whose `2^n` patterns are tried;
3. *gates*, in evaluation order: `out` is a function of up to four earlier
   variables, given by its truth table and justified by clauses of the
   formula that force `out` to the function's value under each assignment of
   the arguments;
4. *checks*: clauses of the formula over inputs, constants and gate outputs.

The checker verifies the constants and the gates against the formula, then
evaluates the gates on every input pattern and requires that some check
clause is false under each.  A model of the formula would fix an input
pattern; the gates would reproduce the model's values; and the model would
make that check clause false.

Patterns are tried `2^B` at a time: a signal is a natural number below
`2^(2^B)` whose bit `i` is the variable's value under pattern `i` of the
block, and the gates are bitwise operations on arbitrary-precision naturals.
The blocks are cut into 64 ranges that run as parallel tasks.

This file has the certificate and the executable checker `Esim.check`.  With
`SatCert/Cnf.lean` it uses nothing beyond Lean's core library.  The proof
that the checker is sound, `Esim.check_sound`, is in `Esim/Sound.lean`.
-/

namespace Esim

open SatCert

/-- `out` is a function of `a`, `b`, `c` and `d`, justified by the clauses with
the indices `clauses`.  The function is its truth table: bit
`a + 2b + 4c + 8d` of `tt` is its value.  A function of fewer arguments
repeats one and has a table that does not depend on the repeated places. -/
structure Gate where
  out : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  tt : Nat
  clauses : List Nat

/-- The gate's function. -/
def Gate.eval (g : Gate) (a b c d : Bool) : Bool :=
  g.tt.testBit (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat)

structure Cert where
  /-- Every variable the certificate names is at most `nv`. -/
  nv : Nat
  /-- (literal, index of the clause that forces it), in propagation order -/
  consts : List (Lit × Nat)
  inputs : List Nat
  gates : List Gate
  /-- indices of the clauses tested on every pattern -/
  checks : List Nat

/-! ### Constants -/

/-- What the constants say of a literal: `some false` when it is false in
every model, `some true` when true, `none` when its variable is not fixed. -/
def litVal (cv : Array (Option Bool)) (l : Lit) : Option Bool :=
  match cv[l.natAbs]? with
  | some (some b) => some (if 0 < l then b else !b)
  | _ => none

/-- Each constant is forced by its clause: every other literal of the clause
is false by the constants before it.  Returns the table of constants. -/
def checkConsts (f : Cnf) : Array (Option Bool) → List (Lit × Nat) → Option (Array (Option Bool))
  | cv, [] => some cv
  | cv, (l, ci) :: rest =>
    match clauseAt f ci with
    | none => none
    | some c =>
      if l != 0 && decide (l.natAbs < cv.size) && c.all (fun m => m == l || litVal cv m == some false) then
        checkConsts f (cv.setIfInBounds l.natAbs (some (decide (0 < l)))) rest
      else
        none

/-! ### Gates -/

/-- Literal `m` is false when `g.a`, `g.b`, `g.c` and `g.d` have the values
`va`, `vb`, `vc` and `vd` and the constants hold. -/
def litFalse (cv : Array (Option Bool)) (g : Gate) (va vb vc vd : Bool) (m : Lit) : Bool :=
  if m.natAbs == g.a then decide (0 < m) != va
  else if m.natAbs == g.b then decide (0 < m) != vb
  else if m.natAbs == g.c then decide (0 < m) != vc
  else if m.natAbs == g.d then decide (0 < m) != vd
  else litVal cv m == some false

/-- Clause `c` forces `g.out` to `want` under those values: every literal of
`c` is the literal of `g.out` with that polarity, or is false. -/
def forces (cv : Array (Option Bool)) (g : Gate) (va vb vc vd want : Bool) (c : Clause) : Bool :=
  c.all (fun m => (m.natAbs == g.out && decide (0 < m) == want) || litFalse cv g va vb vc vd m)

/-- Under each of the sixteen assignments of the arguments, one of the gate's
clauses forces its output to the gate function's value. -/
def gateOK (f : Cnf) (cv : Array (Option Bool)) (g : Gate) : Bool :=
  [false, true].all fun va => [false, true].all fun vb => [false, true].all fun vc =>
  [false, true].all fun vd =>
    g.clauses.any fun ci =>
      match clauseAt f ci with
      | some c => forces cv g va vb vc vd (g.eval va vb vc vd) c
      | none => false

/-- The gates are justified and read only variables that have a value by
then: `d` marks those.  Returns the marks after the gates. -/
def checkGates (f : Cnf) (cv : Array (Option Bool)) : Array Bool → List Gate → Option (Array Bool)
  | d, [] => some d
  | d, g :: gs =>
    if d.getD g.a false && d.getD g.b false && d.getD g.c false && d.getD g.d false &&
        decide (g.out < d.size) && gateOK f cv g then
      checkGates f cv (d.setIfInBounds g.out true) gs
    else
      none

/-- The inputs are variables up to `nv`; mark them. -/
def markInputs : Array Bool → List Nat → Option (Array Bool)
  | d, [] => some d
  | d, v :: vs => if v < d.size then markInputs (d.setIfInBounds v true) vs else none

/-- The check clauses, by index; every literal is on a variable with a value. -/
def resolveChecks (f : Cnf) (d : Array Bool) : List Nat → Option (List Clause)
  | [] => some []
  | ci :: rest =>
    match clauseAt f ci, resolveChecks f d rest with
    | some c, some cs => if c.all (fun m => m != 0 && d.getD m.natAbs false) then some (c :: cs) else none
    | _, _ => none

/-! ### The sweep -/

/-- The signal of variable `v`. -/
def rd (s : Array Nat) (v : Nat) : Nat := s.getD v 0

/-- The number below `2^w` whose bit `i` is bit `k` of `i`. -/
def lowPattern (w k : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if i.testBit k then acc ||| 2 ^ i else acc) 0

/-- The signal of input number `k` in block `blk` of `2^B` patterns: bit `i`
is bit `k` of the pattern number `blk * 2^B + i`. -/
def inputSig (B mask : Nat) (low : Array Nat) (blk k : Nat) : Nat :=
  if k < B then low.getD k 0 else if blk.testBit (k - B) then mask else 0

def setInputs (B mask : Nat) (low : Array Nat) (blk : Nat) : Array Nat → List Nat → Nat → Array Nat
  | s, [], _ => s
  | s, v :: vs, k => setInputs B mask low blk (s.setIfInBounds v (inputSig B mask low blk k)) vs (k + 1)

/-- A function of two signals by a truth table: bit `i` of the result is bit
`a_i + 2 b_i` of `t`, for the bits `a_i`, `b_i` of the arguments.  `mask` has
a one for every pattern of the block.  Sixteen cases, each a few bitwise
operations. -/
def lut2 (mask t a b : Nat) : Nat :=
  match t.testBit 0, t.testBit 1, t.testBit 2, t.testBit 3 with
  | false, false, false, false => 0
  | true, false, false, false => (a ||| b) ^^^ mask
  | false, true, false, false => a &&& (b ^^^ mask)
  | true, true, false, false => b ^^^ mask
  | false, false, true, false => (a ^^^ mask) &&& b
  | true, false, true, false => a ^^^ mask
  | false, true, true, false => a ^^^ b
  | true, true, true, false => (a &&& b) ^^^ mask
  | false, false, false, true => a &&& b
  | true, false, false, true => (a ^^^ b) ^^^ mask
  | false, true, false, true => a
  | true, true, false, true => a ||| (b ^^^ mask)
  | false, false, true, true => b
  | true, false, true, true => (a ^^^ mask) ||| b
  | false, true, true, true => a ||| b
  | true, true, true, true => mask

/-- A function of three signals by its truth table: bit `i` of the result is
bit `a_i + 2 b_i + 4 c_i` of `tt`.  The first cases are shortcuts for the
tables met most: the XOR of three and its negation, tables that ignore `c`,
and tables that are zero where `c` is zero or where `c` is one. -/
def lut3 (mask tt a b c : Nat) : Nat :=
  if tt % 256 == 150 then (a ^^^ b) ^^^ c
  else if tt % 256 == 105 then ((a ^^^ b) ^^^ c) ^^^ mask
  else if tt % 16 == tt / 16 % 16 then lut2 mask tt a b
  else if tt % 16 == 0 then c &&& lut2 mask (tt / 16) a b
  else if tt / 16 % 16 == 0 then (c ^^^ mask) &&& lut2 mask tt a b
  else
    let f0 := lut2 mask tt a b
    f0 ^^^ (c &&& (f0 ^^^ lut2 mask (tt / 16) a b))

/-- A function of four signals by its truth table: bit `i` of the result is
bit `a_i + 2 b_i + 4 c_i + 8 d_i` of `tt`.  A table that ignores `d` is
evaluated as a function of three. -/
def lut4 (mask tt a b c d : Nat) : Nat :=
  if tt % 256 == tt / 256 % 256 then lut3 mask tt a b c
  else
    let f0 := lut3 mask tt a b c
    f0 ^^^ (d &&& (f0 ^^^ lut3 mask (tt / 256) a b c))

def evalGate (mask : Nat) (s : Array Nat) (g : Gate) : Nat :=
  lut4 mask g.tt (rd s g.a) (rd s g.b) (rd s g.c) (rd s g.d)

def runGates (mask : Nat) : Array Nat → List Gate → Array Nat
  | s, [] => s
  | s, g :: gs => runGates mask (s.setIfInBounds g.out (evalGate mask s g)) gs

/-- The patterns of the block under which every literal of the clause is false. -/
def falseMask (mask : Nat) (s : Array Nat) : Clause → Nat
  | [] => mask
  | m :: ms => (if 0 < m then rd s m.natAbs ^^^ mask else rd s m.natAbs) &&& falseMask mask s ms

/-- The patterns of the block under which some check clause is false. -/
def anyFalse (mask : Nat) (s : Array Nat) : List Clause → Nat
  | [] => 0
  | c :: cs => falseMask mask s c ||| anyFalse mask s cs

/-- `p` holds of `lo`, `lo + 1`, ..., `lo + len - 1`. -/
def allFrom (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => p lo && allFrom p (lo + 1) len

/-- `p` holds of every number below `n`.  The range is cut into `parts`
pieces, each tested by its own task, so the pieces run in parallel.  A
task's value is, by definition, the value of the function it runs. -/
def allBelowPar (p : Nat → Bool) (n parts : Nat) : Bool :=
  let chunk := n / parts + 1
  ((List.range parts).map fun k =>
    Task.spawn fun _ => allFrom p (k * chunk) (min chunk (n - k * chunk))).all (·.get)

/-- The number of pieces the patterns are cut into. -/
def parts : Nat := 64

/-- Patterns are tried `2^maxLogBlock` at a time, or all at once when there
are fewer inputs. -/
def maxLogBlock : Nat := 14

/-- Every pattern of block `blk` makes some check clause false. -/
def blockOK (c : Cert) (cls : List Clause) (B mask : Nat) (low base : Array Nat) (blk : Nat) : Bool :=
  anyFalse mask (runGates mask (setInputs B mask low blk base c.inputs 0) c.gates) cls == mask

/-- The checker.  `true` means the formula is unsatisfiable (`check_sound`). -/
def check (f : Cnf) (c : Cert) : Bool :=
  match checkConsts f (Array.replicate (c.nv + 1) none) c.consts with
  | none => false
  | some cv =>
    match markInputs (cv.map Option.isSome) c.inputs with
    | none => false
    | some d1 =>
      match checkGates f cv d1 c.gates with
      | none => false
      | some d2 =>
        match resolveChecks f d2 c.checks with
        | none => false
        | some cls =>
          let n := c.inputs.length
          let B := min n maxLogBlock
          let mask := 2 ^ 2 ^ B - 1
          let low := ((List.range B).map (lowPattern (2 ^ B))).toArray
          let base := cv.map (fun o => if o == some true then mask else 0)
          allBelowPar (blockOK c cls B mask low base) (2 ^ (n - B)) parts

end Esim
