/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Dimacs
import Esim.Basic

/-!
# `esim_check FORMULA.cnf CERTIFICATE`

The command-line front end of the ESIM checker.  It reads a DIMACS CNF and
an ESIM certificate and runs `Esim.check`, which `Esim.check_sound` in
`Esim/Sound.lean` proves sound: whenever it returns `true`, no assignment
satisfies the formula it was given.

Prints `s VERIFIED UNSAT` and exits 0 when the certificate checks, prints
`s NOT VERIFIED` and exits 1 when it does not, and exits 2 on a file it
cannot read.

The certificate, one item per line (`c` lines are comments; clause indices
count from 1 in file order):

    esim 2 <nv> <inputs> <constants> <gates> <tests>
    k <literal> <clause>                     a constant and the clause that forces it
    i <variable> ...                         inputs
    g 4 <table> <out> <a> <b> <c> <d> <clause> ...
                                             out = bit a + 2b + 4c + 8d of the table
                                             (0..65535)
    g 3 <table> <out> <a> <b> <c> <clause> ...
                                             out = bit a + 2b + 4c of the table (0..255)
    g x <k> <out> <a> <b> <clause> ...       out = a xor b xor k
    g b <k> <out> <a> <clause> ...           out = a xor k
    g a <out> <a> <b> <clause> ...           out = a and b, as literals: a negative
                                             number is a negated variable
    t <clause> ...                           test clauses

The `g 3`, `g x`, `g b` and `g a` lines are short forms of `g 4` lines: the
reader turns each into its table, with the unused arguments repeating `a`.

As for every checker here, the DIMACS reader (`SatCert/Dimacs.lean`) is
trusted and the certificate reader below is not: the theorem holds for every
certificate, so a misread certificate can only fail to check.
-/

open SatCert Esim

def nat (w : String) : Except String Nat :=
  match w.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {w}"

def int (w : String) : Except String Int :=
  match w.toInt? with
  | some n => pure n
  | none => throw s!"not an integer: {w}"

def bit (w : String) : Except String Bool :=
  if w == "0" then pure false else if w == "1" then pure true else throw s!"expected 0 or 1: {w}"

/-- The table of a function of two arguments `f`, as a function of four
that ignores the last two: entry `x + 2y + 4z + 8w` is `f x y`. -/
def table2 (f : Bool → Bool → Bool) : Nat :=
  (List.range 16).foldl (fun t k => if f (k % 2 == 1) (k / 2 % 2 == 1) then t + 2 ^ k else t) 0

def parseEsim (text : String) : Except String Cert := do
  let lines := (text.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty && !l.startsWith "c")
  match lines with
  | [] => throw "empty certificate"
  | head :: rest =>
    match words head with
    | ["esim", "2", nv, ni, nk, ng, nt] =>
      let nv ← nat nv
      let mut consts : Array (Lit × Nat) := #[]
      let mut inputs : Array Nat := #[]
      let mut gates : Array Gate := #[]
      let mut tests : Array Nat := #[]
      for line in rest do
        match words line with
        | ["k", l, ci] => consts := consts.push (← int l, ← nat ci)
        | "i" :: vs => for v in vs do inputs := inputs.push (← nat v)
        | "g" :: "4" :: t :: o :: a :: b :: c :: d :: cls =>
          let t ← nat t
          if t ≥ 65536 then throw s!"a table above 65535: {line}"
          gates := gates.push { out := ← nat o, a := ← nat a, b := ← nat b, c := ← nat c, d := ← nat d,
                                tt := t, clauses := ← cls.mapM nat }
        | "g" :: "3" :: t :: o :: a :: b :: c :: cls =>
          let t ← nat t
          if t ≥ 256 then throw s!"a table above 255: {line}"
          let a ← nat a
          gates := gates.push { out := ← nat o, a := a, b := ← nat b, c := ← nat c, d := a,
                                tt := t + 256 * t, clauses := ← cls.mapM nat }
        | "g" :: "x" :: k :: o :: a :: b :: cls =>
          let k ← bit k
          let a ← nat a
          gates := gates.push { out := ← nat o, a := a, b := ← nat b, c := a, d := a,
                                tt := table2 (fun x y => (x ^^ y) ^^ k), clauses := ← cls.mapM nat }
        | "g" :: "b" :: k :: o :: a :: cls =>
          let k ← bit k
          let a ← nat a
          gates := gates.push { out := ← nat o, a := a, b := a, c := a, d := a,
                                tt := table2 (fun x _ => x ^^ k), clauses := ← cls.mapM nat }
        | "g" :: "a" :: o :: a :: b :: cls =>
          let (o, a, b) := (← int o, ← int a, ← int b)
          let (na, nb, no) := (decide (a < 0), decide (b < 0), decide (o < 0))
          gates := gates.push { out := o.natAbs, a := a.natAbs, b := b.natAbs, c := a.natAbs, d := a.natAbs,
                                tt := table2 (fun x y => ((x ^^ na) && (y ^^ nb)) ^^ no),
                                clauses := ← cls.mapM nat }
        | "t" :: cls => for ci in cls do tests := tests.push (← nat ci)
        | _ => throw s!"unknown line: {line}"
      if inputs.size != (← nat ni) || consts.size != (← nat nk) || gates.size != (← nat ng) || tests.size != (← nat nt) then
        throw "the header's counts do not match the lines"
      return { nv := nv, consts := consts.toList, inputs := inputs.toList, gates := gates.toList, tests := tests.toList }
    | _ => throw "expected the header `esim 2 <nv> <inputs> <constants> <gates> <tests>`"

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, certPath] =>
    let cnfText ← IO.FS.readFile cnfPath
    let certText ← IO.FS.readFile certPath
    match parseCnf cnfText, parseEsim certText with
    | .ok f, .ok c =>
      IO.println s!"c esim_check: {f.size} clauses, {c.inputs.length} inputs, {c.consts.length} constants, {c.gates.length} gates, {c.tests.length} test clauses"
      (← IO.getStdout).flush
      if check f c then
        IO.println "s VERIFIED UNSAT"
        return 0
      else
        IO.println "s NOT VERIFIED"
        return 1
    | .error e, _ => IO.eprintln s!"formula: {e}"; return 2
    | _, .error e => IO.eprintln s!"certificate: {e}"; return 2
  | _ =>
    IO.eprintln "usage: esim_check FORMULA.cnf CERTIFICATE"
    return 2
