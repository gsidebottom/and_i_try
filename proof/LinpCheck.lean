/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Dimacs
import Linp.Basic

/-!
# `linp_check FORMULA.cnf CERTIFICATE`

The command-line front end of the LINP checker.  It reads a DIMACS CNF and a
LINP certificate and runs `Linp.check`, which `Linp.check_sound` in
`Linp/Sound.lean` proves sound: whenever it returns `true`, no assignment
satisfies the formula it was given.

Prints `s VERIFIED UNSAT` and exits 0 when the certificate checks, prints
`s NOT VERIFIED` and exits 1 when it does not, and exits 2 on a file it
cannot read.

What is and is not proved.  The theorem is about the formula `parseCnf`
returns, so `parseCnf` is trusted to read DIMACS; it is the 30 lines of
`SatCert/Dimacs.lean`.  It is written so that it can only err on the safe
side: every clause it returns is a clause of the file, literal for literal,
and a formula with fewer clauses is no easier to refute.  The certificate
parser below is not trusted: the theorem holds for every certificate, so a
misread certificate can only fail to check.
-/

open SatCert Linp

def parseNats (ws : List String) : Except String (List Nat) :=
  ws.mapM fun w => match w.toNat? with
    | some n => pure n
    | none => throw s!"not a number: {w}"

def takeTerms : Nat → List Nat → Except String (List (Nat × Nat) × List Nat)
  | 0, rest => pure ([], rest)
  | k + 1, x :: c :: rest => do
    if x == 0 then throw "field variables are numbered from 1"
    let (ts, r) ← takeTerms k rest
    pure ((x - 1, c) :: ts, r)
  | _, _ => throw "an e line is shorter than its terms"

def parseCert (text : String) : Except String Cert := do
  let lines := (text.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty && !l.startsWith "c")
  match lines with
  | [] => throw "empty certificate"
  | head :: rest =>
    let hw := words head
    match hw with
    | ["linp", "1", ps, nvs, nes] =>
      let some p := ps.toNat? | throw "bad modulus"
      let some nv := nvs.toNat? | throw "bad variable count"
      let some ne := nes.toNat? | throw "bad equation count"
      let mut vars : Array FieldVar := #[]
      let mut eqs : Array Equation := #[]
      for line in rest do
        let ws := words line
        match ws with
        | "v" :: alo :: lits =>
          let some a := alo.toNat? | throw s!"bad clause index in: {line}"
          let some ls := lits.mapM String.toInt? | throw s!"bad literal in: {line}"
          vars := vars.push { alo := a, lits := ls }
        | "e" :: more =>
          let ns ← parseNats more
          match ns with
          | m :: r :: k :: tail =>
            let (ts, hints) ← takeTerms k tail
            eqs := eqs.push { mult := m, rhs := r, terms := ts, hints := hints }
          | _ => throw s!"short e line: {line}"
        | _ => throw s!"unknown line: {line}"
      if vars.size != nv || eqs.size != ne then
        throw "the header's counts do not match the lines"
      return { p := p, vars := vars, eqs := eqs.toList }
    | _ => throw "expected the header `linp 1 <p> <variables> <equations>`"

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, certPath] =>
    let cnfText ← IO.FS.readFile cnfPath
    let certText ← IO.FS.readFile certPath
    match parseCnf cnfText, parseCert certText with
    | .ok f, .ok c =>
      if check f c then
        IO.println s!"c linp_check: {f.size} clauses, modulus {c.p}, {c.vars.size} field variables, {c.eqs.length} equations"
        IO.println "s VERIFIED UNSAT"
        return 0
      else
        IO.println "s NOT VERIFIED"
        return 1
    | .error e, _ => IO.eprintln s!"formula: {e}"; return 2
    | _, .error e => IO.eprintln s!"certificate: {e}"; return 2
  | _ =>
    IO.eprintln "usage: linp_check FORMULA.cnf CERTIFICATE"
    return 2
