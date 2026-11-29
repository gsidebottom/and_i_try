/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Cnf

/-!
# Reading a DIMACS CNF file

`parseCnf` is the one piece of every checker's front end that is trusted: a
soundness theorem speaks about the formula it returns.  It is written so that
it can only err on the safe side.  Every clause it returns is a clause of the
file, literal for literal, and a formula with fewer clauses is no easier to
refute.
-/

namespace SatCert

/-- The words of a line: maximal runs of characters other than blanks and tabs. -/
def words (line : String) : List String :=
  ((line.replace "\t" " ").splitOn " ").filter (· ≠ "")

def parseInts (line : String) : Option (List Int) :=
  (words line).mapM String.toInt?

/-- The clauses of a DIMACS file in file order: the integers up to each `0`.
Comment lines (`c`) and the problem line (`p`) are skipped.  A line starting
with `%` ends the formula (the SATLIB end marker is `%` followed by a line
`0`, which is not an empty clause).  A last clause without its `0` is an
error. -/
def parseCnf (text : String) : Except String Cnf := do
  let mut clauses : Array Clause := #[]
  let mut cur : Array Int := #[]
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.startsWith "%" then
      break
    if line.isEmpty || line.startsWith "c" || line.startsWith "p" then
      continue
    match parseInts line with
    | none => throw s!"not a clause line: {line}"
    | some xs =>
      for x in xs do
        if x == 0 then
          clauses := clauses.push cur.toList
          cur := #[]
        else
          cur := cur.push x
  if !cur.isEmpty then
    throw "the last clause is not terminated by 0"
  return clauses

end SatCert
