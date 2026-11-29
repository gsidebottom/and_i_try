/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Cnf

/-!
# Facts about literals and clause lookup

Used by the soundness proofs of the checkers.  Core Lean only.
-/

namespace SatCert

theorem litTrue_zero (a : Assignment) : litTrue a 0 = false := by
  simp [litTrue]

theorem litTrue_neg (a : Assignment) {l : Int} (h : l ≠ 0) :
    litTrue a (-l) = !litTrue a l := by
  unfold litTrue
  rcases Int.lt_trichotomy l 0 with hl | hl | hl
  · have h1 : ¬ (0 < l) := by omega
    simp [h1, hl, Int.natAbs_neg]
  · exact absurd hl h
  · have h1 : ¬ (l < 0) := by omega
    simp [h1, hl, Int.natAbs_neg]

theorem clauseAt_mem {f : Cnf} {i : Nat} {c : Clause} (h : clauseAt f i = some c) : c ∈ f := by
  unfold clauseAt at h
  split at h
  · simp at h
  · exact Array.mem_of_getElem? h

end SatCert
