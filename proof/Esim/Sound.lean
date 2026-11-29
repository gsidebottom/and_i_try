/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import SatCert.Lemmas
import Esim.Basic

/-!
# The ESIM checker is sound

`Esim.check_sound`, at the end of this file: if `Esim.check f c = true` then
no assignment satisfies the formula `f`.  `Unsatisfiable` and `Satisfies` are
defined in `SatCert/Cnf.lean`, `check` in `Esim/Basic.lean`.  Core Lean only.

The argument.  Take a model `M` of `f`.  Its values on the inputs are one of
the patterns the checker tries: pattern number `pat M inputs`, which is bit
`i` of some block `blk`.  Follow that one bit through the block:

* a constant's signal has bit `i` equal to `M`'s value, because the clause
  that forces the constant is true in `M`;
* an input's signal has bit `i` equal to `M`'s value, by the choice of `i`
  and `blk`;
* a gate's signal has bit `i` equal to `M`'s value of its output, because the
  gate's clauses are true in `M` and force the output to the gate function
  of the arguments, and the bitwise operation computes that function on
  bit `i`.

The checker found a check clause all of whose literals are false at bit `i`
of the block.  By the three points they are false in `M`.  So `M` falsifies
a clause of `f`.
-/

namespace Esim

open SatCert

/-! ### Literals -/

theorem litTrue_pos (M : Assignment) {l : Int} (h : 0 < l) : litTrue M l = M l.natAbs := by
  simp [litTrue, h]

theorem litTrue_of_neg (M : Assignment) {l : Int} (h : l < 0) : litTrue M l = !M l.natAbs := by
  have h1 : ¬ (0 < l) := by omega
  simp [litTrue, h1, h]

/-- A literal is true when its variable has the literal's polarity. -/
theorem litTrue_eq (M : Assignment) {m : Int} (hm : m ≠ 0) :
    litTrue M m = (M m.natAbs == decide (0 < m)) := by
  rcases Int.lt_trichotomy m 0 with hneg | hz | hpos
  · have h1 : ¬ (0 < m) := by omega
    rw [litTrue_of_neg M hneg]
    simp [h1]
  · exact absurd hz hm
  · rw [litTrue_pos M hpos]
    simp [hpos]

/-! ### Constants -/

/-- The table of constants records only values that every model has. -/
def ConstOK (M : Assignment) (cv : Array (Option Bool)) : Prop :=
  ∀ v b, cv[v]? = some (some b) → M v = b

theorem litVal_false {M : Assignment} {cv : Array (Option Bool)} (h : ConstOK M cv) {l : Int}
    (hl : litVal cv l = some false) : litTrue M l = false := by
  unfold litVal at hl
  split at hl
  · rename_i b hb
    have hM := h _ _ hb
    rcases Int.lt_trichotomy l 0 with hneg | hz | hpos
    · have h1 : ¬ (0 < l) := by omega
      simp [h1] at hl
      rw [litTrue_of_neg M hneg, hM, hl]
      rfl
    · subst hz
      exact litTrue_zero M
    · simp [hpos] at hl
      rw [litTrue_pos M hpos, hM, hl]
  · simp at hl

theorem constOK_set {M : Assignment} {cv : Array (Option Bool)} (h : ConstOK M cv) {i : Nat}
    {b : Bool} (hb : M i = b) : ConstOK M (cv.setIfInBounds i (some b)) := by
  intro v b' hv
  rw [Array.getElem?_setIfInBounds] at hv
  split at hv
  · rename_i hiv
    split at hv
    · simp at hv
      subst hiv
      rw [← hv]
      exact hb
    · simp at hv
  · exact h v b' hv

/-- The constants the checker accepts hold in every model. -/
theorem checkConsts_sound {f : Cnf} {M : Assignment} (hs : Satisfies M f) :
    ∀ (consts : List (Lit × Nat)) (cv cv' : Array (Option Bool)),
      ConstOK M cv → checkConsts f cv consts = some cv' → ConstOK M cv'
  | [], cv, cv', h, he => by
    simp [checkConsts] at he
    subst he
    exact h
  | (l, ci) :: rest, cv, cv', h, he => by
    unfold checkConsts at he
    split at he
    · simp at he
    · rename_i c hc
      split at he
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hl0, _⟩, hall⟩ := hcond
        -- the clause is true in `M`, and every literal of it but `l` is false
        have hct := hs c (clauseAt_mem hc)
        unfold clauseTrue at hct
        rw [List.any_eq_true] at hct
        obtain ⟨m, hm, hmt⟩ := hct
        have hml : m = l := by
          rcases hall m hm with h1 | h2
          · exact h1
          · rw [litVal_false h h2] at hmt
            cases hmt
        subst hml
        have hval : M m.natAbs = decide (0 < m) := by
          rw [litTrue_eq M hl0] at hmt
          simpa using hmt
        exact checkConsts_sound hs rest _ cv' (constOK_set h hval) he
      · simp at he

/-! ### Gates -/

theorem litFalse_sound {M : Assignment} {cv : Array (Option Bool)} (h : ConstOK M cv) {g : Gate}
    {m : Lit} (hf : litFalse cv g (M g.a) (M g.b) (M g.c) (M g.d) m = true) : litTrue M m = false := by
  by_cases hm : m = 0
  · subst hm
    exact litTrue_zero M
  · unfold litFalse at hf
    split at hf
    · rename_i ha
      have e : m.natAbs = g.a := by simpa using ha
      rw [litTrue_eq M hm, e]
      cases hM : M g.a <;> cases hd : decide (0 < m) <;> simp_all
    · split at hf
      · rename_i hb
        have e : m.natAbs = g.b := by simpa using hb
        rw [litTrue_eq M hm, e]
        cases hM : M g.b <;> cases hd : decide (0 < m) <;> simp_all
      · split at hf
        · rename_i hc
          have e : m.natAbs = g.c := by simpa using hc
          rw [litTrue_eq M hm, e]
          cases hM : M g.c <;> cases hd : decide (0 < m) <;> simp_all
        · split at hf
          · rename_i hd'
            have e : m.natAbs = g.d := by simpa using hd'
            rw [litTrue_eq M hm, e]
            cases hM : M g.d <;> cases hd : decide (0 < m) <;> simp_all
          · exact litVal_false h (by simpa using hf)

/-- A clause that is true in `M` and forces the gate's output under `M`'s
values of the arguments gives the output's value in `M`. -/
theorem forces_sound {M : Assignment} {cv : Array (Option Bool)} (h : ConstOK M cv) {g : Gate}
    {want : Bool} {c : Clause} (hc : clauseTrue M c = true)
    (hf : forces cv g (M g.a) (M g.b) (M g.c) (M g.d) want c = true) : M g.out = want := by
  unfold clauseTrue at hc
  rw [List.any_eq_true] at hc
  obtain ⟨m, hm, hmt⟩ := hc
  unfold forces at hf
  rw [List.all_eq_true] at hf
  have hmf := hf m hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmf
  rcases hmf with ⟨hout, hpol⟩ | hfalse
  · have hm0 : m ≠ 0 := by
      intro e
      subst e
      simp [litTrue_zero] at hmt
    rw [litTrue_eq M hm0, hout] at hmt
    rw [← hpol]
    simpa using hmt
  · rw [litFalse_sound h hfalse] at hmt
    cases hmt

/-- A justified gate computes its output in every model. -/
theorem gateOK_sound {f : Cnf} {M : Assignment} {cv : Array (Option Bool)} (hs : Satisfies M f)
    (h : ConstOK M cv) {g : Gate} (hg : gateOK f cv g = true) :
    M g.out = g.eval (M g.a) (M g.b) (M g.c) (M g.d) := by
  unfold gateOK at hg
  rw [List.all_eq_true] at hg
  have h1 := hg (M g.a) (by cases M g.a <;> simp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (M g.b) (by cases M g.b <;> simp)
  rw [List.all_eq_true] at h2
  have h3 := h2 (M g.c) (by cases M g.c <;> simp)
  rw [List.all_eq_true] at h3
  have h4 := h3 (M g.d) (by cases M g.d <;> simp)
  rw [List.any_eq_true] at h4
  obtain ⟨ci, _, hci⟩ := h4
  split at hci
  · rename_i c hc
    exact forces_sound h (hs c (clauseAt_mem hc)) hci
  · cases hci

/-! ### One bit of the signals -/

theorem mask_testBit {W i : Nat} (hi : i < W) : (2 ^ W - 1).testBit i = true := by
  simp [hi]

theorem toNat_le_one (x : Bool) : x.toNat ≤ 1 := by
  cases x <;> decide

/-- Bit `i` of a two-argument table function is the table's entry for bits
`i` of the arguments. -/
theorem lut2_testBit {mask i : Nat} (hm : mask.testBit i = true) (t a b : Nat) :
    (lut2 mask t a b).testBit i = t.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat) := by
  cases h0 : t.testBit 0 <;> cases h1 : t.testBit 1 <;> cases h2 : t.testBit 2 <;>
    cases h3 : t.testBit 3 <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    simp [lut2, h0, h1, h2, h3, ha, hb, hm]

/-- Bit `i` of a three-argument table function is the table's entry for bits
`i` of the arguments. -/
theorem lut3_testBit {mask i : Nat} (hm : mask.testBit i = true) (tt a b c : Nat) :
    (lut3 mask tt a b c).testBit i =
      tt.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat + 4 * (c.testBit i).toNat) := by
  -- the low four bits of the table, the next four, and the low eight
  have lo : ∀ k, k < 4 → (tt % 16).testBit k = tt.testBit k := by
    intro k hk
    have e := Nat.testBit_mod_two_pow tt 4 k
    rw [show (2 : Nat) ^ 4 = 16 by rfl] at e
    rw [e]
    simp [hk]
  have hi : ∀ k, (tt / 16).testBit k = tt.testBit (k + 4) := by
    intro k
    have e := Nat.testBit_div_two_pow (n := 4) tt k
    rw [show (2 : Nat) ^ 4 = 16 by rfl] at e
    exact e
  have hi' : ∀ k, k < 4 → (tt / 16 % 16).testBit k = tt.testBit (k + 4) := by
    intro k hk
    have e := Nat.testBit_mod_two_pow (tt / 16) 4 k
    rw [show (2 : Nat) ^ 4 = 16 by rfl] at e
    rw [e, hi]
    simp [hk]
  have lo8 : ∀ k, k < 8 → (tt % 256).testBit k = tt.testBit k := by
    intro k hk
    have e := Nat.testBit_mod_two_pow tt 8 k
    rw [show (2 : Nat) ^ 8 = 256 by rfl] at e
    rw [e]
    simp [hk]
  have hj : (a.testBit i).toNat + 2 * (b.testBit i).toNat < 4 := by
    have := toNat_le_one (a.testBit i)
    have := toNat_le_one (b.testBit i)
    omega
  have hidx : (a.testBit i).toNat + 2 * (b.testBit i).toNat + 4 * (c.testBit i).toNat < 8 := by
    have := toNat_le_one (c.testBit i)
    omega
  have l0 := lut2_testBit hm tt a b
  have l1 := lut2_testBit hm (tt / 16) a b
  rw [hi] at l1
  unfold lut3
  split
  · -- the XOR of three
    rename_i h
    have h' : tt % 256 = 150 := by simpa using h
    rw [← lo8 _ hidx, h', Nat.testBit_xor, Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide
  · split
    · -- its negation
      rename_i h
      have h' : tt % 256 = 105 := by simpa using h
      rw [← lo8 _ hidx, h', Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, hm]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide
    · split
      · -- a table that does not depend on `c`
        rename_i h
        have h' : tt % 16 = tt / 16 % 16 := by simpa using h
        rw [l0]
        cases c.testBit i
        · simp
        · simp only [Bool.toNat_true, Nat.mul_one]
          rw [← hi' _ hj, ← lo _ hj, h']
      · split
        · -- zero where `c` is zero
          rename_i h
          have h' : tt % 16 = 0 := by simpa using h
          rw [Nat.testBit_and, l1]
          cases c.testBit i
          · simp only [Bool.false_and, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
            rw [← lo _ hj, h']
            simp
          · simp
        · split
          · -- zero where `c` is one
            rename_i h
            have h' : tt / 16 % 16 = 0 := by simpa using h
            rw [Nat.testBit_and, Nat.testBit_xor, hm, l0]
            cases c.testBit i
            · simp
            · simp only [Bool.toNat_true, Nat.mul_one, Bool.true_xor, Bool.not_true, Bool.false_and]
              rw [← hi' _ hj, h']
              simp
          · -- the general case: `c` chooses between the two halves of the table
            simp only [Nat.testBit_xor, Nat.testBit_and, l0, l1]
            cases c.testBit i
            · simp
            · simp only [Bool.toNat_true, Nat.mul_one, Bool.true_and]
              cases tt.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat) <;>
                cases tt.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat + 4) <;> rfl

/-- Bit `i` of a four-argument table function is the table's entry for bits
`i` of the arguments. -/
theorem lut4_testBit {mask i : Nat} (hm : mask.testBit i = true) (tt a b c d : Nat) :
    (lut4 mask tt a b c d).testBit i =
      tt.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat + 4 * (c.testBit i).toNat +
        8 * (d.testBit i).toNat) := by
  have hi : ∀ k, (tt / 256).testBit k = tt.testBit (k + 8) := by
    intro k
    have e := Nat.testBit_div_two_pow (n := 8) tt k
    rw [show (2 : Nat) ^ 8 = 256 by rfl] at e
    exact e
  have lo8 : ∀ k, k < 8 → (tt % 256).testBit k = tt.testBit k := by
    intro k hk
    have e := Nat.testBit_mod_two_pow tt 8 k
    rw [show (2 : Nat) ^ 8 = 256 by rfl] at e
    rw [e]
    simp [hk]
  have hi8 : ∀ k, k < 8 → (tt / 256 % 256).testBit k = tt.testBit (k + 8) := by
    intro k hk
    have e := Nat.testBit_mod_two_pow (tt / 256) 8 k
    rw [show (2 : Nat) ^ 8 = 256 by rfl] at e
    rw [e, hi]
    simp [hk]
  have hidx : (a.testBit i).toNat + 2 * (b.testBit i).toNat + 4 * (c.testBit i).toNat < 8 := by
    have := toNat_le_one (a.testBit i)
    have := toNat_le_one (b.testBit i)
    have := toNat_le_one (c.testBit i)
    omega
  have l0 := lut3_testBit hm tt a b c
  have l1 := lut3_testBit hm (tt / 256) a b c
  rw [hi] at l1
  unfold lut4
  split
  · -- a table that does not depend on `d`
    rename_i h
    have h' : tt % 256 = tt / 256 % 256 := by simpa using h
    rw [l0]
    cases d.testBit i
    · simp
    · simp only [Bool.toNat_true, Nat.mul_one]
      rw [← hi8 _ hidx, ← lo8 _ hidx, h']
  · -- `d` chooses between the two halves of the table
    simp only [Nat.testBit_xor, Nat.testBit_and, l0, l1]
    cases d.testBit i
    · simp
    · simp only [Bool.toNat_true, Nat.mul_one, Bool.true_and]
      cases tt.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat + 4 * (c.testBit i).toNat) <;>
        cases tt.testBit ((a.testBit i).toNat + 2 * (b.testBit i).toNat + 4 * (c.testBit i).toNat + 8) <;> rfl

/-- At bit `i`, every variable marked in `d` has the value `M` gives it. -/
def Inv (M : Assignment) (i : Nat) (s : Array Nat) (d : Array Bool) : Prop :=
  s.size = d.size ∧ ∀ v, d[v]? = some true → (rd s v).testBit i = M v

theorem rd_set_self {s : Array Nat} {v : Nat} (x : Nat) (hv : v < s.size) :
    rd (s.setIfInBounds v x) v = x := by
  simp [rd, hv]

theorem rd_set_ne {s : Array Nat} {v w : Nat} (x : Nat) (h : v ≠ w) :
    rd (s.setIfInBounds v x) w = rd s w := by
  simp [rd, h]

theorem getD_true {d : Array Bool} {v : Nat} (h : d.getD v false = true) : d[v]? = some true := by
  rw [Array.getD_eq_getD_getElem?] at h
  cases hv : d[v]? with
  | none => simp [hv] at h
  | some b =>
    simp [hv] at h
    rw [h]

theorem inv_set {M : Assignment} {i : Nat} {s : Array Nat} {d : Array Bool} (h : Inv M i s d)
    {v x : Nat} (hv : v < d.size) (hx : x.testBit i = M v) :
    Inv M i (s.setIfInBounds v x) (d.setIfInBounds v true) := by
  refine ⟨by simp [h.1], ?_⟩
  intro w hw
  by_cases hvw : v = w
  · subst hvw
    rw [rd_set_self x (by rw [h.1]; exact hv)]
    exact hx
  · rw [rd_set_ne x hvw]
    rw [Array.getElem?_setIfInBounds_ne hvw] at hw
    exact h.2 w hw

theorem inv_base {M : Assignment} {cv : Array (Option Bool)} {i mask : Nat} (hc : ConstOK M cv)
    (hm : mask.testBit i = true) :
    Inv M i (cv.map (fun o => if o == some true then mask else 0)) (cv.map Option.isSome) := by
  refine ⟨by simp, ?_⟩
  intro v hv
  rw [Array.getElem?_map] at hv
  cases hcv : cv[v]? with
  | none => simp [hcv] at hv
  | some o =>
    cases o with
    | none => simp [hcv] at hv
    | some b =>
      have hM := hc v b hcv
      simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_map, hcv, Option.map_some,
        Option.getD_some]
      cases b
      · simp [hM]
      · simp [hM, hm]

theorem setInputs_spec {M : Assignment} {i B mask : Nat} {low : Array Nat} {blk : Nat} :
    ∀ (vs : List Nat) (k : Nat) (s : Array Nat) (d d' : Array Bool),
      Inv M i s d → markInputs d vs = some d' →
      (∀ j v, vs[j]? = some v → (inputSig B mask low blk (k + j)).testBit i = M v) →
      Inv M i (setInputs B mask low blk s vs k) d'
  | [], k, s, d, d', h, hm, _ => by
    simp [markInputs] at hm
    subst hm
    simpa [setInputs] using h
  | v :: vs, k, s, d, d', h, hm, hin => by
    unfold markInputs at hm
    split at hm
    · rename_i hv
      unfold setInputs
      refine setInputs_spec vs (k + 1) _ _ d' (inv_set h hv (by simpa using hin 0 v rfl)) hm ?_
      intro j w hj
      have := hin (j + 1) w (by simpa using hj)
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact this
    · simp at hm

theorem runGates_spec {f : Cnf} {M : Assignment} {cv : Array (Option Bool)} {i mask : Nat}
    (hs : Satisfies M f) (hc : ConstOK M cv) (hm : mask.testBit i = true) :
    ∀ (gs : List Gate) (s : Array Nat) (d d' : Array Bool),
      Inv M i s d → checkGates f cv d gs = some d' → Inv M i (runGates mask s gs) d'
  | [], s, d, d', h, hg => by
    simp [checkGates] at hg
    subst hg
    simpa [runGates] using h
  | g :: gs, s, d, d', h, hg => by
    unfold checkGates at hg
    split at hg
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨ha, hb⟩, hcm⟩, hdm⟩, hout⟩, hok⟩ := hcond
      unfold runGates
      refine runGates_spec hs hc hm gs _ _ d' (inv_set h hout ?_) hg
      unfold evalGate
      rw [lut4_testBit hm, h.2 g.a (getD_true ha), h.2 g.b (getD_true hb), h.2 g.c (getD_true hcm),
        h.2 g.d (getD_true hdm)]
      exact (gateOK_sound hs hc hok).symm
    · simp at hg

/-! ### Checks -/

theorem resolveChecks_spec {f : Cnf} {d : Array Bool} :
    ∀ (cis : List Nat) (cls : List Clause), resolveChecks f d cis = some cls →
      ∀ c ∈ cls, c ∈ f ∧ ∀ m ∈ c, m ≠ 0 ∧ d[m.natAbs]? = some true
  | [], cls, h, c, hc => by
    simp [resolveChecks] at h
    subst h
    simp at hc
  | ci :: rest, cls, h, c, hc => by
    unfold resolveChecks at h
    split at h
    · rename_i c0 cs hc0 hrest
      split at h
      · rename_i hall
        simp at h
        subst h
        rcases List.mem_cons.mp hc with rfl | hc'
        · refine ⟨clauseAt_mem hc0, ?_⟩
          intro m hm
          rw [List.all_eq_true] at hall
          have := hall m hm
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
          exact ⟨this.1, getD_true this.2⟩
        · exact resolveChecks_spec rest cs hrest c hc'
      · simp at h
    · simp at h

/-- Bit `i` of a clause's mask says the clause is false in `M`. -/
theorem falseMask_testBit {M : Assignment} {i mask : Nat} {s : Array Nat} {d : Array Bool}
    (h : Inv M i s d) (hm : mask.testBit i = true) :
    ∀ (c : Clause), (∀ m ∈ c, m ≠ 0 ∧ d[m.natAbs]? = some true) →
      (falseMask mask s c).testBit i = !clauseTrue M c
  | [], _ => by simp [falseMask, clauseTrue, hm]
  | m :: ms, hc => by
    have ih := falseMask_testBit h hm ms (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    obtain ⟨hm0, hd⟩ := hc m List.mem_cons_self
    have hv := h.2 _ hd
    have hct : clauseTrue M (m :: ms) = (litTrue M m || clauseTrue M ms) := by simp [clauseTrue]
    unfold falseMask
    rw [Nat.testBit_and, ih, hct, litTrue_eq M hm0]
    by_cases hpos : 0 < m
    · simp only [hpos, if_true, Nat.testBit_xor, hv, hm]
      cases M m.natAbs <;> cases clauseTrue M ms <;> simp
    · simp only [hpos, if_false, hv]
      cases M m.natAbs <;> cases clauseTrue M ms <;> simp

theorem anyFalse_testBit {M : Assignment} {i mask : Nat} {s : Array Nat} {d : Array Bool}
    (h : Inv M i s d) (hm : mask.testBit i = true) :
    ∀ (cls : List Clause), (∀ c ∈ cls, ∀ m ∈ c, m ≠ 0 ∧ d[m.natAbs]? = some true) →
      (anyFalse mask s cls).testBit i = true → ∃ c ∈ cls, clauseTrue M c = false
  | [], _, ht => by simp [anyFalse] at ht
  | c :: cs, hc, ht => by
    unfold anyFalse at ht
    rw [Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rw [falseMask_testBit h hm c (hc c List.mem_cons_self)] at h1
      exact ⟨c, List.mem_cons_self, by simpa using h1⟩
    · obtain ⟨c', hc', hf⟩ :=
        anyFalse_testBit h hm cs (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨c', List.mem_cons_of_mem _ hc', hf⟩

/-! ### The pattern of a model -/

/-- The number of the input pattern `M` has: bit `k` is `M`'s value of input `k`. -/
def pat (M : Assignment) : List Nat → Nat
  | [] => 0
  | v :: vs => (M v).toNat + 2 * pat M vs

theorem pat_lt (M : Assignment) : ∀ vs : List Nat, pat M vs < 2 ^ vs.length
  | [] => by simp [pat]
  | v :: vs => by
    have ih := pat_lt M vs
    have hb : (M v).toNat ≤ 1 := by cases M v <;> simp
    simp only [pat, List.length_cons, Nat.pow_succ]
    omega

theorem pat_testBit (M : Assignment) :
    ∀ (vs : List Nat) (j v : Nat), vs[j]? = some v → (pat M vs).testBit j = M v
  | [], j, v, h => by simp at h
  | w :: vs, 0, v, h => by
    simp at h
    subst h
    simp only [pat, Nat.testBit_zero]
    cases M w <;> simp <;> omega
  | w :: vs, j + 1, v, h => by
    have ih := pat_testBit M vs j v (by simpa using h)
    have e : ((M w).toNat + 2 * pat M vs) / 2 = pat M vs := by
      cases M w <;> simp <;> omega
    simp only [pat, Nat.testBit_succ, e]
    exact ih

theorem foldl_low_testBit (k : Nat) : ∀ (l : List Nat) (acc j : Nat),
    (l.foldl (fun acc i => if i.testBit k then acc ||| 2 ^ i else acc) acc).testBit j =
      (acc.testBit j || (decide (j ∈ l) && j.testBit k))
  | [], acc, j => by simp
  | x :: xs, acc, j => by
    rw [List.foldl_cons, foldl_low_testBit k xs]
    by_cases hxj : x = j
    · subst hxj
      cases x.testBit k <;> simp
    · have hjx : j ≠ x := fun e => hxj e.symm
      cases x.testBit k
      · simp [hjx]
      · simp [hxj, hjx]

theorem lowPattern_testBit {w k i : Nat} (hi : i < w) : (lowPattern w k).testBit i = i.testBit k := by
  unfold lowPattern
  rw [foldl_low_testBit]
  simp [hi]

/-- The signal of input `k` has, at the bit and block of pattern `P`, bit `k` of `P`. -/
theorem inputSig_testBit (B P k : Nat) :
    (inputSig B (2 ^ 2 ^ B - 1) ((List.range B).map (lowPattern (2 ^ B))).toArray (P / 2 ^ B) k).testBit
      (P % 2 ^ B) = P.testBit k := by
  have hi : P % 2 ^ B < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
  unfold inputSig
  by_cases hk : k < B
  · simp only [hk, if_true, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [lowPattern_testBit hi, Nat.testBit_mod_two_pow]
    simp [hk]
  · simp only [hk, if_false]
    have e : P.testBit k = (P / 2 ^ B).testBit (k - B) := by
      rw [Nat.testBit_div_two_pow]
      congr 1
      omega
    rw [e]
    cases (P / 2 ^ B).testBit (k - B)
    · simp
    · simp [mask_testBit hi]

theorem allFrom_spec {p : Nat → Bool} :
    ∀ {lo len : Nat}, allFrom p lo len = true → ∀ i, lo ≤ i → i < lo + len → p i = true
  | _, 0, _, i, h1, h2 => by omega
  | lo, len + 1, h, i, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases e : i = lo
    · subst e
      exact h.1
    · exact allFrom_spec h.2 i (by omega) (by omega)

theorem allBelowPar_spec {p : Nat → Bool} {n k : Nat} (hk : 0 < k) (h : allBelowPar p n k = true) :
    ∀ i, i < n → p i = true := by
  intro i hi
  unfold allBelowPar at h
  simp only [List.all_eq_true, List.mem_map, List.mem_range] at h
  have hc : 0 < n / k + 1 := Nat.succ_pos _
  -- the piece of `i`
  have hq : i / (n / k + 1) < k := by
    rw [Nat.div_lt_iff_lt_mul hc]
    have e := Nat.div_add_mod n k
    have em := Nat.mod_lt n hk
    rw [Nat.mul_add, Nat.mul_one] at *
    have : k * (n / k) + n % k = n := e
    omega
  have ht := h _ ⟨i / (n / k + 1), hq, rfl⟩
  -- the task's value is the test of its piece
  have hr := Nat.div_add_mod i (n / k + 1)
  have hrl := Nat.mod_lt i hc
  rw [Nat.mul_comm] at hr
  exact allFrom_spec ht i (by omega) (by omega)

/-! ### The theorem -/

/-- **Soundness of the ESIM checker.**  If the checker accepts a certificate
for a formula, the formula has no satisfying assignment. -/
theorem check_sound (f : Cnf) (c : Cert) (h : check f c = true) : Unsatisfiable f := by
  intro M hs
  unfold check at h
  split at h
  · cases h
  · rename_i cv hcv
    split at h
    · cases h
    · rename_i d1 hd1
      split at h
      · cases h
      · rename_i d2 hd2
        split at h
        · cases h
        · rename_i cls hcls
          have hconst : ConstOK M cv :=
            checkConsts_sound hs c.consts _ cv (by
              intro v b hv
              rw [Array.getElem?_replicate] at hv
              split at hv <;> simp at hv) hcv
          -- the model's pattern, as a bit of a block
          have hB : min c.inputs.length maxLogBlock ≤ c.inputs.length := Nat.min_le_left _ _
          have hi : pat M c.inputs % 2 ^ min c.inputs.length maxLogBlock <
              2 ^ min c.inputs.length maxLogBlock := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hmask := mask_testBit hi
          have hblk : pat M c.inputs / 2 ^ min c.inputs.length maxLogBlock <
              2 ^ (c.inputs.length - min c.inputs.length maxLogBlock) := by
            apply Nat.div_lt_of_lt_mul
            rw [← Nat.pow_add, Nat.add_sub_cancel' hB]
            exact pat_lt M c.inputs
          have hblock := allBelowPar_spec (by decide) h _ hblk
          unfold blockOK at hblock
          have hinv1 := setInputs_spec c.inputs 0 _ _ d1 (inv_base hconst hmask) hd1 (by
            intro j v hj
            rw [Nat.zero_add, inputSig_testBit]
            exact pat_testBit M c.inputs j v hj)
          have hinv2 := runGates_spec hs hconst hmask c.gates _ _ d2 hinv1 hd2
          have hspec := resolveChecks_spec c.checks cls hcls
          have hU := hmask
          rw [← eq_of_beq hblock] at hU
          obtain ⟨c0, hc0, hfalse⟩ :=
            anyFalse_testBit hinv2 hmask cls (fun x hx => (hspec x hx).2) hU
          have hc0t := hs c0 (hspec c0 hc0).1
          rw [hfalse] at hc0t
          cases hc0t

end Esim
