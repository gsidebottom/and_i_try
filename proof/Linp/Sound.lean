/-
Copyright (c) 2026 Greg Sidebottom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Sidebottom
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import SatCert.Lemmas
import Linp.Basic

/-!
# The LINP checker is sound

`Linp.check_sound`, at the end of this file: if `Linp.check f c = true` then
no assignment satisfies the formula `f`.  `Unsatisfiable` and `Satisfies` are
defined in `SatCert/Cnf.lean`, `check` in `Linp/Basic.lean`.

The argument.  Take a model of `f`.  Read from it a value for every field
variable: the position of the first literal of the variable that is true
(there is one, by the variable's check).  These values satisfy every
equation: were a tuple of them to violate one, the clause the certificate
names for that tuple would have all its literals false.  Summing the
multiplied equations gives `0 = c (mod p)` with `c` not `0`, which no values
satisfy.
-/

namespace Linp

open SatCert

/-! ### The value a model gives a field variable -/

/-- The position of the first literal of field variable `x` that is true. -/
def val (a : Assignment) (vars : Array FieldVar) (x : Nat) : Nat :=
  match vars[x]? with
  | some v => v.lits.findIdx (litTrue a)
  | none => 0

/-- A checked field variable has `p` literals and one of them is true in every model. -/
theorem exists_true_lit {f : Cnf} {a : Assignment} (hs : Satisfies a f) {p : Nat} {v : FieldVar}
    (hv : checkVar f p v = true) : v.lits.length = p ∧ ∃ l ∈ v.lits, litTrue a l = true := by
  unfold checkVar at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨hlen, hrest⟩ := hv
  refine ⟨hlen, ?_⟩
  split at hrest
  · -- two complementary literals: one of them is true
    rw [List.any_eq_true] at hrest
    obtain ⟨l, hl, hl2⟩ := hrest
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hl2
    obtain ⟨hne, hneg⟩ := hl2
    cases hlt : litTrue a l with
    | true => exact ⟨l, hl, hlt⟩
    | false => exact ⟨-l, hneg, by rw [litTrue_neg a hne, hlt]; rfl⟩
  · -- a clause of the formula inside the variable's literals
    split at hrest
    · rename_i c hc
      have hct := hs c (clauseAt_mem hc)
      unfold clauseTrue at hct
      rw [List.any_eq_true] at hct
      obtain ⟨l, hl, hlt⟩ := hct
      rw [List.all_eq_true] at hrest
      have := hrest l hl
      simp only [List.contains_iff_mem] at this
      exact ⟨l, this, hlt⟩
    · simp at hrest

/-- The value read for a checked field variable is below `p` and its literal is true. -/
theorem val_spec {f : Cnf} {a : Assignment} (hs : Satisfies a f) {p : Nat} {vars : Array FieldVar}
    {x : Nat} (hx : x < vars.size) (hv : checkVar f p vars[x] = true) :
    val a vars x < p ∧ ∃ l, valueLit vars x (val a vars x) = some l ∧ litTrue a l = true := by
  obtain ⟨hlen, hex⟩ := exists_true_lit hs hv
  have hget : vars[x]? = some vars[x] := Array.getElem?_eq_getElem hx
  have hlt : vars[x].lits.findIdx (litTrue a) < vars[x].lits.length :=
    List.findIdx_lt_length_of_exists hex
  have hval : val a vars x = vars[x].lits.findIdx (litTrue a) := by
    simp [val, hget]
  refine ⟨by rw [hval, ← hlen]; exact hlt, vars[x].lits[vars[x].lits.findIdx (litTrue a)], ?_, ?_⟩
  · simp [valueLit, hget, hval, List.getElem?_eq_getElem hlt]
  · exact List.findIdx_getElem

/-! ### Equations -/

theorem mem_tuples {p : Nat} : ∀ {k : Nat} {t : List Nat},
    t.length = k → (∀ b ∈ t, b < p) → t ∈ tuples p k
  | 0, t, hl, _ => by
    have : t = [] := List.length_eq_zero_iff.mp hl
    simp [tuples, this]
  | k + 1, [], hl, _ => by simp at hl
  | k + 1, b :: t, hl, hb => by
    simp only [tuples, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨b, hb b (by simp), t,
      mem_tuples (by simpa using hl) (fun b' hb' => hb b' (by simp [hb'])), rfl⟩

/-- A checked list of tuples: each tuple satisfies the equation or a clause forbids it. -/
theorem checkTuples_spec {f : Cnf} {vars : Array FieldVar} {p rhs : Nat}
    {terms : List (Nat × Nat)} : ∀ {ts : List (List Nat)} {hints : List Nat},
    checkTuples f vars p rhs terms ts hints = true →
    ∀ t ∈ ts, dotTerms terms t % p = rhs % p ∨ ∃ c ∈ f, forbids vars terms t c = true
  | [], _, _, t, ht => by simp at ht
  | t0 :: ts, hints, h, t, ht => by
    unfold checkTuples at h
    by_cases heq : dotTerms terms t0 % p = rhs % p
    · rw [if_pos heq] at h
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact Or.inl heq
      · exact checkTuples_spec h t ht'
    · rw [if_neg heq] at h
      cases hints with
      | nil => simp at h
      | cons hd hs =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        rcases List.mem_cons.mp ht with rfl | ht'
        · right
          cases hc : clauseAt f hd with
          | none => simp [hc] at h1
          | some c =>
            simp only [hc] at h1
            exact ⟨c, clauseAt_mem hc, h1⟩
        · exact checkTuples_spec h2 t ht'

theorem negatesSome_map {vars : Array FieldVar} {V : Nat → Nat} {l : Lit} :
    ∀ {terms : List (Nat × Nat)},
      negatesSome vars terms (terms.map (fun t => V t.1)) l = true →
      ∃ t ∈ terms, valueLit vars t.1 (V t.1) = some (-l)
  | [], h => by simp [negatesSome] at h
  | (x, c) :: ts, h => by
    simp only [List.map_cons, negatesSome, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨(x, c), by simp, h⟩
    · obtain ⟨t, ht, hv⟩ := negatesSome_map h
      exact ⟨t, by simp [ht], hv⟩

/-- The values read from a model satisfy every checked equation. -/
theorem eq_holds {f : Cnf} {a : Assignment} (hs : Satisfies a f) {vars : Array FieldVar} {p : Nat}
    (hvars : ∀ (x : Nat) (hx : x < vars.size), checkVar f p vars[x] = true)
    {e : Equation} (he : checkEq f vars p e = true) :
    dotTerms e.terms (e.terms.map (fun t => val a vars t.1)) % p = e.rhs % p := by
  unfold checkEq at he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  obtain ⟨hidx, htup⟩ := he
  have hval : ∀ t ∈ e.terms, val a vars t.1 < p ∧
      ∃ l, valueLit vars t.1 (val a vars t.1) = some l ∧ litTrue a l = true :=
    fun t ht => val_spec hs (hidx t ht) (hvars t.1 (hidx t ht))
  have hmem : e.terms.map (fun t => val a vars t.1) ∈ tuples p e.terms.length := by
    apply mem_tuples (by simp)
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    exact (hval t ht).1
  rcases checkTuples_spec htup _ hmem with h | ⟨c, hc, hf⟩
  · exact h
  · exfalso
    have hct := hs c hc
    unfold clauseTrue at hct
    rw [List.any_eq_true] at hct
    obtain ⟨l, hl, hlt⟩ := hct
    unfold forbids at hf
    rw [List.all_eq_true] at hf
    obtain ⟨t, ht, hv⟩ := negatesSome_map (hf l hl)
    obtain ⟨_, l', hl', hl't⟩ := hval t ht
    rw [hv] at hl'
    cases hl'
    have hne : l ≠ 0 := by
      rintro rfl
      simp [litTrue_zero] at hl't
    rw [litTrue_neg a hne, hlt] at hl't
    simp at hl't

/-! ### The linear combination, in `ZMod p` -/

variable {p : Nat}

/-- `sum_j l_j * V (i + j)`. -/
def dotFrom (V : Nat → ZMod p) : List Nat → Nat → ZMod p
  | [], _ => 0
  | c :: cs, i => (c : ZMod p) * V i + dotFrom V cs (i + 1)

/-- The coefficient totals applied to the values. -/
def total (V : Nat → ZMod p) (acc : Array Nat) : ZMod p := dotFrom V acc.toList 0

/-- `sum coef * V var` over an equation's terms. -/
def dotV (V : Nat → ZMod p) : List (Nat × Nat) → ZMod p
  | [] => 0
  | (x, c) :: ts => (c : ZMod p) * V x + dotV V ts

theorem dotTerms_cast (W : Nat → Nat) : ∀ terms : List (Nat × Nat),
    ((dotTerms terms (terms.map (fun t => W t.1)) : ℕ) : ZMod p) =
      dotV (fun x => (W x : ZMod p)) terms
  | [] => by simp [dotTerms, dotV]
  | (x, c) :: ts => by
    simp only [List.map_cons, dotTerms, dotV, Nat.cast_add, Nat.cast_mul]
    rw [dotTerms_cast W ts]

theorem dotFrom_modify (V : Nat → ZMod p) (g : Nat → Nat) :
    ∀ (l : List Nat) (x i : Nat) (hx : x < l.length),
      dotFrom V (l.modify x g) i =
        dotFrom V l i + ((g l[x] : ZMod p) - (l[x] : ZMod p)) * V (i + x)
  | [], x, i, hx => by simp at hx
  | c :: cs, 0, i, _ => by
    simp only [List.modify_zero_cons, dotFrom, List.getElem_cons_zero, Nat.add_zero]
    ring
  | c :: cs, x + 1, i, hx => by
    have ih := dotFrom_modify V g cs x (i + 1) (by simpa using hx)
    simp only [List.modify_succ_cons, dotFrom, List.getElem_cons_succ]
    rw [ih, show i + 1 + x = i + (x + 1) by omega]
    ring

theorem total_modify (V : Nat → ZMod p) (g : Nat → Nat) (acc : Array Nat) (x : Nat)
    (hx : x < acc.size) :
    total V (acc.modify x g) = total V acc + ((g acc[x] : ZMod p) - (acc[x] : ZMod p)) * V x := by
  unfold total
  rw [Array.toList_modify, dotFrom_modify V g acc.toList x 0 (by simpa using hx)]
  simp

theorem size_addTerms (m : Nat) : ∀ (terms : List (Nat × Nat)) (acc : Array Nat),
    (addTerms p m acc terms).size = acc.size
  | [], acc => by simp [addTerms]
  | (x, c) :: ts, acc => by
    simp only [addTerms]
    rw [size_addTerms m ts, Array.size_modify]

theorem total_addTerms (V : Nat → ZMod p) (m : Nat) :
    ∀ (terms : List (Nat × Nat)) (acc : Array Nat), (∀ t ∈ terms, t.1 < acc.size) →
      total V (addTerms p m acc terms) = total V acc + (m : ZMod p) * dotV V terms
  | [], acc, _ => by simp [addTerms, dotV]
  | (x, c) :: ts, acc, h => by
    have hx : x < acc.size := h (x, c) (by simp)
    simp only [addTerms, dotV]
    rw [total_addTerms V m ts _ (by
          intro t ht
          rw [Array.size_modify]
          exact h t (by simp [ht])),
        total_modify V _ acc x hx, ZMod.natCast_mod]
    push_cast
    ring

theorem combine_snd_lt (hp : 0 < p) : ∀ (es : List Equation) (acc : Array Nat) (r : Nat),
    r < p → (combine p acc r es).2 < p
  | [], _, _, hr => by simpa [combine] using hr
  | e :: es, acc, r, _ => by
    simp only [combine]
    exact combine_snd_lt hp es _ _ (Nat.mod_lt _ hp)

/-- Where the values satisfy every equation, the change in the coefficient
totals equals the change in the right-hand-side total. -/
theorem combine_spec (V : Nat → ZMod p) :
    ∀ (es : List Equation) (acc : Array Nat) (r : Nat),
      (∀ e ∈ es, ∀ t ∈ e.terms, t.1 < acc.size) →
      (∀ e ∈ es, dotV V e.terms = (e.rhs : ZMod p)) →
      total V (combine p acc r es).1 - total V acc =
        ((combine p acc r es).2 : ZMod p) - (r : ZMod p)
  | [], acc, r, _, _ => by simp [combine]
  | e :: es, acc, r, hidx, heq => by
    simp only [combine]
    have ih := combine_spec V es (addTerms p e.mult acc e.terms) ((r + e.mult * e.rhs) % p)
      (by
        intro e' he' t ht
        rw [size_addTerms]
        exact hidx e' (by simp [he']) t ht)
      (fun e' he' => heq e' (by simp [he']))
    have h1 := total_addTerms V e.mult e.terms acc (hidx e (by simp))
    have h2 := heq e (by simp)
    have h3 : (((r + e.mult * e.rhs) % p : ℕ) : ZMod p) =
        (r : ZMod p) + (e.mult : ZMod p) * (e.rhs : ZMod p) := by
      rw [ZMod.natCast_mod]
      push_cast
      ring
    rw [h3, h1, h2] at ih
    linear_combination ih

theorem dotFrom_zero (V : Nat → ZMod p) : ∀ (l : List Nat) (i : Nat),
    (∀ c ∈ l, c = 0) → dotFrom V l i = 0
  | [], _, _ => rfl
  | c :: cs, i, h => by
    have hc : c = 0 := h c (by simp)
    simp only [dotFrom, hc, Nat.cast_zero, zero_mul, zero_add]
    exact dotFrom_zero V cs (i + 1) (fun c' hc' => h c' (by simp [hc']))

/-! ### The theorem -/

/-- **Soundness of the LINP checker.**  If the checker accepts a certificate
for a formula, the formula has no satisfying assignment. -/
theorem check_sound (f : Cnf) (c : Cert) (h : check f c = true) : Unsatisfiable f := by
  intro a hs
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp, hvars⟩, heqs⟩, hall, hr⟩ := h
  have hp0 : 0 < c.p := by omega
  have hvars' : ∀ (x : Nat) (hx : x < c.vars.size), checkVar f c.p c.vars[x] = true := by
    rw [Array.all_eq_true] at hvars
    exact hvars
  let V : Nat → ZMod c.p := fun x => ((val a c.vars x : ℕ) : ZMod c.p)
  have hidx : ∀ e ∈ c.eqs, ∀ t ∈ e.terms, t.1 < (Array.replicate c.vars.size 0).size := by
    intro e he t ht
    have := heqs e he
    unfold checkEq at this
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    simpa using this.1 t ht
  have heq : ∀ e ∈ c.eqs, dotV V e.terms = (e.rhs : ZMod c.p) := by
    intro e he
    have h1 := eq_holds hs hvars' (heqs e he)
    rw [← dotTerms_cast (fun x => val a c.vars x) e.terms]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
  have hspec := combine_spec V c.eqs (Array.replicate c.vars.size 0) 0 hidx heq
  have hstart : total V (Array.replicate c.vars.size 0) = 0 := by
    unfold total
    exact dotFrom_zero V _ 0 (by
      intro x hx
      simp only [Array.toList_replicate, List.mem_replicate] at hx
      exact hx.2)
  have hend : total V (combine c.p (Array.replicate c.vars.size 0) 0 c.eqs).1 = 0 := by
    unfold total
    apply dotFrom_zero
    intro x hx
    rw [Array.all_eq_true] at hall
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hall i (by simpa using hi)
    simpa using this
  rw [hstart, hend] at hspec
  simp only [sub_zero, Nat.cast_zero] at hspec
  have hdvd : c.p ∣ (combine c.p (Array.replicate c.vars.size 0) 0 c.eqs).2 :=
    (ZMod.natCast_eq_zero_iff _ _).mp hspec.symm
  have hlt := combine_snd_lt hp0 c.eqs (Array.replicate c.vars.size 0) 0 hp0
  have hzero := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  simp [hzero] at hr

end Linp
