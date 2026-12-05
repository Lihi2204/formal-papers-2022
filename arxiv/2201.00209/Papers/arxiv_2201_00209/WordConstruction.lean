module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "Cobordism
   invariants for knots with two indices", arXiv:2201.00209, https://arxiv.org/abs/2201.00209.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00209.GroupD
public import Papers.arxiv_2201_00209.IndexedGauss
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Construction of the Group-Valued Words `w(D)` and `w_after(D)`

This module formalizes the construction of the group-valued knot words `w(D)` and `w_after(D)`
in `GroupD` from Section 2 of Manturov's paper *Cobordism invariants for knots with two indices*
(`arXiv:2201.00209`), together with crossing-relabelling invariance and basic letter/generator
lemmas shared across the invariance proofs.

## Main declarations

* `Papers.arxiv_2201_00209.cCount`, `hasPrime`, `letterGenWith`, `letterWith`, `wordWith`:
  parameterized construction of the word in `GroupD` counting preceding (`before = true`) or
  succeeding (`before = false`) `c`-visits (resp. `C`-visits) relative to the opposite chord end.
* `Papers.arxiv_2201_00209.letterBefore`, `wordBefore`, `letterAfter`, `wordAfter`: the long-knot
  words `w(D)` and `w_after(D)` in `GroupD`.
* `Papers.arxiv_2201_00209.cCount_relabel`, `wordWith_relabel`, `wordBefore_relabel`,
  `wordAfter_relabel`: invariance under crossing-label permutations.
* `Papers.arxiv_2201_00209.letterGenWith_isCapital`, `letterGenWith_of_idxA_or_idxB`,
  `letterWith_flipPrime_of_ne`, `letterWith_eq_of_eq`, `letterWith_commute_of_parity_eq`: shared
  letter evaluation and commutation lemmas.

## Source correspondence

* Section 2 (Construction of `w(D)` and `w_after(D)`): `cCount`, `hasPrime`, `letterGenWith`,
  `letterWith`, `wordWith`, `letterBefore`, `wordBefore`, `letterAfter`, `wordAfter`.
-/

public section

namespace Papers.arxiv_2201_00209

open TauCeti

/-! ### Construction of `w(D)` and `w_after(D)` -/

section WordConstruction

variable {n : ℕ}

/-- Number of chord ends of crossing parity `idxC` and the same over/under status as visit `i`
that occur strictly before `D.code.partner.val i` (when `before = true`) or strictly after it
(when `before = false`). -/
@[expose] def cCount (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 * n) =>
    (if before then k < D.code.partner.val i else D.code.partner.val i < k) ∧
      D.parity (D.code.visit k) = idxC ∧ D.code.over k = D.code.over i).card

/-- Unfolding lemma for `cCount`. -/
theorem cCount_def (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    cCount before D i = (Finset.univ.filter fun k : Fin (2 * n) =>
      (if before then k < D.code.partner.val i else D.code.partner.val i < k) ∧
        D.parity (D.code.visit k) = idxC ∧ D.code.over k = D.code.over i).card := rfl

/-- Whether the letter attached to visit `i` carries a prime, namely whether `cCount before D i`
is odd. -/
@[expose] def hasPrime (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) : Bool :=
  decide (cCount before D i % 2 = 1)

/-- Unfolding lemma for `hasPrime`. -/
theorem hasPrime_def (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    hasPrime before D i = decide (cCount before D i % 2 = 1) := rfl

/-- `hasPrime before D i = true` iff `cCount before D i` is odd. -/
theorem hasPrime_eq_true_iff (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    hasPrime before D i = true ↔ Odd (cCount before D i) := by
  simp only [hasPrime_def, decide_eq_true_eq, Nat.odd_iff]

/-- `hasPrime before D i = false` iff `cCount before D i` is even. -/
theorem hasPrime_eq_false_iff (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    hasPrime before D i = false ↔ Even (cCount before D i) := by
  simp only [hasPrime_def, decide_eq_false_iff_not, Nat.even_iff]; omega

/-- Generator in `Option Gen8` assigned to visit `i` of `D`, returning `none` when the crossing
has parity `0` or `idxC`. -/
@[expose] def letterGenWith (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    Option Gen8 :=
  let p := D.parity (D.code.visit i); let o := D.code.over i; let pr := hasPrime before D i
  if p = idxA then
    some (match o, pr with
      | false, false => .a | false, true => .a' | true, false => .A | true, true => .A')
  else if p = idxB then
    some (match o, pr with
      | false, false => .b | false, true => .b' | true, false => .B | true, true => .B')
  else none

/-- Unfolding lemma for `letterGenWith`. -/
theorem letterGenWith_def (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    letterGenWith before D i =
      let p := D.parity (D.code.visit i); let o := D.code.over i; let pr := hasPrime before D i
      if p = idxA then
        some (match o, pr with
          | false, false => .a | false, true => .a' | true, false => .A | true, true => .A')
      else if p = idxB then
        some (match o, pr with
          | false, false => .b | false, true => .b' | true, false => .B | true, true => .B')
      else none := rfl

/-- Visits at trivial crossings contribute no generator. -/
@[simp] theorem letterGenWith_of_parity_zero (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = 0) : letterGenWith before D i = none := by
  simp [letterGenWith_def, hp, idxA_ne_zero.symm, idxB_ne_zero.symm]

/-- Visits at `c`-crossings contribute no generator. -/
@[simp] theorem letterGenWith_of_parity_idxC (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxC) :
    letterGenWith before D i = none := by
  simp [letterGenWith_def, hp, idxA_ne_idxC.symm, idxB_ne_idxC.symm]

/-- Generator assigned to a visit of an `a`-crossing. -/
theorem letterGenWith_of_parity_idxA (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxA) :
    letterGenWith before D i = some (match D.code.over i, hasPrime before D i with
      | false, false => .a | false, true => .a' | true, false => .A | true, true => .A') := by
  simp [letterGenWith_def, hp]

/-- Generator assigned to a visit of a `b`-crossing. -/
theorem letterGenWith_of_parity_idxB (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxB) :
    letterGenWith before D i = some (match D.code.over i, hasPrime before D i with
      | false, false => .b | false, true => .b' | true, false => .B | true, true => .B') := by
  simp [letterGenWith_def, hp, idxB_ne_idxA]

/-- Element of `GroupD` assigned to visit `i` of `D`. -/
@[expose] def letterWith (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) : GroupD :=
  (letterGenWith before D i).elim 1 gen

/-- Unfolding lemma for `letterWith`. -/
theorem letterWith_def (before : Bool) (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    letterWith before D i = (letterGenWith before D i).elim 1 gen := rfl

/-- Visits at trivial crossings evaluate to `1 : GroupD`. -/
@[simp] theorem letterWith_of_parity_zero (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = 0) : letterWith before D i = 1 := by
  simp [letterWith_def, hp]

/-- Visits at `c`-crossings evaluate to `1 : GroupD`. -/
@[simp] theorem letterWith_of_parity_idxC (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxC) : letterWith before D i = 1 := by
  simp [letterWith_def, hp]

/-- Element of `GroupD` assigned to a visit of an `a`-crossing. -/
theorem letterWith_of_parity_idxA (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxA) :
    letterWith before D i = gen (match D.code.over i, hasPrime before D i with
      | false, false => .a | false, true => .a' | true, false => .A | true, true => .A') := by
  simp [letterWith_def, letterGenWith_of_parity_idxA before D hp]

/-- Element of `GroupD` assigned to a visit of a `b`-crossing. -/
theorem letterWith_of_parity_idxB (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxB) :
    letterWith before D i = gen (match D.code.over i, hasPrime before D i with
      | false, false => .b | false, true => .b' | true, false => .B | true, true => .B') := by
  simp [letterWith_def, letterGenWith_of_parity_idxB before D hp]

/-- Ordered product in `GroupD` of the letters assigned to all visits of `D` (counting preceding
`c`/`C` ends when `before = true` or succeeding ones when `before = false`). -/
@[expose] def wordWith (before : Bool) (D : IndexedGaussCode n) : GroupD :=
  ((List.finRange (2 * n)).map (letterWith before D)).prod

/-- Unfolding lemma for `wordWith`. -/
theorem wordWith_def (before : Bool) (D : IndexedGaussCode n) :
    wordWith before D = ((List.finRange (2 * n)).map (letterWith before D)).prod := rfl

/-- The empty diagram evaluates to `1 : GroupD`. -/
@[simp] theorem wordWith_empty (before : Bool) : wordWith before IndexedGaussCode.empty = 1 := by
  simp [wordWith_def]

/-- Letter in `GroupD` assigned to visit `i` in `w(D)`. -/
@[expose] def letterBefore (D : IndexedGaussCode n) (i : Fin (2 * n)) : GroupD :=
  letterWith true D i

/-- Letter in `GroupD` assigned to visit `i` in `w_after(D)`. -/
@[expose] def letterAfter (D : IndexedGaussCode n) (i : Fin (2 * n)) : GroupD :=
  letterWith false D i

/-- Unfolding lemma for `letterBefore`. -/
theorem letterBefore_def (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    letterBefore D i = letterWith true D i := rfl

/-- Unfolding lemma for `letterAfter`. -/
theorem letterAfter_def (D : IndexedGaussCode n) (i : Fin (2 * n)) :
    letterAfter D i = letterWith false D i := rfl

/-- The group-valued invariant `w(D)` in `GroupD`. -/
@[expose] def wordBefore (D : IndexedGaussCode n) : GroupD := wordWith true D

/-- The twin group-valued invariant `w_after(D)` in `GroupD`. -/
@[expose] def wordAfter (D : IndexedGaussCode n) : GroupD := wordWith false D

/-- Unfolding lemma for `wordBefore`. -/
theorem wordBefore_def (D : IndexedGaussCode n) :
    wordBefore D = ((List.finRange (2 * n)).map (letterBefore D)).prod := rfl

/-- Unfolding lemma for `wordAfter`. -/
theorem wordAfter_def (D : IndexedGaussCode n) :
    wordAfter D = ((List.finRange (2 * n)).map (letterAfter D)).prod := rfl

/-- `wordBefore` is `wordWith true`. -/
theorem wordBefore_eq_wordWith (D : IndexedGaussCode n) : wordBefore D = wordWith true D := rfl

/-- `wordAfter` is `wordWith false`. -/
theorem wordAfter_eq_wordWith (D : IndexedGaussCode n) : wordAfter D = wordWith false D := rfl

/-- The empty diagram has `w = 1`. -/
@[simp] theorem wordBefore_empty : wordBefore IndexedGaussCode.empty = 1 := wordWith_empty true

/-- The empty diagram has `w_after = 1`. -/
@[simp] theorem wordAfter_empty : wordAfter IndexedGaussCode.empty = 1 := wordWith_empty false

/-- `cCount` is invariant under crossing relabelling. -/
@[simp] theorem cCount_relabel (before : Bool) (D : IndexedGaussCode n) (e : Fin n ≃ Fin n)
    (i : Fin (2 * n)) : cCount before (D.relabel e) i = cCount before D i := by
  simp only [cCount_def, IndexedGaussCode.code_relabel, IndexedGaussCode.parity_relabel,
    BasedOrientedGaussCode.visit_relabel, BasedOrientedGaussCode.over_relabel,
    BasedOrientedGaussCode.partner_relabel, Equiv.symm_apply_apply]

/-- `hasPrime` is invariant under crossing relabelling. -/
@[simp] theorem hasPrime_relabel (before : Bool) (D : IndexedGaussCode n) (e : Fin n ≃ Fin n)
    (i : Fin (2 * n)) : hasPrime before (D.relabel e) i = hasPrime before D i := by
  simp only [hasPrime_def, cCount_relabel]

/-- `letterGenWith` is invariant under crossing relabelling. -/
@[simp] theorem letterGenWith_relabel (before : Bool) (D : IndexedGaussCode n) (e : Fin n ≃ Fin n)
    (i : Fin (2 * n)) : letterGenWith before (D.relabel e) i = letterGenWith before D i := by
  simp only [letterGenWith_def, IndexedGaussCode.code_relabel, IndexedGaussCode.parity_relabel,
    BasedOrientedGaussCode.visit_relabel, BasedOrientedGaussCode.over_relabel,
    Equiv.symm_apply_apply, hasPrime_relabel]

/-- `letterWith` is invariant under crossing relabelling. -/
@[simp] theorem letterWith_relabel (before : Bool) (D : IndexedGaussCode n) (e : Fin n ≃ Fin n)
    (i : Fin (2 * n)) : letterWith before (D.relabel e) i = letterWith before D i := by
  simp [letterWith_def]

/-- `wordWith` is invariant under crossing relabelling. -/
@[simp] theorem wordWith_relabel (before : Bool) (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    wordWith before (D.relabel e) = wordWith before D := by
  rw [wordWith_def, wordWith_def, List.map_congr_left fun i _ => letterWith_relabel before D e i]

/-- `w(D)` is invariant under crossing relabelling. -/
@[simp] theorem wordBefore_relabel (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    wordBefore (D.relabel e) = wordBefore D := wordWith_relabel true D e

/-- `w_after(D)` is invariant under crossing relabelling. -/
@[simp] theorem wordAfter_relabel (D : IndexedGaussCode n) (e : Fin n ≃ Fin n) :
    wordAfter (D.relabel e) = wordAfter D := wordWith_relabel false D e

end WordConstruction

/-! ### Shared letter and generator lemmas -/

/-- A generator returned by `letterGenWith` is capital iff the visit is an over-crossing. -/
theorem letterGenWith_isCapital {n : ℕ} {before : Bool} {D : IndexedGaussCode n}
    {i : Fin (2 * n)} {x : Gen8} (hx : letterGenWith before D i = some x) :
    x.isCapital = D.code.over i := by
  rw [letterGenWith_def] at hx; dsimp only at hx; split_ifs at hx
  all_goals cases ho : D.code.over i <;> cases hp : hasPrime before D i <;>
    simp only [ho, hp, Option.some.injEq] at hx <;> subst hx <;> rfl

/-- Characterization of `letterGenWith` and `letterWith` at an `a`- or `b`-crossing visit. -/
theorem letterGenWith_of_idxA_or_idxB {n : ℕ} (before : Bool) (D : IndexedGaussCode n)
    {i : Fin (2 * n)} (hp : D.parity (D.code.visit i) = idxA ∨ D.parity (D.code.visit i) = idxB) :
    ∃ x : Gen8, letterGenWith before D i = some x ∧ letterWith before D i = gen x ∧
      (D.parity (D.code.visit i) = idxA → x ∈ ([.a, .a', .A, .A'] : List Gen8)) ∧
      (D.parity (D.code.visit i) = idxB → x ∈ ([.b, .b', .B, .B'] : List Gen8)) := by
  rcases hp with h | h
  · rw [letterGenWith_of_parity_idxA before D h]
    refine ⟨_, rfl, by simp [letterWith_def, letterGenWith_of_parity_idxA before D h],
      fun _ => by cases D.code.over i <;> cases hasPrime before D i <;> simp,
      fun hb => absurd (h.symm.trans hb) idxA_ne_idxB⟩
  · rw [letterGenWith_of_parity_idxB before D h]
    refine ⟨_, rfl, by simp [letterWith_def, letterGenWith_of_parity_idxB before D h],
      fun ha => absurd (h.symm.trans ha) idxB_ne_idxA,
      fun _ => by cases D.code.over i <;> cases hasPrime before D i <;> simp⟩

/-- When two visits share parity and over/under status but have opposite `cCount` parities, their
letters differ by `Gen8.flipPrime`. -/
theorem letterWith_flipPrime_of_ne {n : ℕ} {b₁ b₂ : Bool} {D₁ D₂ : IndexedGaussCode n}
    {i₁ i₂ : Fin (2 * n)} {x : Gen8}
    (hp : D₁.parity (D₁.code.visit i₁) = D₂.parity (D₂.code.visit i₂))
    (ho : D₁.code.over i₁ = D₂.code.over i₂) (hpr : cCount b₁ D₁ i₁ % 2 ≠ cCount b₂ D₂ i₂ % 2)
    (hx : letterGenWith b₂ D₂ i₂ = some x) : letterWith b₁ D₁ i₁ = gen x.flipPrime := by
  have hpr' : hasPrime b₁ D₁ i₁ ≠ hasPrime b₂ D₂ i₂ := fun heq => by
    simp only [hasPrime_def, decide_eq_decide] at heq
    have h1 := Nat.mod_two_eq_zero_or_one (cCount b₁ D₁ i₁)
    have h2 := Nat.mod_two_eq_zero_or_one (cCount b₂ D₂ i₂)
    omega
  have hx' : letterGenWith b₁ D₁ i₁ = some x.flipPrime := by
    rw [letterGenWith_def] at hx ⊢; dsimp only at hx ⊢; rw [hp, ho]; split_ifs at hx ⊢
    all_goals
      cases h2 : D₂.code.over i₂ <;> cases hp2 : hasPrime b₂ D₂ i₂ <;>
        cases hp1 : hasPrime b₁ D₁ i₁ <;>
        simp only [h2, hp2, hp1, ne_eq, Bool.not_eq_true, Bool.not_eq_false,
          Option.some.injEq] at hx hpr' ⊢
      all_goals first | (simp at hpr') | (subst hx; rfl)
  simp [letterWith_def, hx']

/-- Two visits with matching crossing parity, over/under status, and `cCount` parity produce
equal letters in `GroupD`. -/
theorem letterWith_eq_of_eq {n₁ n₂ : ℕ} {b₁ b₂ : Bool}
    {D₁ : IndexedGaussCode n₁} {D₂ : IndexedGaussCode n₂} {i₁ : Fin (2 * n₁)} {i₂ : Fin (2 * n₂)}
    (hp : D₁.parity (D₁.code.visit i₁) = D₂.parity (D₂.code.visit i₂))
    (ho : D₁.code.over i₁ = D₂.code.over i₂) (hpr : cCount b₁ D₁ i₁ % 2 = cCount b₂ D₂ i₂ % 2) :
    letterWith b₁ D₁ i₁ = letterWith b₂ D₂ i₂ := by
  simp only [letterWith_def, letterGenWith_def, hp, ho, hasPrime_def, hpr]

/-- Letters attached to visits of the same crossing parity commute in `GroupD`. -/
theorem letterWith_commute_of_parity_eq {n : ℕ} (before : Bool) (D : IndexedGaussCode n)
    {i j : Fin (2 * n)} (hp : D.parity (D.code.visit i) = D.parity (D.code.visit j)) :
    Commute (letterWith before D i) (letterWith before D j) := by
  rcases eq_zero_or_a_or_b_or_c (D.parity (D.code.visit i)) with h0 | ha | hb | hc
  · rw [letterWith_of_parity_zero before D h0]; exact Commute.one_left _
  · rw [letterWith_of_parity_idxA before D ha,
      letterWith_of_parity_idxA before D (hp.symm.trans ha)]
    cases D.code.over i <;> cases hasPrime before D i <;>
      cases D.code.over j <;> cases hasPrime before D j <;>
      simp only [Commute, SemiconjBy, ← mulEquivDihedralProd.injective.eq_iff, map_mul,
        mulEquivDihedralProd_gen_a, mulEquivDihedralProd_gen_a',
        mulEquivDihedralProd_gen_A, mulEquivDihedralProd_gen_A'] <;> decide
  · rw [letterWith_of_parity_idxB before D hb,
      letterWith_of_parity_idxB before D (hp.symm.trans hb)]
    cases D.code.over i <;> cases hasPrime before D i <;>
      cases D.code.over j <;> cases hasPrime before D j <;>
      simp only [Commute, SemiconjBy, ← mulEquivDihedralProd.injective.eq_iff, map_mul,
        mulEquivDihedralProd_gen_b, mulEquivDihedralProd_gen_b',
        mulEquivDihedralProd_gen_B, mulEquivDihedralProd_gen_B'] <;> decide
  · rw [letterWith_of_parity_idxC before D hc]; exact Commute.one_left _

end Papers.arxiv_2201_00209
