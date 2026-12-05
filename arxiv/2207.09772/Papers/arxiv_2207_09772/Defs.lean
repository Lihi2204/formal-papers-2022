module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Taherpour, Shaban Ghalandarzadeh,
   Parastoo Malakooti Rad, Parvin Safari, "On Radical of Intuitionistic Fuzzy Primary
   Submodule", arXiv:2207.09772 (v1), https://arxiv.org/abs/2207.09772, DOI:
   https://doi.org/10.1155/2022/1332239. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic
public import Mathlib.RingTheory.IsPrimary

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Intuitionistic Fuzzy Radicals and Primary Submodules

This module defines intuitionistic fuzzy ideals, intuitionistic fuzzy submodules, intuitionistic
fuzzy sums, intuitionistic fuzzy radicals `√A`, residual colon ideals `Ā = (A : M)`,
characteristic intuitionistic fuzzy submodules `χ_N`, intuitionistic fuzzy primary submodules,
intuitionistic fuzzy weakly primary ideals, and intuitionistic fuzzy prime ideals on the canonical
`IntuitionisticFuzzy.AIFS` carrier and Mathlib's `Submodule` / `Ideal` API.

## Main declarations

- `Papers.arxiv_2207_09772.IsIFIdeal`, `Papers.arxiv_2207_09772.IsIFSubmodule`,
  `Papers.arxiv_2207_09772.isIFSubmodule_self_iff`, `Papers.arxiv_2207_09772.isIFSubmodule_inf`.
- `Papers.arxiv_2207_09772.ifAdd`, `Papers.arxiv_2207_09772.isIFSubmodule_ifAdd`,
  `Papers.arxiv_2207_09772.le_ifAdd_left`, `Papers.arxiv_2207_09772.le_ifAdd_right`,
  `Papers.arxiv_2207_09772.ifAdd_le_of_isIFIdeal`.
- `Papers.arxiv_2207_09772.ifRadical`, `Papers.arxiv_2207_09772.ifColon`,
  `Papers.arxiv_2207_09772.charAIFS`, `Papers.arxiv_2207_09772.isIFSubmodule_charAIFS`.
- `Papers.arxiv_2207_09772.IsIFPrimarySubmodule`,
  `Papers.arxiv_2207_09772.IsIFWeaklyPrimaryIdeal`,
  `Papers.arxiv_2207_09772.IsIFPrimeIdeal`.

## Source correspondence

All anchors refer to `arXiv:2207.09772v1`
(`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

-  (, , , L120-134): reused directly from
  `IntuitionisticFuzzy.AIFS.instCompleteLattice` (`≤`, `⊔`, `⊓`).
- Definition (L136-145): `IsIFIdeal`.
- Definition (L146-158): `IsIFSubmodule`, `isIFSubmodule_self_iff`.
- Definition (, L160-170): `ifRadical`, `ifRadical_self_mem_of_isIFIdeal`,
  `ifRadical_self_nonMem_of_isIFIdeal`.
- Sum of intuitionistic fuzzy sets (L282-287): `ifAdd`, `isIFSubmodule_ifAdd`.
- Definition (, L293-306): `charAIFS`, `isIFSubmodule_charAIFS`.
- Definition (L346-352): `ifColon`, `ifColon_self_eq_of_isIFIdeal`.
- Definition (L509-514): `IsIFPrimarySubmodule`.
- Definition (, L659-665): `IsIFWeaklyPrimaryIdeal`, `IsIFPrimeIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09772

open IntuitionisticFuzzy

/-! ### Auxiliary order lemmas on `[0, 1]` -/

private lemma bddAbove_of_le_one {S : Set ℝ} (h : ∀ t ∈ S, t ≤ 1) : BddAbove S :=
  ⟨1, h⟩

private lemma bddBelow_of_nonneg {S : Set ℝ} (h : ∀ t ∈ S, 0 ≤ t) : BddBelow S :=
  ⟨0, h⟩

private lemma iSup_add_iInf_le_one {ι : Type*} [Nonempty ι] {f g : ι → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hfg : ∀ i, f i + g i ≤ 1) :
    (⨆ i, f i) + (⨅ i, g i) ≤ 1 := by
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hg0 i⟩
  have hle : ⨆ i, f i ≤ 1 - ⨅ i, g i := by
    refine ciSup_le fun i ↦ ?_
    have hi : ⨅ j, g j ≤ g i := ciInf_le hbdd i
    linarith [hfg i]
  linarith

private lemma iInf_add_iSup_le_one {ι : Type*} [Nonempty ι] {f g : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i + g i ≤ 1) :
    (⨅ i, f i) + (⨆ i, g i) ≤ 1 := by
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hf0 i⟩
  have hle : ⨆ i, g i ≤ 1 - ⨅ i, f i := by
    refine ciSup_le fun i ↦ ?_
    have hi : ⨅ j, f j ≤ f i := ciInf_le hbdd i
    linarith [hfg i]
  linarith

/-- If every pair `(a, b) ∈ S ⊆ ℝ × ℝ` has `0 ≤ b` and `a + b ≤ 1`, then
`sSup (Prod.fst '' S) + sInf (Prod.snd '' S) ≤ 1`. -/
lemma sSup_add_sInf_le_one_of_set {S : Set (ℝ × ℝ)} (hS : S.Nonempty)
    (hg0 : ∀ p ∈ S, 0 ≤ p.2) (hfg : ∀ p ∈ S, p.1 + p.2 ≤ 1) :
    sSup (Prod.fst '' S) + sInf (Prod.snd '' S) ≤ 1 := by
  have hbdd : BddBelow (Prod.snd '' S) := ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact hg0 p hp⟩
  have hle : sSup (Prod.fst '' S) ≤ 1 - sInf (Prod.snd '' S) := by
    refine csSup_le (hS.image Prod.fst) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp2 : sInf (Prod.snd '' S) ≤ p.2 := csInf_le hbdd ⟨p, hp, rfl⟩
    linarith [hfg p hp]
  linarith

/-! ### Intuitionistic fuzzy ideals and submodules -/

section IdealAndSubmodule

variable {R M : Type*}

/-- An intuitionistic fuzzy ideal of a ring `R`: `μ_A(x - y) ≥ μ_A(x) ⊓ μ_A(y)`,
`ν_A(x - y) ≤ ν_A(x) ⊔ ν_A(y)`, `μ_A(x * y) ≥ μ_A(x) ⊔ μ_A(y)`, and
`ν_A(x * y) ≤ ν_A(x) ⊓ ν_A(y)` for all `x, y : R`. -/
def IsIFIdeal [Ring R] (A : AIFS R) : Prop :=
  (∀ x y : R, A.mem x ⊓ A.mem y ≤ A.mem (x - y)) ∧
  (∀ x y : R, A.nonMem (x - y) ≤ A.nonMem x ⊔ A.nonMem y) ∧
  (∀ x y : R, A.mem x ⊔ A.mem y ≤ A.mem (x * y)) ∧
  (∀ x y : R, A.nonMem (x * y) ≤ A.nonMem x ⊓ A.nonMem y)

@[simp]
lemma isIFIdeal_iff [Ring R] {A : AIFS R} :
    IsIFIdeal A ↔
      (∀ x y : R, A.mem x ⊓ A.mem y ≤ A.mem (x - y)) ∧
      (∀ x y : R, A.nonMem (x - y) ≤ A.nonMem x ⊔ A.nonMem y) ∧
      (∀ x y : R, A.mem x ⊔ A.mem y ≤ A.mem (x * y)) ∧
      (∀ x y : R, A.nonMem (x * y) ≤ A.nonMem x ⊓ A.nonMem y) :=
  Iff.rfl

/-- Subtraction lower bound for membership grades of an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_sub [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.mem x ⊓ A.mem y ≤ A.mem (x - y) := hA.1 x y

/-- Subtraction upper bound for non-membership grades of an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.nonMem_sub [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.nonMem (x - y) ≤ A.nonMem x ⊔ A.nonMem y := hA.2.1 x y

/-- Multiplication lower bound for membership grades of an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_mul [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.mem x ⊔ A.mem y ≤ A.mem (x * y) := hA.2.2.1 x y

/-- Multiplication upper bound for non-membership grades of an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.nonMem_mul [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.nonMem (x * y) ≤ A.nonMem x ⊓ A.nonMem y := hA.2.2.2 x y

/-- Membership grade of `0` bounds every membership grade of an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_le_mem_zero [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x : R) :
    A.mem x ≤ A.mem 0 := by
  simpa [sub_self] using hA.1 x x

/-- Non-membership grade of `0` is at most every non-membership grade of an intuitionistic fuzzy
ideal. -/
lemma IsIFIdeal.nonMem_zero_le [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x : R) :
    A.nonMem 0 ≤ A.nonMem x := by
  simpa [sub_self] using hA.2.1 x x

/-- Membership grade of `-x` equals that of `x` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_neg [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x : R) :
    A.mem (-x) = A.mem x := by
  apply le_antisymm
  · have h := hA.1 0 (-x)
    rw [zero_sub, neg_neg, inf_eq_right.mpr (hA.mem_le_mem_zero (-x))] at h
    exact h
  · have h := hA.1 0 x
    rw [zero_sub, inf_eq_right.mpr (hA.mem_le_mem_zero x)] at h
    exact h

/-- Non-membership grade of `-x` equals that of `x` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.nonMem_neg [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x : R) :
    A.nonMem (-x) = A.nonMem x := by
  apply le_antisymm
  · have h := hA.2.1 0 x
    rw [zero_sub, sup_eq_right.mpr (hA.nonMem_zero_le x)] at h
    exact h
  · have h := hA.2.1 0 (-x)
    rw [zero_sub, neg_neg, sup_eq_right.mpr (hA.nonMem_zero_le (-x))] at h
    exact h

/-- Membership grade of `x + y` is at least `μ_A(x) ⊓ μ_A(y)` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_add [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.mem x ⊓ A.mem y ≤ A.mem (x + y) := by
  simpa [sub_neg_eq_add, hA.mem_neg y] using hA.1 x (-y)

/-- Non-membership grade of `x + y` is at most `ν_A(x) ⊔ ν_A(y)` in an intuitionistic fuzzy
ideal. -/
lemma IsIFIdeal.nonMem_add [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.nonMem (x + y) ≤ A.nonMem x ⊔ A.nonMem y := by
  simpa [sub_neg_eq_add, hA.nonMem_neg y] using hA.2.1 x (-y)

/-- Membership grade of `x * y` is at least `μ_A(x)` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_le_mul_right [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.mem x ≤ A.mem (x * y) :=
  le_sup_left.trans (hA.2.2.1 x y)

/-- Membership grade of `x * y` is at least `μ_A(y)` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_le_mul_left [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.mem y ≤ A.mem (x * y) :=
  le_sup_right.trans (hA.2.2.1 x y)

/-- Non-membership grade of `x * y` is at most `ν_A(x)` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.nonMem_mul_le_left [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.nonMem (x * y) ≤ A.nonMem x :=
  (hA.2.2.2 x y).trans inf_le_left

/-- Non-membership grade of `x * y` is at most `ν_A(y)` in an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.nonMem_mul_le_right [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (x y : R) :
    A.nonMem (x * y) ≤ A.nonMem y :=
  (hA.2.2.2 x y).trans inf_le_right

/-- Membership grades of powers `r ^ n` are monotone in `n` for an intuitionistic fuzzy ideal. -/
lemma IsIFIdeal.mem_pow_mono [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (r : R)
    {m n : ℕ} (hmn : m ≤ n) : A.mem (r ^ m) ≤ A.mem (r ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact hA.mem_le_mul_right (r ^ m) (r ^ k)

/-- Non-membership grades of powers `r ^ n` are antitone in `n` for an intuitionistic fuzzy
ideal. -/
lemma IsIFIdeal.nonMem_pow_anti [Ring R] {A : AIFS R} (hA : IsIFIdeal A) (r : R)
    {m n : ℕ} (hmn : m ≤ n) : A.nonMem (r ^ n) ≤ A.nonMem (r ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact hA.nonMem_mul_le_left (r ^ m) (r ^ k)

/-- An intuitionistic fuzzy submodule of an `R`-module `M`: `μ_A(0) = 1`, `ν_A(0) = 0`,
`μ_A(x + y) ≥ μ_A(x) ⊓ μ_A(y)`, `ν_A(x + y) ≤ ν_A(x) ⊔ ν_A(y)`, `μ_A(r • x) ≥ μ_A(x)`, and
`ν_A(r • x) ≤ ν_A(x)` for all `r : R` and `x, y : M`. -/
def IsIFSubmodule (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) : Prop :=
  A.mem 0 = 1 ∧
  A.nonMem 0 = 0 ∧
  (∀ x y : M, A.mem x ⊓ A.mem y ≤ A.mem (x + y)) ∧
  (∀ x y : M, A.nonMem (x + y) ≤ A.nonMem x ⊔ A.nonMem y) ∧
  (∀ (r : R) (x : M), A.mem x ≤ A.mem (r • x)) ∧
  (∀ (r : R) (x : M), A.nonMem (r • x) ≤ A.nonMem x)

@[simp]
lemma isIFSubmodule_iff (R : Type*) [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M} :
    IsIFSubmodule R A ↔
      A.mem 0 = 1 ∧
      A.nonMem 0 = 0 ∧
      (∀ x y : M, A.mem x ⊓ A.mem y ≤ A.mem (x + y)) ∧
      (∀ x y : M, A.nonMem (x + y) ≤ A.nonMem x ⊔ A.nonMem y) ∧
      (∀ (r : R) (x : M), A.mem x ≤ A.mem (r • x)) ∧
      (∀ (r : R) (x : M), A.nonMem (r • x) ≤ A.nonMem x) :=
  Iff.rfl

/-- Membership grade at `0` equals `1` for an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.mem_zero [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) : A.mem 0 = 1 := hA.1

/-- Non-membership grade at `0` equals `0` for an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.nonMem_zero [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) : A.nonMem 0 = 0 := hA.2.1

/-- Addition lower bound for membership grades of an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.mem_add [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (x y : M) : A.mem x ⊓ A.mem y ≤ A.mem (x + y) := hA.2.2.1 x y

/-- Addition upper bound for non-membership grades of an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.nonMem_add [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (x y : M) : A.nonMem (x + y) ≤ A.nonMem x ⊔ A.nonMem y :=
  hA.2.2.2.1 x y

/-- Scalar multiplication lower bound for membership grades of an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.mem_smul [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (r : R) (x : M) : A.mem x ≤ A.mem (r • x) := hA.2.2.2.2.1 r x

/-- Scalar multiplication upper bound for non-membership grades of an intuitionistic fuzzy
submodule. -/
lemma IsIFSubmodule.nonMem_smul [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (r : R) (x : M) : A.nonMem (r • x) ≤ A.nonMem x :=
  hA.2.2.2.2.2 r x

/-- Membership grade of `-x` equals that of `x` in an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.mem_neg [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (x : M) : A.mem (-x) = A.mem x := by
  apply le_antisymm
  · simpa using hA.2.2.2.2.1 (-1 : R) (-x)
  · simpa using hA.2.2.2.2.1 (-1 : R) x

/-- Non-membership grade of `-x` equals that of `x` in an intuitionistic fuzzy submodule. -/
lemma IsIFSubmodule.nonMem_neg [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (x : M) : A.nonMem (-x) = A.nonMem x := by
  apply le_antisymm
  · simpa using hA.2.2.2.2.2 (-1 : R) x
  · simpa using hA.2.2.2.2.2 (-1 : R) (-x)

/-- Membership grade of `x - y` is at least `μ_A(x) ⊓ μ_A(y)` in an intuitionistic fuzzy
submodule. -/
lemma IsIFSubmodule.mem_sub [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (x y : M) : A.mem x ⊓ A.mem y ≤ A.mem (x - y) := by
  simpa [sub_eq_add_neg, hA.mem_neg y] using hA.2.2.1 x (-y)

/-- Non-membership grade of `x - y` is at most `ν_A(x) ⊔ ν_A(y)` in an intuitionistic fuzzy
submodule. -/
lemma IsIFSubmodule.nonMem_sub [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (x y : M) : A.nonMem (x - y) ≤ A.nonMem x ⊔ A.nonMem y := by
  simpa [sub_eq_add_neg, hA.nonMem_neg y] using hA.2.2.2.1 x (-y)

/-- Membership grade of a finite sum is at least any lower bound on its summands. -/
lemma IsIFSubmodule.le_mem_sum [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) {ι : Type*} (s : Finset ι) (f : ι → M) {c : ℝ}
    (hc1 : c ≤ 1) (hf : ∀ i ∈ s, c ≤ A.mem (f i)) :
    c ≤ A.mem (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hA.1] using hc1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_inf (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))).trans (hA.2.2.1 _ _)

/-- Non-membership grade of a finite sum is at most any nonnegative upper bound on its summands. -/
lemma IsIFSubmodule.nonMem_sum_le [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) {ι : Type*} (s : Finset ι) (f : ι → M) {c : ℝ}
    (hc0 : 0 ≤ c) (hf : ∀ i ∈ s, A.nonMem (f i) ≤ c) :
    A.nonMem (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hA.2.1] using hc0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA.2.2.2.1 _ _).trans
      (sup_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))))

/-- Membership grades along `n ↦ r ^ n • m` are monotone in `n` for an intuitionistic fuzzy
submodule. -/
lemma IsIFSubmodule.mem_pow_smul_mono [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (r : R) (m : M) {k n : ℕ} (hkn : k ≤ n) :
    A.mem (r ^ k • m) ≤ A.mem (r ^ n • m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [add_comm, pow_add, mul_smul]
  exact hA.2.2.2.2.1 (r ^ d) (r ^ k • m)

/-- Non-membership grades along `n ↦ r ^ n • m` are antitone in `n` for an intuitionistic fuzzy
submodule. -/
lemma IsIFSubmodule.nonMem_pow_smul_anti [Ring R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFSubmodule R A) (r : R) (m : M) {k n : ℕ} (hkn : k ≤ n) :
    A.nonMem (r ^ n • m) ≤ A.nonMem (r ^ k • m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [add_comm, pow_add, mul_smul]
  exact hA.2.2.2.2.2 (r ^ d) (r ^ k • m)

/-- For `M = R` over a commutative ring `R`, an intuitionistic fuzzy subset `A` of `R` is an
intuitionistic fuzzy submodule of `R` if and only if `A.mem 0 = 1`, `A.nonMem 0 = 0`, and `A` is an
intuitionistic fuzzy ideal of `R`. -/
theorem isIFSubmodule_self_iff [CommRing R] {A : AIFS R} :
    IsIFSubmodule R A ↔ A.mem 0 = 1 ∧ A.nonMem 0 = 0 ∧ IsIFIdeal A := by
  constructor
  · intro hA
    refine ⟨hA.1, hA.2.1, fun x y ↦ hA.mem_sub x y, fun x y ↦ hA.nonMem_sub x y,
      fun x y ↦ ?_, fun x y ↦ ?_⟩
    · refine sup_le ?_ ?_
      · rw [mul_comm]
        simpa [smul_eq_mul] using hA.2.2.2.2.1 y x
      · simpa [smul_eq_mul] using hA.2.2.2.2.1 x y
    · refine le_inf ?_ ?_
      · rw [mul_comm]
        simpa [smul_eq_mul] using hA.2.2.2.2.2 y x
      · simpa [smul_eq_mul] using hA.2.2.2.2.2 x y
  · rintro ⟨h0m, h0n, hI⟩
    exact ⟨h0m, h0n, hI.mem_add, hI.nonMem_add,
      fun r x ↦ hI.mem_le_mul_left r x, fun r x ↦ hI.nonMem_mul_le_right r x⟩

/-- The intersection `A ⊓ B` of two intuitionistic fuzzy submodules is an intuitionistic fuzzy
submodule. -/
theorem isIFSubmodule_inf [Ring R] [AddCommGroup M] [Module R M] {A B : AIFS M}
    (hA : IsIFSubmodule R A) (hB : IsIFSubmodule R B) :
    IsIFSubmodule R (A ⊓ B) := by
  refine ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [AIFS.inf_mem]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans (hA.2.2.1 x y))
      ((inf_le_inf inf_le_right inf_le_right).trans (hB.2.2.1 x y))
  · intro x y
    simp only [AIFS.inf_nonMem]
    exact sup_le ((hA.2.2.2.1 x y).trans (sup_le_sup le_sup_left le_sup_left))
      ((hB.2.2.2.1 x y).trans (sup_le_sup le_sup_right le_sup_right))
  · intro r x
    simp only [AIFS.inf_mem]
    exact inf_le_inf (hA.2.2.2.2.1 r x) (hB.2.2.2.2.1 r x)
  · intro r x
    simp only [AIFS.inf_nonMem]
    exact sup_le_sup (hA.2.2.2.2.2 r x) (hB.2.2.2.2.2 r x)

end IdealAndSubmodule

/-! ### Sum of intuitionistic fuzzy sets -/

section Add

variable {R M : Type*}

/-- The sum `A + B` of two intuitionistic fuzzy subsets of an additive commutative monoid `M`,
defined by `(μ_A + μ_B)(x) = ⨆ { μ_A(y) ⊓ μ_B(z) | y + z = x }` and
`(ν_A + ν_B)(x) = ⨅ { ν_A(y) ⊔ ν_B(z) | y + z = x }`. -/
noncomputable def ifAdd [AddCommMonoid M] (A B : AIFS M) : AIFS M where
  mem x := sSup { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.mem y ⊓ B.mem z }
  nonMem x := sInf { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.nonMem y ⊔ B.nonMem z }
  mem_nonneg x := by
    have hbdd : BddAbove { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.mem y ⊓ B.mem z } :=
      bddAbove_of_le_one (by rintro _ ⟨y, z, -, rfl⟩; exact inf_le_left.trans (A.mem_le_one y))
    exact (le_inf (A.mem_nonneg x) (B.mem_nonneg 0)).trans
      (le_csSup hbdd ⟨x, 0, add_zero x, rfl⟩)
  nonMem_nonneg x := by
    refine le_csInf ⟨A.nonMem x ⊔ B.nonMem 0, x, 0, add_zero x, rfl⟩ ?_
    rintro _ ⟨y, z, -, rfl⟩
    exact (A.nonMem_nonneg y).trans le_sup_left
  mem_add_nonMem_le_one x := by
    let S : Set (ℝ × ℝ) :=
      { p | ∃ y z : M, y + z = x ∧ p = (A.mem y ⊓ B.mem z, A.nonMem y ⊔ B.nonMem z) }
    have hS : S.Nonempty := ⟨(A.mem x ⊓ B.mem 0, A.nonMem x ⊔ B.nonMem 0), x, 0, add_zero x, rfl⟩
    have hfst : Prod.fst '' S = { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.mem y ⊓ B.mem z } := by
      ext t
      exact ⟨by rintro ⟨_, ⟨y, z, h, rfl⟩, rfl⟩; exact ⟨y, z, h, rfl⟩,
        by rintro ⟨y, z, h, rfl⟩; exact ⟨(_, _), ⟨y, z, h, rfl⟩, rfl⟩⟩
    have hsnd : Prod.snd '' S = { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.nonMem y ⊔ B.nonMem z } := by
      ext t
      exact ⟨by rintro ⟨_, ⟨y, z, h, rfl⟩, rfl⟩; exact ⟨y, z, h, rfl⟩,
        by rintro ⟨y, z, h, rfl⟩; exact ⟨(_, _), ⟨y, z, h, rfl⟩, rfl⟩⟩
    rw [← hfst, ← hsnd]
    refine sSup_add_sInf_le_one_of_set hS ?_ ?_
    · rintro _ ⟨y, z, -, rfl⟩
      exact (A.nonMem_nonneg y).trans le_sup_left
    · rintro _ ⟨y, z, -, rfl⟩
      rcases le_total (A.nonMem y) (B.nonMem z) with h | h
      · rw [sup_eq_right.mpr h]
        linarith [inf_le_right (a := A.mem y) (b := B.mem z), B.mem_add_nonMem_le_one z]
      · rw [sup_eq_left.mpr h]
        linarith [inf_le_left (a := A.mem y) (b := B.mem z), A.mem_add_nonMem_le_one y]

@[simp]
lemma ifAdd_mem [AddCommMonoid M] (A B : AIFS M) (x : M) :
    (ifAdd A B).mem x = sSup { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.mem y ⊓ B.mem z } := by
  rfl

@[simp]
lemma ifAdd_nonMem [AddCommMonoid M] (A B : AIFS M) (x : M) :
    (ifAdd A B).nonMem x = sInf { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.nonMem y ⊔ B.nonMem z } := by
  rfl

/-- If `B` has grade `(1, 0)` at `0`, then `A ≤ ifAdd A B`. -/
theorem le_ifAdd_left [AddCommMonoid M] {A B : AIFS M}
    (hB0 : B.mem 0 = 1) (hB1 : B.nonMem 0 = 0) : A ≤ ifAdd A B := by
  intro x
  have hbddM : BddAbove { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.mem y ⊓ B.mem z } :=
    bddAbove_of_le_one (by rintro _ ⟨y, z, -, rfl⟩; exact inf_le_left.trans (A.mem_le_one y))
  have hbddN : BddBelow { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.nonMem y ⊔ B.nonMem z } :=
    bddBelow_of_nonneg (by rintro _ ⟨y, z, -, rfl⟩; exact (A.nonMem_nonneg y).trans le_sup_left)
  constructor
  · exact le_csSup hbddM ⟨x, 0, add_zero x, by rw [hB0, inf_eq_left.mpr (A.mem_le_one x)]⟩
  · exact csInf_le hbddN ⟨x, 0, add_zero x, by rw [hB1, sup_eq_left.mpr (A.nonMem_nonneg x)]⟩

/-- If `A` has grade `(1, 0)` at `0`, then `B ≤ ifAdd A B`. -/
theorem le_ifAdd_right [AddCommMonoid M] {A B : AIFS M}
    (hA0 : A.mem 0 = 1) (hA1 : A.nonMem 0 = 0) : B ≤ ifAdd A B := by
  intro x
  have hbddM : BddAbove { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.mem y ⊓ B.mem z } :=
    bddAbove_of_le_one (by rintro _ ⟨y, z, -, rfl⟩; exact inf_le_left.trans (A.mem_le_one y))
  have hbddN : BddBelow { t : ℝ | ∃ y z : M, y + z = x ∧ t = A.nonMem y ⊔ B.nonMem z } :=
    bddBelow_of_nonneg (by rintro _ ⟨y, z, -, rfl⟩; exact (A.nonMem_nonneg y).trans le_sup_left)
  constructor
  · exact le_csSup hbddM ⟨0, x, zero_add x, by rw [hA0, inf_eq_right.mpr (B.mem_le_one x)]⟩
  · exact csInf_le hbddN ⟨0, x, zero_add x, by rw [hA1, sup_eq_right.mpr (B.nonMem_nonneg x)]⟩

/-- If `A ≤ C` and `B ≤ C` where `C` is an intuitionistic fuzzy ideal, then `ifAdd A B ≤ C`. -/
theorem ifAdd_le_of_isIFIdeal [Ring R] {A B C : AIFS R}
    (hAC : A ≤ C) (hBC : B ≤ C) (hC : IsIFIdeal C) : ifAdd A B ≤ C := by
  intro x
  constructor
  · refine csSup_le ⟨A.mem x ⊓ B.mem 0, x, 0, add_zero x, rfl⟩ ?_
    rintro _ ⟨y, z, rfl, rfl⟩
    exact (inf_le_inf (hAC y).1 (hBC z).1).trans (hC.mem_add y z)
  · refine le_csInf ⟨A.nonMem x ⊔ B.nonMem 0, x, 0, add_zero x, rfl⟩ ?_
    rintro _ ⟨y, z, rfl, rfl⟩
    exact (hC.nonMem_add y z).trans (sup_le_sup (hAC y).2 (hBC z).2)

/-- The sum `ifAdd A B` of two intuitionistic fuzzy submodules is an intuitionistic fuzzy
submodule. -/
theorem isIFSubmodule_ifAdd [Ring R] [AddCommGroup M] [Module R M] {A B : AIFS M}
    (hA : IsIFSubmodule R A) (hB : IsIFSubmodule R B) :
    IsIFSubmodule R (ifAdd A B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm ((ifAdd A B).mem_le_one 0)
    have hbdd : BddAbove { t : ℝ | ∃ y z : M, y + z = 0 ∧ t = A.mem y ⊓ B.mem z } :=
      bddAbove_of_le_one (by rintro _ ⟨y, z, -, rfl⟩; exact inf_le_left.trans (A.mem_le_one y))
    exact le_csSup hbdd ⟨0, 0, add_zero 0, by simp [hA.1, hB.1]⟩
  · apply le_antisymm _ ((ifAdd A B).nonMem_nonneg 0)
    have hbdd : BddBelow { t : ℝ | ∃ y z : M, y + z = 0 ∧ t = A.nonMem y ⊔ B.nonMem z } :=
      bddBelow_of_nonneg (by rintro _ ⟨y, z, -, rfl⟩; exact (A.nonMem_nonneg y).trans le_sup_left)
    exact csInf_le hbdd ⟨0, 0, add_zero 0, by simp [hA.2.1, hB.2.1]⟩
  · intro x₁ x₂
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    rw [lt_inf_iff] at ht
    have hne1 : { s : ℝ | ∃ y z : M, y + z = x₁ ∧ s = A.mem y ⊓ B.mem z }.Nonempty :=
      ⟨_, x₁, 0, add_zero x₁, rfl⟩
    have hne2 : { s : ℝ | ∃ y z : M, y + z = x₂ ∧ s = A.mem y ⊓ B.mem z }.Nonempty :=
      ⟨_, x₂, 0, add_zero x₂, rfl⟩
    obtain ⟨_, ⟨y₁, z₁, h1, rfl⟩, ht1⟩ := exists_lt_of_lt_csSup hne1 ht.1
    obtain ⟨_, ⟨y₂, z₂, h2, rfl⟩, ht2⟩ := exists_lt_of_lt_csSup hne2 ht.2
    have hbdd : BddAbove { s : ℝ | ∃ y z : M, y + z = x₁ + x₂ ∧ s = A.mem y ⊓ B.mem z } :=
      bddAbove_of_le_one (by rintro _ ⟨y, z, -, rfl⟩; exact inf_le_left.trans (A.mem_le_one y))
    have hle : t ≤ A.mem (y₁ + y₂) ⊓ B.mem (z₁ + z₂) :=
      le_inf ((le_inf (ht1.le.trans inf_le_left) (ht2.le.trans inf_le_left)).trans (hA.2.2.1 y₁ y₂))
        ((le_inf (ht1.le.trans inf_le_right) (ht2.le.trans inf_le_right)).trans (hB.2.2.1 z₁ z₂))
    exact hle.trans (le_csSup hbdd ⟨y₁ + y₂, z₁ + z₂, by rw [← h1, ← h2]; abel, rfl⟩)
  · intro x₁ x₂
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    rw [sup_lt_iff] at ht
    have hne1 : { s : ℝ | ∃ y z : M, y + z = x₁ ∧ s = A.nonMem y ⊔ B.nonMem z }.Nonempty :=
      ⟨_, x₁, 0, add_zero x₁, rfl⟩
    have hne2 : { s : ℝ | ∃ y z : M, y + z = x₂ ∧ s = A.nonMem y ⊔ B.nonMem z }.Nonempty :=
      ⟨_, x₂, 0, add_zero x₂, rfl⟩
    obtain ⟨_, ⟨y₁, z₁, h1, rfl⟩, ht1⟩ := exists_lt_of_csInf_lt hne1 ht.1
    obtain ⟨_, ⟨y₂, z₂, h2, rfl⟩, ht2⟩ := exists_lt_of_csInf_lt hne2 ht.2
    have hbdd : BddBelow { s : ℝ | ∃ y z : M, y + z = x₁ + x₂ ∧ s = A.nonMem y ⊔ B.nonMem z } :=
      bddBelow_of_nonneg (by rintro _ ⟨y, z, -, rfl⟩; exact (A.nonMem_nonneg y).trans le_sup_left)
    have hle : A.nonMem (y₁ + y₂) ⊔ B.nonMem (z₁ + z₂) ≤ t :=
      sup_le ((hA.2.2.2.1 y₁ y₂).trans (sup_le (le_sup_left.trans ht1.le)
          (le_sup_left.trans ht2.le)))
        ((hB.2.2.2.1 z₁ z₂).trans (sup_le (le_sup_right.trans ht1.le)
          (le_sup_right.trans ht2.le)))
    exact (csInf_le hbdd ⟨y₁ + y₂, z₁ + z₂, by rw [← h1, ← h2]; abel, rfl⟩).trans hle
  · intro r x
    refine csSup_le ⟨_, x, 0, add_zero x, rfl⟩ ?_
    rintro _ ⟨y, z, rfl, rfl⟩
    have hbdd : BddAbove { s : ℝ | ∃ u v : M, u + v = r • (y + z) ∧ s = A.mem u ⊓ B.mem v } :=
      bddAbove_of_le_one (by rintro _ ⟨u, v, -, rfl⟩; exact inf_le_left.trans (A.mem_le_one u))
    exact (inf_le_inf (hA.2.2.2.2.1 r y) (hB.2.2.2.2.1 r z)).trans
      (le_csSup hbdd ⟨r • y, r • z, (smul_add r y z).symm, rfl⟩)
  · intro r x
    refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ ?_
    rintro _ ⟨y, z, rfl, rfl⟩
    have hbdd :
        BddBelow { s : ℝ | ∃ u v : M, u + v = r • (y + z) ∧ s = A.nonMem u ⊔ B.nonMem v } :=
      bddBelow_of_nonneg (by rintro _ ⟨u, v, -, rfl⟩; exact (A.nonMem_nonneg u).trans le_sup_left)
    exact (csInf_le hbdd ⟨r • y, r • z, (smul_add r y z).symm, rfl⟩).trans
      (sup_le_sup (hA.2.2.2.2.2 r y) (hB.2.2.2.2.2 r z))

end Add

/-! ### Intuitionistic fuzzy radical and residual colon ideal -/

section RadicalAndColon

variable {R M : Type*}

/-- The intuitionistic fuzzy radical `√A = (√μ_A, √ν_A)` of an intuitionistic fuzzy subset `A` of
an `R`-module `M`, defined on `R` by `√μ_A(r) = ⨆ n : ℕ, ⨅ m : M, μ_A(r ^ n • m)` and
`√ν_A(r) = ⨅ n : ℕ, ⨆ m : M, ν_A(r ^ n • m)`. -/
noncomputable def ifRadical (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) : AIFS R where
  mem r := ⨆ n : ℕ, ⨅ m : M, A.mem (r ^ n • m)
  nonMem r := ⨅ n : ℕ, ⨆ m : M, A.nonMem (r ^ n • m)
  mem_nonneg r := by
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ ⨅ m : M, A.mem (r ^ n • m)) :=
      ⟨1, by
        rintro _ ⟨n, rfl⟩
        exact (ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact A.mem_nonneg _⟩ 0).trans (A.mem_le_one _)⟩
    exact (le_ciInf fun m ↦ A.mem_nonneg _).trans (le_ciSup hbdd 0)
  nonMem_nonneg r := by
    refine le_ciInf fun n ↦ ?_
    have hbdd : BddAbove (Set.range fun m : M ↦ A.nonMem (r ^ n • m)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact A.nonMem_le_one _⟩
    exact (A.nonMem_nonneg _).trans (le_ciSup hbdd 0)
  mem_add_nonMem_le_one r := by
    refine iSup_add_iInf_le_one (fun n ↦ ?_) (fun n ↦ ?_)
    · have hbdd : BddAbove (Set.range fun m : M ↦ A.nonMem (r ^ n • m)) :=
        ⟨1, by rintro _ ⟨m, rfl⟩; exact A.nonMem_le_one _⟩
      exact (A.nonMem_nonneg _).trans (le_ciSup hbdd 0)
    · exact iInf_add_iSup_le_one (fun m ↦ A.mem_nonneg _) (fun m ↦ A.mem_add_nonMem_le_one _)

@[simp]
lemma ifRadical_mem [CommRing R] [AddCommGroup M] [Module R M] (A : AIFS M) (r : R) :
    (ifRadical R A).mem r = ⨆ n : ℕ, ⨅ m : M, A.mem (r ^ n • m) := by
  rfl

@[simp]
lemma ifRadical_nonMem [CommRing R] [AddCommGroup M] [Module R M] (A : AIFS M) (r : R) :
    (ifRadical R A).nonMem r = ⨅ n : ℕ, ⨆ m : M, A.nonMem (r ^ n • m) := by
  rfl

/-- For an intuitionistic fuzzy ideal `A` of `R`, the membership grade of `ifRadical R A`
simplifies to `⨆ n : ℕ, A.mem (r ^ n)`. -/
theorem ifRadical_self_mem_of_isIFIdeal [CommRing R] {A : AIFS R} (hA : IsIFIdeal A) (r : R) :
    (ifRadical R A).mem r = ⨆ n : ℕ, A.mem (r ^ n) := by
  rw [ifRadical_mem]
  congr 1 with n
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun m : R ↦ A.mem (r ^ n • m)) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact A.mem_nonneg _⟩
    simpa [smul_eq_mul] using ciInf_le hbdd 1
  · exact le_ciInf fun m ↦ by simpa [smul_eq_mul] using hA.mem_le_mul_right (r ^ n) m

/-- For an intuitionistic fuzzy ideal `A` of `R`, the non-membership grade of `ifRadical R A`
simplifies to `⨅ n : ℕ, A.nonMem (r ^ n)`. -/
theorem ifRadical_self_nonMem_of_isIFIdeal [CommRing R] {A : AIFS R} (hA : IsIFIdeal A) (r : R) :
    (ifRadical R A).nonMem r = ⨅ n : ℕ, A.nonMem (r ^ n) := by
  rw [ifRadical_nonMem]
  congr 1 with n
  apply le_antisymm
  · exact ciSup_le fun m ↦ by simpa [smul_eq_mul] using hA.nonMem_mul_le_left (r ^ n) m
  · have hbdd : BddAbove (Set.range fun m : R ↦ A.nonMem (r ^ n • m)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact A.nonMem_le_one _⟩
    simpa [smul_eq_mul] using le_ciSup hbdd 1

/-- The residual colon intuitionistic fuzzy subset `Ā = (A : M)` of `R` associated with an
intuitionistic fuzzy subset `A` of an `R`-module `M`, defined by
`μ_{Ā}(r) = ⨅ m : M, μ_A(r • m)` and `ν_{Ā}(r) = ⨆ m : M, ν_A(r • m)`. -/
noncomputable def ifColon (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) : AIFS R where
  mem r := ⨅ m : M, A.mem (r • m)
  nonMem r := ⨆ m : M, A.nonMem (r • m)
  mem_nonneg r := le_ciInf fun m ↦ A.mem_nonneg _
  nonMem_nonneg r := by
    have hbdd : BddAbove (Set.range fun m : M ↦ A.nonMem (r • m)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact A.nonMem_le_one _⟩
    exact (A.nonMem_nonneg _).trans (le_ciSup hbdd 0)
  mem_add_nonMem_le_one r :=
    iInf_add_iSup_le_one (fun m ↦ A.mem_nonneg _) (fun m ↦ A.mem_add_nonMem_le_one _)

@[simp]
lemma ifColon_mem [CommRing R] [AddCommGroup M] [Module R M] (A : AIFS M) (r : R) :
    (ifColon R A).mem r = ⨅ m : M, A.mem (r • m) := by
  rfl

@[simp]
lemma ifColon_nonMem [CommRing R] [AddCommGroup M] [Module R M] (A : AIFS M) (r : R) :
    (ifColon R A).nonMem r = ⨆ m : M, A.nonMem (r • m) := by
  rfl

/-- For an intuitionistic fuzzy ideal `A` of `R`, `ifColon R A = A`. -/
theorem ifColon_self_eq_of_isIFIdeal [CommRing R] {A : AIFS R} (hA : IsIFIdeal A) :
    ifColon R A = A := by
  ext r
  · rw [ifColon_mem]
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fun m : R ↦ A.mem (r • m)) :=
        ⟨0, by rintro _ ⟨m, rfl⟩; exact A.mem_nonneg _⟩
      simpa [smul_eq_mul] using ciInf_le hbdd 1
    · exact le_ciInf fun m ↦ by simpa [smul_eq_mul] using hA.mem_le_mul_right r m
  · rw [ifColon_nonMem]
    apply le_antisymm
    · exact ciSup_le fun m ↦ by simpa [smul_eq_mul] using hA.nonMem_mul_le_left r m
    · have hbdd : BddAbove (Set.range fun m : R ↦ A.nonMem (r • m)) :=
        ⟨1, by rintro _ ⟨m, rfl⟩; exact A.nonMem_le_one _⟩
      simpa [smul_eq_mul] using le_ciSup hbdd 1

end RadicalAndColon

/-! ### Characteristic intuitionistic fuzzy submodules -/

section Char

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The intuitionistic fuzzy characteristic function `χ_N` of a submodule `N : Submodule R M`,
taking value `(1, 0)` on `N` and `(0, 1)` outside `N`. -/
noncomputable def charAIFS (N : Submodule R M) : AIFS M where
  mem x := by classical exact if x ∈ N then 1 else 0
  nonMem x := by classical exact if x ∈ N then 0 else 1
  mem_nonneg x := by classical split_ifs <;> norm_num
  nonMem_nonneg x := by classical split_ifs <;> norm_num
  mem_add_nonMem_le_one x := by classical split_ifs <;> norm_num

@[simp]
lemma charAIFS_mem_of_mem {N : Submodule R M} {x : M} (hx : x ∈ N) :
    (charAIFS N).mem x = 1 := by
  classical
  change (if x ∈ N then (1 : ℝ) else 0) = 1
  exact ite_eq_left hx

@[simp]
lemma charAIFS_mem_of_notMem {N : Submodule R M} {x : M} (hx : x ∉ N) :
    (charAIFS N).mem x = 0 := by
  classical
  change (if x ∈ N then (1 : ℝ) else 0) = 0
  exact ite_eq_right hx

@[simp]
lemma charAIFS_nonMem_of_mem {N : Submodule R M} {x : M} (hx : x ∈ N) :
    (charAIFS N).nonMem x = 0 := by
  classical
  change (if x ∈ N then (0 : ℝ) else 1) = 0
  exact ite_eq_left hx

@[simp]
lemma charAIFS_nonMem_of_notMem {N : Submodule R M} {x : M} (hx : x ∉ N) :
    (charAIFS N).nonMem x = 1 := by
  classical
  change (if x ∈ N then (0 : ℝ) else 1) = 1
  exact ite_eq_right hx

end Char

/-- The characteristic AIFS `charAIFS N` of any submodule `N` is an intuitionistic fuzzy
submodule. -/
theorem isIFSubmodule_charAIFS {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : IsIFSubmodule R (charAIFS N) := by
  refine ⟨charAIFS_mem_of_mem N.zero_mem, charAIFS_nonMem_of_mem N.zero_mem, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · simp [hx, hy, N.add_mem hx hy]
    · simp [hx, hy, (charAIFS N).mem_nonneg]
    · simp [hx, hy, (charAIFS N).mem_nonneg]
    · simp [hx, hy, (charAIFS N).mem_nonneg]
  · intro x y
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · simp [hx, hy, N.add_mem hx hy]
    · simp [hx, hy, (charAIFS N).nonMem_le_one]
    · simp [hx, hy, (charAIFS N).nonMem_le_one]
    · simp [hx, hy, (charAIFS N).nonMem_le_one]
  · intro r x
    by_cases hx : x ∈ N
    · simp [hx, N.smul_mem r hx]
    · simp [hx, (charAIFS N).mem_nonneg]
  · intro r x
    by_cases hx : x ∈ N
    · simp [hx, N.smul_mem r hx]
    · simp [hx, (charAIFS N).nonMem_le_one]

/-! ### Intuitionistic fuzzy primary submodules, weakly primary ideals, and prime ideals -/

section PrimaryAndPrime

variable {R M : Type*}

/-- An intuitionistic fuzzy submodule `A` of an `R`-module `M` is an intuitionistic fuzzy primary
submodule if for all `r : R` and `m : M`, either
`A.mem (r • m) = A.mem m ∧ A.nonMem (r • m) = A.nonMem m` or
`A.mem (r • m) ≤ (ifRadical R A).mem r ∧ (ifRadical R A).nonMem r ≤ A.nonMem (r • m)`. -/
def IsIFPrimarySubmodule (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) : Prop :=
  IsIFSubmodule R A ∧
  ∀ (r : R) (m : M),
    (A.mem (r • m) = A.mem m ∧ A.nonMem (r • m) = A.nonMem m) ∨
    (A.mem (r • m) ≤ (ifRadical R A).mem r ∧ (ifRadical R A).nonMem r ≤ A.nonMem (r • m))

@[simp]
lemma isIFPrimarySubmodule_iff (R : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    {A : AIFS M} :
    IsIFPrimarySubmodule R A ↔
      IsIFSubmodule R A ∧
      ∀ (r : R) (m : M),
        (A.mem (r • m) = A.mem m ∧ A.nonMem (r • m) = A.nonMem m) ∨
        (A.mem (r • m) ≤ (ifRadical R A).mem r ∧ (ifRadical R A).nonMem r ≤ A.nonMem (r • m)) :=
  Iff.rfl

/-- An intuitionistic fuzzy primary submodule is an intuitionistic fuzzy submodule. -/
lemma IsIFPrimarySubmodule.isIFSubmodule [CommRing R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFPrimarySubmodule R A) : IsIFSubmodule R A := hA.1

/-- Primary condition for an intuitionistic fuzzy primary submodule. -/
lemma IsIFPrimarySubmodule.primary_cond [CommRing R] [AddCommGroup M] [Module R M] {A : AIFS M}
    (hA : IsIFPrimarySubmodule R A) (r : R) (m : M) :
    (A.mem (r • m) = A.mem m ∧ A.nonMem (r • m) = A.nonMem m) ∨
    (A.mem (r • m) ≤ (ifRadical R A).mem r ∧ (ifRadical R A).nonMem r ≤ A.nonMem (r • m)) :=
  hA.2 r m

/-- An intuitionistic fuzzy ideal `A` of a commutative ring `R` is an intuitionistic fuzzy weakly
primary ideal if for all `x, y : R`, either
`A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x` or there exists `n : ℕ` with
`A.mem (x * y) ≤ A.mem (y ^ n) ∧ A.nonMem (y ^ n) ≤ A.nonMem (x * y)`. -/
def IsIFWeaklyPrimaryIdeal [CommRing R] (A : AIFS R) : Prop :=
  IsIFIdeal A ∧
  ∀ x y : R,
    (A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x) ∨
    ∃ n : ℕ, A.mem (x * y) ≤ A.mem (y ^ n) ∧ A.nonMem (y ^ n) ≤ A.nonMem (x * y)

@[simp]
lemma isIFWeaklyPrimaryIdeal_iff [CommRing R] {A : AIFS R} :
    IsIFWeaklyPrimaryIdeal A ↔
      IsIFIdeal A ∧
      ∀ x y : R,
        (A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x) ∨
        ∃ n : ℕ, A.mem (x * y) ≤ A.mem (y ^ n) ∧ A.nonMem (y ^ n) ≤ A.nonMem (x * y) :=
  Iff.rfl

/-- An intuitionistic fuzzy weakly primary ideal is an intuitionistic fuzzy ideal. -/
lemma IsIFWeaklyPrimaryIdeal.isIFIdeal [CommRing R] {A : AIFS R}
    (hA : IsIFWeaklyPrimaryIdeal A) : IsIFIdeal A := hA.1

/-- Weakly primary condition for an intuitionistic fuzzy weakly primary ideal. -/
lemma IsIFWeaklyPrimaryIdeal.weakly_primary_cond [CommRing R] {A : AIFS R}
    (hA : IsIFWeaklyPrimaryIdeal A) (x y : R) :
    (A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x) ∨
    ∃ n : ℕ, A.mem (x * y) ≤ A.mem (y ^ n) ∧ A.nonMem (y ^ n) ≤ A.nonMem (x * y) :=
  hA.2 x y

/-- An intuitionistic fuzzy ideal `A` of a commutative ring `R` is an intuitionistic fuzzy prime
ideal (weakly completely prime ideal) if for all `x, y : R`, either
`A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x` or
`A.mem (x * y) = A.mem y ∧ A.nonMem (x * y) = A.nonMem y`. -/
def IsIFPrimeIdeal [CommRing R] (A : AIFS R) : Prop :=
  IsIFIdeal A ∧
  ∀ x y : R,
    (A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x) ∨
    (A.mem (x * y) = A.mem y ∧ A.nonMem (x * y) = A.nonMem y)

@[simp]
lemma isIFPrimeIdeal_iff [CommRing R] {A : AIFS R} :
    IsIFPrimeIdeal A ↔
      IsIFIdeal A ∧
      ∀ x y : R,
        (A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x) ∨
        (A.mem (x * y) = A.mem y ∧ A.nonMem (x * y) = A.nonMem y) :=
  Iff.rfl

/-- An intuitionistic fuzzy prime ideal is an intuitionistic fuzzy ideal. -/
lemma IsIFPrimeIdeal.isIFIdeal [CommRing R] {A : AIFS R} (hA : IsIFPrimeIdeal A) :
    IsIFIdeal A := hA.1

/-- Prime condition for an intuitionistic fuzzy prime ideal. -/
lemma IsIFPrimeIdeal.prime_cond [CommRing R] {A : AIFS R} (hA : IsIFPrimeIdeal A) (x y : R) :
    (A.mem (x * y) = A.mem x ∧ A.nonMem (x * y) = A.nonMem x) ∨
    (A.mem (x * y) = A.mem y ∧ A.nonMem (x * y) = A.nonMem y) :=
  hA.2 x y

/-- In an intuitionistic fuzzy prime ideal, `μ_A(x * y) = μ_A(x) ⊔ μ_A(y)`. -/
theorem IsIFPrimeIdeal.mem_mul_eq_sup [CommRing R] {A : AIFS R} (hA : IsIFPrimeIdeal A)
    (x y : R) : A.mem (x * y) = A.mem x ⊔ A.mem y := by
  apply le_antisymm _ (hA.1.2.2.1 x y)
  rcases hA.2 x y with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm]; exact le_sup_left
  · rw [hm]; exact le_sup_right

/-- In an intuitionistic fuzzy prime ideal, `ν_A(x * y) = ν_A(x) ⊓ ν_A(y)`. -/
theorem IsIFPrimeIdeal.nonMem_mul_eq_inf [CommRing R] {A : AIFS R} (hA : IsIFPrimeIdeal A)
    (x y : R) : A.nonMem (x * y) = A.nonMem x ⊓ A.nonMem y := by
  apply le_antisymm (hA.1.2.2.2 x y) _
  rcases hA.2 x y with ⟨-, hn⟩ | ⟨-, hn⟩
  · rw [hn]; exact inf_le_left
  · rw [hn]; exact inf_le_right

end PrimaryAndPrime

end Papers.arxiv_2207_09772

end
