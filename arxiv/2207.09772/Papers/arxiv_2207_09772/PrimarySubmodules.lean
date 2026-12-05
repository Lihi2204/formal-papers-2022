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

public import Papers.arxiv_2207_09772.RadicalAndColon

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intuitionistic Fuzzy Primary Submodules, Level Cuts, Radicals, and Homomorphisms

This module formalizes the characterization and functorial theory of intuitionistic fuzzy primary
submodules on `IntuitionisticFuzzy.AIFS` and Mathlib's `Submodule.IsPrimary` / `Ideal.IsPrime`
APIs, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_09772.isIFPrimarySubmodule_charAIFS_iff_eq_top_or_isPrimary`,
  `Papers.arxiv_2207_09772.isIFPrimarySubmodule_charAIFS_iff`.
- `Papers.arxiv_2207_09772.levelCutSubmodule_primary_divisibility`,
  `Papers.arxiv_2207_09772.isPrimary_levelCutSubmodule`,
  `Papers.arxiv_2207_09772.levelCutSubmodule_primary_divisibility_of_isFiniteValued`,
  `Papers.arxiv_2207_09772.isPrimary_levelCutSubmodule_of_isFiniteValued`,
  `Papers.arxiv_2207_09772.strictLevelCutSubmodule_primary_divisibility`,
  `Papers.arxiv_2207_09772.isPrimary_strictLevelCutSubmodule`,
  `Papers.arxiv_2207_09772.isIFPrimarySubmodule_of_isPrimary_levelCutSubmodule`.
- `Papers.arxiv_2207_09772.ifSupportSubmodule_primary_divisibility`,
  `Papers.arxiv_2207_09772.isPrimary_ifSupportSubmodule`.
- `Papers.arxiv_2207_09772.isIFWeaklyPrimaryIdeal_ifColon`,
  `Papers.arxiv_2207_09772.isIFIdeal_ifRadical_of_isIFIdeal`,
  `Papers.arxiv_2207_09772.isIFPrimeIdeal_ifRadical_of_isIFWeaklyPrimaryIdeal`,
  `Papers.arxiv_2207_09772.isIFPrimeIdeal_ifRadical`,
  `Papers.arxiv_2207_09772.isPrime_levelCutSubmodule_of_isIFPrimeIdeal`,
  `Papers.arxiv_2207_09772.ifRadical_ne_top_of_ne_top`.
- `Papers.arxiv_2207_09772.isIFWeaklyPrimaryIdeal_iff_radical_cond`,
  `Papers.arxiv_2207_09772.isIFPrimarySubmodule_iff_isIFWeaklyPrimaryIdeal`.
- `Papers.arxiv_2207_09772.isIFPrimarySubmodule_ifImage`,
  `Papers.arxiv_2207_09772.isIFPrimarySubmodule_ifPreimage`.

## Source correspondence

All anchors refer to `arXiv:2207.09772v1`
(`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

- Proposition 3.10 (L551-590): `isIFPrimarySubmodule_charAIFS_iff_eq_top_or_isPrimary`,
  `isIFPrimarySubmodule_charAIFS_iff`.
- Proposition 3.11 (L591-600) and finite-valued / strict-cut remark (L601-604):
  `levelCutSubmodule_primary_divisibility`, `isPrimary_levelCutSubmodule`,
  `levelCutSubmodule_primary_divisibility_of_isFiniteValued`,
  `isPrimary_levelCutSubmodule_of_isFiniteValued`,
  `strictLevelCutSubmodule_primary_divisibility`, `isPrimary_strictLevelCutSubmodule`.
- Proposition 3.12 (L605-623): `isIFPrimarySubmodule_of_isPrimary_levelCutSubmodule`.
- Proposition 3.14 (L628-635): `ifSupportSubmodule_primary_divisibility`,
  `isPrimary_ifSupportSubmodule`.
- Proposition 3.17 (L666-701): `isIFWeaklyPrimaryIdeal_ifColon`,
  `isIFPrimeIdeal_ifRadical_of_isIFWeaklyPrimaryIdeal`, `isIFPrimeIdeal_ifRadical`,
  `isPrime_levelCutSubmodule_of_isIFPrimeIdeal`, `ifRadical_ne_top_of_ne_top`.
- Theorem 3.18 (L703-732): `isIFPrimarySubmodule_iff_isIFWeaklyPrimaryIdeal`,
  `isIFWeaklyPrimaryIdeal_iff_radical_cond`.
- Theorem 3.22 (L828-867): `isIFPrimarySubmodule_ifImage`.
- Theorem 3.23 (L868-889): `isIFPrimarySubmodule_ifPreimage`.

## Formalization Notes

See `README.md#formalization-notes` for the properness condition `≠ ⊤` on
`Submodule.IsPrimary` in Propositions 3.10, 3.11, and 3.14, and the boundary condition
`A.mem 0 = 1 ∧ A.nonMem 0 = 0` separating `IsIFIdeal` from `IsIFSubmodule` in Theorem 3.18.
-/

public section

namespace Papers.arxiv_2207_09772

open IntuitionisticFuzzy

/-! ### Private boundedness and finite-sum helpers -/

section Helpers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma bddBelow_mem_smul (A : AIFS M) (r : R) :
    BddBelow (Set.range fun m : M ↦ A.mem (r • m)) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact A.mem_nonneg _⟩

private lemma bddAbove_nonMem_smul (A : AIFS M) (r : R) :
    BddAbove (Set.range fun m : M ↦ A.nonMem (r • m)) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact A.nonMem_le_one _⟩

private lemma bddAbove_iInf_mem_pow (A : AIFS M) (r : R) :
    BddAbove (Set.range fun n : ℕ ↦ ⨅ m : M, A.mem (r ^ n • m)) :=
  ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (ciInf_le (bddBelow_mem_smul A (r ^ n)) 0).trans (A.mem_le_one _)⟩

private lemma bddBelow_iSup_nonMem_pow (A : AIFS M) (r : R) :
    BddBelow (Set.range fun n : ℕ ↦ ⨆ m : M, A.nonMem (r ^ n • m)) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact (A.nonMem_nonneg _).trans (le_ciSup (bddAbove_nonMem_smul A (r ^ n)) 0)⟩

private lemma bddAbove_mem_pow (I : AIFS R) (r : R) :
    BddAbove (Set.range fun n : ℕ ↦ I.mem (r ^ n)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact I.mem_le_one _⟩

private lemma bddBelow_nonMem_pow (I : AIFS R) (r : R) :
    BddBelow (Set.range fun n : ℕ ↦ I.nonMem (r ^ n)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact I.nonMem_nonneg _⟩

private lemma ifSupportSubmodule_eq_strictLevelCutSubmodule
    {A : AIFS M} (hA : IsIFSubmodule R A) :
    ifSupportSubmodule R A hA = strictLevelCutSubmodule R A hA zero_lt_one zero_lt_one := by
  ext x
  simp only [mem_ifSupportSubmodule, mem_strictLevelCutSubmodule]

private lemma le_mem_sum_of_isIFIdeal {ι : Type*} {I : AIFS R} (hI : IsIFIdeal I)
    {s : Finset ι} (hs : s.Nonempty) (f : ι → R) {c : ℝ}
    (hf : ∀ i ∈ s, c ≤ I.mem (f i)) :
    c ≤ I.mem (∑ i ∈ s, f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    exact (le_inf (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))).trans (hI.mem_add _ _)

private lemma nonMem_sum_le_of_isIFIdeal {ι : Type*} {I : AIFS R} (hI : IsIFIdeal I)
    {s : Finset ι} (hs : s.Nonempty) (f : ι → R) {c : ℝ}
    (hf : ∀ i ∈ s, I.nonMem (f i) ≤ c) :
    I.nonMem (∑ i ∈ s, f i) ≤ c := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    exact (hI.nonMem_add _ _).trans
      (sup_le (hf a (Finset.mem_cons_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))))

end Helpers

/-! ### Characteristic intuitionistic fuzzy primary submodules -/

section CharacteristicPrimary

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The characteristic AIFS `charAIFS N` of a submodule `N` is an intuitionistic fuzzy primary
submodule if and only if either `N = ⊤` or `N` is a primary submodule of `M`. -/
theorem isIFPrimarySubmodule_charAIFS_iff_eq_top_or_isPrimary (N : Submodule R M) :
    IsIFPrimarySubmodule R (charAIFS N) ↔ N = ⊤ ∨ N.IsPrimary := by
  constructor
  · intro h
    by_cases htop : N = ⊤
    · exact Or.inl htop
    · refine Or.inr ⟨htop, fun {r m} hrm ↦ ?_⟩
      rcases h.primary_cond r m with ⟨hm, -⟩ | ⟨hm, -⟩
      · left
        by_contra hmN
        rw [charAIFS_mem_of_mem hrm, charAIFS_mem_of_notMem hmN] at hm
        linarith
      · right
        change r ∈ (N.colon Set.univ).radical
        by_contra hr
        rw [charAIFS_mem_of_mem hrm, ifRadical_charAIFS, charAIFS_mem_of_notMem hr] at hm
        linarith
  · intro h
    rw [isIFPrimarySubmodule_iff]
    refine ⟨isIFSubmodule_charAIFS N, fun r m ↦ ?_⟩
    rcases h with rfl | hprim
    · exact Or.inl ⟨by simp, by simp⟩
    · by_cases hrm : r • m ∈ N
      · rcases hprim.mem_or_mem hrm with hm | hr
        · exact Or.inl ⟨by simp [hrm, hm], by simp [hrm, hm]⟩
        · exact Or.inr ⟨by simp [hrm, ifRadical_charAIFS, hr],
            by simp [hrm, ifRadical_charAIFS, hr]⟩
      · have hm : m ∉ N := fun hm ↦ hrm (N.smul_mem r hm)
        exact Or.inl ⟨by simp [hrm, hm], by simp [hrm, hm]⟩

/-- For a proper submodule `N ≠ ⊤` of `M`, the characteristic AIFS `charAIFS N` is an
intuitionistic fuzzy primary submodule if and only if `N` is a primary submodule of `M`. -/
theorem isIFPrimarySubmodule_charAIFS_iff {N : Submodule R M} (hN : N ≠ ⊤) :
    IsIFPrimarySubmodule R (charAIFS N) ↔ N.IsPrimary := by
  rw [isIFPrimarySubmodule_charAIFS_iff_eq_top_or_isPrimary, or_iff_right hN]

end CharacteristicPrimary

/-! ### Level cuts and support of intuitionistic fuzzy primary submodules -/

section LevelCutsAndSupport

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma levelCutSubmodule_primary_divisibility_of_cut_eq
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hcut : levelCutSet (ifRadical R A) α β =
      (((levelCutSubmodule R A hA.isIFSubmodule hα hβ).colon Set.univ).radical : Set R))
    {r : R} {m : M} (hrm : r • m ∈ levelCutSubmodule R A hA.isIFSubmodule hα hβ) :
    m ∈ levelCutSubmodule R A hA.isIFSubmodule hα hβ ∨
      r ∈ ((levelCutSubmodule R A hA.isIFSubmodule hα hβ).colon Set.univ).radical := by
  rw [mem_levelCutSubmodule] at hrm
  rcases hA.primary_cond r m with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · left
    rw [mem_levelCutSubmodule, ← hm, ← hn]
    exact hrm
  · right
    have hr : r ∈ levelCutSet (ifRadical R A) α β :=
      mem_levelCutSet.mpr ⟨hrm.1.trans hm, hn.trans hrm.2⟩
    rwa [hcut] at hr

/-- For an intuitionistic fuzzy primary submodule `A` with the `sup` property, every
`(α, β)`-level cut submodule satisfies the primary divisibility condition. -/
theorem levelCutSubmodule_primary_divisibility
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) (hsup : HasSupProperty A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) {r : R} {m : M}
    (hrm : r • m ∈ levelCutSubmodule R A hA.isIFSubmodule hα hβ) :
    m ∈ levelCutSubmodule R A hA.isIFSubmodule hα hβ ∨
      r ∈ ((levelCutSubmodule R A hA.isIFSubmodule hα hβ).colon Set.univ).radical :=
  levelCutSubmodule_primary_divisibility_of_cut_eq hA hα hβ
    (levelCutSet_ifRadical hA.isIFSubmodule hsup hα hβ) hrm

/-- Every proper `(α, β)`-level cut submodule of an intuitionistic fuzzy primary submodule `A`
with the `sup` property is a primary submodule of `M`. -/
theorem isPrimary_levelCutSubmodule
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) (hsup : HasSupProperty A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hne : levelCutSubmodule R A hA.isIFSubmodule hα hβ ≠ ⊤) :
    (levelCutSubmodule R A hA.isIFSubmodule hα hβ).IsPrimary :=
  ⟨hne, fun hrm ↦ levelCutSubmodule_primary_divisibility hA hsup hα hβ hrm⟩

/-- For a finite-valued intuitionistic fuzzy primary submodule `A`, every `(α, β)`-level cut
submodule satisfies the primary divisibility condition. -/
theorem levelCutSubmodule_primary_divisibility_of_isFiniteValued
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) (hfin : IsFiniteValued A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) {r : R} {m : M}
    (hrm : r • m ∈ levelCutSubmodule R A hA.isIFSubmodule hα hβ) :
    m ∈ levelCutSubmodule R A hA.isIFSubmodule hα hβ ∨
      r ∈ ((levelCutSubmodule R A hA.isIFSubmodule hα hβ).colon Set.univ).radical :=
  levelCutSubmodule_primary_divisibility_of_cut_eq hA hα hβ
    (levelCutSet_ifRadical_of_isFiniteValued hA.isIFSubmodule hfin hα hβ) hrm

/-- Every proper `(α, β)`-level cut submodule of a finite-valued intuitionistic fuzzy primary
submodule `A` is a primary submodule of `M`. -/
theorem isPrimary_levelCutSubmodule_of_isFiniteValued
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) (hfin : IsFiniteValued A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hne : levelCutSubmodule R A hA.isIFSubmodule hα hβ ≠ ⊤) :
    (levelCutSubmodule R A hA.isIFSubmodule hα hβ).IsPrimary :=
  ⟨hne, fun hrm ↦ levelCutSubmodule_primary_divisibility_of_isFiniteValued hA hfin hα hβ hrm⟩

/-- For any intuitionistic fuzzy primary submodule `A`, every strict `(α, β)`-level cut submodule
satisfies the primary divisibility condition without requiring the `sup` property. -/
theorem strictLevelCutSubmodule_primary_divisibility
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A)
    {α β : ℝ} (hα : α < 1) (hβ : 0 < β) {r : R} {m : M}
    (hrm : r • m ∈ strictLevelCutSubmodule R A hA.isIFSubmodule hα hβ) :
    m ∈ strictLevelCutSubmodule R A hA.isIFSubmodule hα hβ ∨
      r ∈ ((strictLevelCutSubmodule R A hA.isIFSubmodule hα hβ).colon Set.univ).radical := by
  rw [mem_strictLevelCutSubmodule] at hrm
  rcases hA.primary_cond r m with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · left
    rw [mem_strictLevelCutSubmodule, ← hm, ← hn]
    exact hrm
  · right
    have hr : r ∈ strictLevelCutSet (ifRadical R A) α β :=
      mem_strictLevelCutSet.mpr ⟨hrm.1.trans_le hm, hn.trans_lt hrm.2⟩
    exact strictLevelCutSet_ifRadical_subset hA.isIFSubmodule hα hβ hr

/-- Every proper strict `(α, β)`-level cut submodule of an intuitionistic fuzzy primary submodule
`A` is a primary submodule of `M` without requiring the `sup` property. -/
theorem isPrimary_strictLevelCutSubmodule
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A)
    {α β : ℝ} (hα : α < 1) (hβ : 0 < β)
    (hne : strictLevelCutSubmodule R A hA.isIFSubmodule hα hβ ≠ ⊤) :
    (strictLevelCutSubmodule R A hA.isIFSubmodule hα hβ).IsPrimary :=
  ⟨hne, fun hrm ↦ strictLevelCutSubmodule_primary_divisibility hA hα hβ hrm⟩

/-- If every proper `(α, β)`-level cut (with `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`) of an intuitionistic
fuzzy submodule `A` is a primary submodule of `M`, then `A` is an intuitionistic fuzzy primary
submodule of `M`. -/
theorem isIFPrimarySubmodule_of_isPrimary_levelCutSubmodule
    {A : AIFS M} (hA : IsIFSubmodule R A)
    (hcuts : ∀ {α β : ℝ}, 0 ≤ α → ∀ (hβ0 : 0 ≤ β) (hαβ : α + β ≤ 1),
      levelCutSubmodule R A hA (le_trans (le_add_of_nonneg_right hβ0) hαβ) hβ0 ≠ ⊤ →
        (levelCutSubmodule R A hA (le_trans (le_add_of_nonneg_right hβ0) hαβ) hβ0).IsPrimary) :
    IsIFPrimarySubmodule R A := by
  rw [isIFPrimarySubmodule_iff]
  refine ⟨hA, fun r m ↦ ?_⟩
  let α : ℝ := A.mem (r • m)
  let β : ℝ := A.nonMem (r • m)
  have hα0 : 0 ≤ α := A.mem_nonneg (r • m)
  have hβ0 : 0 ≤ β := A.nonMem_nonneg (r • m)
  have hαβ : α + β ≤ 1 := A.mem_add_nonMem_le_one (r • m)
  let hα1 : α ≤ 1 := le_trans (le_add_of_nonneg_right hβ0) hαβ
  let L : Submodule R M := levelCutSubmodule R A hA hα1 hβ0
  have hrm : r • m ∈ L := mem_levelCutSubmodule.mpr ⟨le_rfl, le_rfl⟩
  have hmem_L_imp : m ∈ L → A.mem (r • m) = A.mem m ∧ A.nonMem (r • m) = A.nonMem m := by
    intro hmL
    rw [mem_levelCutSubmodule] at hmL
    exact ⟨le_antisymm hmL.1 (hA.mem_smul r m), le_antisymm (hA.nonMem_smul r m) hmL.2⟩
  by_cases htop : L = ⊤
  · exact Or.inl (hmem_L_imp (by rw [htop]; exact Submodule.mem_top))
  · have hL : L.IsPrimary := hcuts hα0 hβ0 hαβ htop
    rcases hL.mem_or_mem hrm with hmL | hr
    · exact Or.inl (hmem_L_imp hmL)
    · right
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
      have hpow : ∀ x : M, α ≤ A.mem (r ^ n • x) ∧ A.nonMem (r ^ n • x) ≤ β := fun x ↦
        (mem_levelCutSubmodule.mp (Submodule.mem_colon.mp hn x (Set.mem_univ x)))
      constructor
      · rw [ifRadical_mem]
        exact (le_ciInf fun x ↦ (hpow x).1).trans (le_ciSup (bddAbove_iInf_mem_pow A r) n)
      · rw [ifRadical_nonMem]
        exact (ciInf_le (bddBelow_iSup_nonMem_pow A r) n).trans (ciSup_le fun x ↦ (hpow x).2)

/-- The support submodule `ifSupportSubmodule R A` of an intuitionistic fuzzy primary submodule
satisfies the primary divisibility condition. -/
theorem ifSupportSubmodule_primary_divisibility
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) {r : R} {m : M}
    (hrm : r • m ∈ ifSupportSubmodule R A hA.isIFSubmodule) :
    m ∈ ifSupportSubmodule R A hA.isIFSubmodule ∨
      r ∈ ((ifSupportSubmodule R A hA.isIFSubmodule).colon Set.univ).radical := by
  rw [ifSupportSubmodule_eq_strictLevelCutSubmodule hA.isIFSubmodule] at hrm ⊢
  exact strictLevelCutSubmodule_primary_divisibility hA zero_lt_one zero_lt_one hrm

/-- If the support submodule `ifSupportSubmodule R A` of an intuitionistic fuzzy primary submodule
is proper, then it is a primary submodule of `M`. -/
theorem isPrimary_ifSupportSubmodule
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A)
    (hne : ifSupportSubmodule R A hA.isIFSubmodule ≠ ⊤) :
    (ifSupportSubmodule R A hA.isIFSubmodule).IsPrimary := by
  rw [ifSupportSubmodule_eq_strictLevelCutSubmodule hA.isIFSubmodule] at hne ⊢
  exact isPrimary_strictLevelCutSubmodule hA zero_lt_one zero_lt_one hne

end LevelCutsAndSupport

/-! ### Weakly primary residual colon ideals and prime radicals -/

section ColonAndRadical

variable {R : Type*} [CommRing R]

/-- The intuitionistic fuzzy radical `ifRadical R I` of any intuitionistic fuzzy ideal `I` of `R`
is an intuitionistic fuzzy ideal of `R`. -/
theorem isIFIdeal_ifRadical_of_isIFIdeal {I : AIFS R} (hI : IsIFIdeal I) :
    IsIFIdeal (ifRadical R I) := by
  rw [isIFIdeal_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    rw [lt_inf_iff, ifRadical_self_mem_of_isIFIdeal hI, ifRadical_self_mem_of_isIFIdeal hI] at ht
    obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup ht.1
    obtain ⟨n₂, hn₂⟩ := exists_lt_of_lt_ciSup ht.2
    rw [ifRadical_self_mem_of_isIFIdeal hI]
    refine le_trans ?_ (le_ciSup (bddAbove_mem_pow I (x - y)) (n₁ + n₂))
    rw [sub_eq_add_neg, add_pow]
    have hne : (Finset.range (n₁ + n₂ + 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
    refine le_mem_sum_of_isIFIdeal hI hne _ fun k _ ↦ ?_
    by_cases hkn : n₁ ≤ k
    · have hterm :
          x ^ k * (-y) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R) =
            x ^ k * ((-y) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) := by ring
      rw [hterm]
      exact (hn₁.le.trans (hI.mem_pow_mono x hkn)).trans (hI.mem_le_mul_right _ _)
    · have hk2 : n₂ ≤ n₁ + n₂ - k := by omega
      have hneg : (-y) ^ (n₁ + n₂ - k) = (-1 : R) ^ (n₁ + n₂ - k) * y ^ (n₁ + n₂ - k) := by
        rw [← mul_pow, neg_one_mul]
      have hterm :
          x ^ k * (-y) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R) =
            (x ^ k * (-1 : R) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) *
              y ^ (n₁ + n₂ - k) := by
        rw [hneg]; ring
      rw [hterm]
      exact (hn₂.le.trans (hI.mem_pow_mono y hk2)).trans (hI.mem_le_mul_left _ _)
  · intro x y
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    rw [sup_lt_iff, ifRadical_self_nonMem_of_isIFIdeal hI,
      ifRadical_self_nonMem_of_isIFIdeal hI] at ht
    obtain ⟨n₁, hn₁⟩ := exists_lt_of_ciInf_lt ht.1
    obtain ⟨n₂, hn₂⟩ := exists_lt_of_ciInf_lt ht.2
    rw [ifRadical_self_nonMem_of_isIFIdeal hI]
    refine le_trans (ciInf_le (bddBelow_nonMem_pow I (x - y)) (n₁ + n₂)) ?_
    rw [sub_eq_add_neg, add_pow]
    have hne : (Finset.range (n₁ + n₂ + 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
    refine nonMem_sum_le_of_isIFIdeal hI hne _ fun k _ ↦ ?_
    by_cases hkn : n₁ ≤ k
    · have hterm :
          x ^ k * (-y) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R) =
            x ^ k * ((-y) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) := by ring
      rw [hterm]
      exact (hI.nonMem_mul_le_left _ _).trans ((hI.nonMem_pow_anti x hkn).trans hn₁.le)
    · have hk2 : n₂ ≤ n₁ + n₂ - k := by omega
      have hneg : (-y) ^ (n₁ + n₂ - k) = (-1 : R) ^ (n₁ + n₂ - k) * y ^ (n₁ + n₂ - k) := by
        rw [← mul_pow, neg_one_mul]
      have hterm :
          x ^ k * (-y) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R) =
            (x ^ k * (-1 : R) ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) *
              y ^ (n₁ + n₂ - k) := by
        rw [hneg]; ring
      rw [hterm]
      exact (hI.nonMem_mul_le_right _ _).trans ((hI.nonMem_pow_anti y hk2).trans hn₂.le)
  · intro x y
    rw [ifRadical_self_mem_of_isIFIdeal hI, ifRadical_self_mem_of_isIFIdeal hI,
      ifRadical_self_mem_of_isIFIdeal hI]
    refine sup_le (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ ?_)
    · exact (hI.mem_le_mul_right (x ^ n) (y ^ n)).trans
        (by rw [← mul_pow]; exact le_ciSup (bddAbove_mem_pow I (x * y)) n)
    · exact (hI.mem_le_mul_left (x ^ n) (y ^ n)).trans
        (by rw [← mul_pow]; exact le_ciSup (bddAbove_mem_pow I (x * y)) n)
  · intro x y
    rw [ifRadical_self_nonMem_of_isIFIdeal hI, ifRadical_self_nonMem_of_isIFIdeal hI,
      ifRadical_self_nonMem_of_isIFIdeal hI]
    refine le_inf (le_ciInf fun n ↦ ?_) (le_ciInf fun n ↦ ?_)
    · exact (ciInf_le (bddBelow_nonMem_pow I (x * y)) n).trans
        (by rw [mul_pow]; exact hI.nonMem_mul_le_left (x ^ n) (y ^ n))
    · exact (ciInf_le (bddBelow_nonMem_pow I (x * y)) n).trans
        (by rw [mul_pow]; exact hI.nonMem_mul_le_right (x ^ n) (y ^ n))

/-- The intuitionistic fuzzy radical `ifRadical R I` of an intuitionistic fuzzy weakly primary
ideal `I` of `R` is an intuitionistic fuzzy prime ideal of `R`. -/
theorem isIFPrimeIdeal_ifRadical_of_isIFWeaklyPrimaryIdeal {I : AIFS R}
    (hI : IsIFWeaklyPrimaryIdeal I) :
    IsIFPrimeIdeal (ifRadical R I) := by
  have hRad : IsIFIdeal (ifRadical R I) := isIFIdeal_ifRadical_of_isIFIdeal hI.isIFIdeal
  rw [isIFPrimeIdeal_iff]
  refine ⟨hRad, fun x y ↦ ?_⟩
  let P : ℕ → Prop := fun k ↦
    I.mem ((x * y) ^ k) ≤ (ifRadical R I).mem x ∧
      (ifRadical R I).nonMem x ≤ I.nonMem ((x * y) ^ k)
  let Q : ℕ → Prop := fun k ↦
    I.mem ((x * y) ^ k) ≤ (ifRadical R I).mem y ∧
      (ifRadical R I).nonMem y ≤ I.nonMem ((x * y) ^ k)
  have hPQ : ∀ k : ℕ, P k ∨ Q k := by
    intro k
    rcases hI.weakly_primary_cond (x ^ k) (y ^ k) with ⟨hm, hn⟩ | ⟨m, hm, hn⟩
    · left
      rw [← mul_pow] at hm hn
      refine ⟨?_, ?_⟩
      · rw [hm, ifRadical_self_mem_of_isIFIdeal hI.isIFIdeal]
        exact le_ciSup (bddAbove_mem_pow I x) k
      · rw [hn, ifRadical_self_nonMem_of_isIFIdeal hI.isIFIdeal]
        exact ciInf_le (bddBelow_nonMem_pow I x) k
    · right
      rw [← mul_pow, ← pow_mul] at hm hn
      refine ⟨?_, ?_⟩
      · rw [ifRadical_self_mem_of_isIFIdeal hI.isIFIdeal]
        exact hm.trans (le_ciSup (bddAbove_mem_pow I y) (k * m))
      · rw [ifRadical_self_nonMem_of_isIFIdeal hI.isIFIdeal]
        exact (ciInf_le (bddBelow_nonMem_pow I y) (k * m)).trans hn
  by_cases hP : ∀ K : ℕ, ∃ k ≥ K, P k
  · left
    refine ⟨le_antisymm ?_ (hRad.mem_le_mul_right x y),
      le_antisymm (hRad.nonMem_mul_le_left x y) ?_⟩
    · rw [ifRadical_self_mem_of_isIFIdeal hI.isIFIdeal (x * y)]
      refine ciSup_le fun n ↦ ?_
      obtain ⟨k, hnk, hPk⟩ := hP n
      exact (hI.isIFIdeal.mem_pow_mono (x * y) hnk).trans hPk.1
    · rw [ifRadical_self_nonMem_of_isIFIdeal hI.isIFIdeal (x * y)]
      refine le_ciInf fun n ↦ ?_
      obtain ⟨k, hnk, hPk⟩ := hP n
      exact hPk.2.trans (hI.isIFIdeal.nonMem_pow_anti (x * y) hnk)
  · right
    push Not at hP
    obtain ⟨K, hK⟩ := hP
    have hQ : ∀ k ≥ K, Q k := fun k hk ↦ (hPQ k).resolve_left (hK k hk)
    refine ⟨le_antisymm ?_ (hRad.mem_le_mul_left x y),
      le_antisymm (hRad.nonMem_mul_le_right x y) ?_⟩
    · rw [ifRadical_self_mem_of_isIFIdeal hI.isIFIdeal (x * y)]
      refine ciSup_le fun n ↦ ?_
      have hQn := hQ (max n K) (le_max_right n K)
      exact (hI.isIFIdeal.mem_pow_mono (x * y) (le_max_left n K)).trans hQn.1
    · rw [ifRadical_self_nonMem_of_isIFIdeal hI.isIFIdeal (x * y)]
      refine le_ciInf fun n ↦ ?_
      have hQn := hQ (max n K) (le_max_right n K)
      exact hQn.2.trans (hI.isIFIdeal.nonMem_pow_anti (x * y) (le_max_left n K))

/-- Every proper `(α, β)`-level cut of an intuitionistic fuzzy submodule of `R` that is an
intuitionistic fuzzy prime ideal is a prime ideal of `R`. -/
theorem isPrime_levelCutSubmodule_of_isIFPrimeIdeal
    {P : AIFS R} (hPsub : IsIFSubmodule R P) (hP : IsIFPrimeIdeal P)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hne : levelCutSubmodule R P hPsub hα hβ ≠ ⊤) :
    Ideal.IsPrime (levelCutSubmodule R P hPsub hα hβ) := by
  refine Ideal.isPrime_iff.mpr ⟨hne, fun {x y} hxy ↦ ?_⟩
  rw [mem_levelCutSubmodule] at hxy
  rcases hP.prime_cond x y with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · left
    rw [mem_levelCutSubmodule, ← hm, ← hn]
    exact hxy
  · right
    rw [mem_levelCutSubmodule, ← hm, ← hn]
    exact hxy

/-- For an intuitionistic fuzzy ideal `A` of `R` with the `sup` property, `A` is an intuitionistic
fuzzy weakly primary ideal if and only if it satisfies the radical-based primary condition. -/
theorem isIFWeaklyPrimaryIdeal_iff_radical_cond
    {A : AIFS R} (hA : IsIFIdeal A) (hsup : HasSupProperty A) :
    IsIFWeaklyPrimaryIdeal A ↔
      ∀ r m : R,
        (A.mem (r * m) = A.mem m ∧ A.nonMem (r * m) = A.nonMem m) ∨
        (A.mem (r * m) ≤ (ifRadical R A).mem r ∧
          (ifRadical R A).nonMem r ≤ A.nonMem (r * m)) := by
  constructor
  · intro hW r m
    rcases hW.weakly_primary_cond m r with ⟨hm, hn⟩ | ⟨n, hm, hn⟩
    · rw [mul_comm] at hm hn
      exact Or.inl ⟨hm, hn⟩
    · rw [mul_comm] at hm hn
      refine Or.inr ⟨?_, ?_⟩
      · rw [ifRadical_self_mem_of_isIFIdeal hA]
        exact hm.trans (le_ciSup (bddAbove_mem_pow A r) n)
      · rw [ifRadical_self_nonMem_of_isIFIdeal hA]
        exact (ciInf_le (bddBelow_nonMem_pow A r) n).trans hn
  · intro hcond
    rw [isIFWeaklyPrimaryIdeal_iff]
    refine ⟨hA, fun x y ↦ ?_⟩
    rcases hcond y x with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · rw [mul_comm] at hm hn
      exact Or.inl ⟨hm, hn⟩
    · rw [mul_comm] at hm hn
      let Y : Set R := Set.range fun n : ℕ ↦ y ^ n
      obtain ⟨_, ⟨n₀, rfl⟩, hsupM, hinfN⟩ := hasSupProperty_iff.mp hsup Y (Set.range_nonempty _)
      have hM : (ifRadical R A).mem y = A.mem (y ^ n₀) := by
        rw [ifRadical_self_mem_of_isIFIdeal hA]
        simpa only [Y, ← Set.range_comp, Function.comp_def, iSup] using hsupM
      have hN : (ifRadical R A).nonMem y = A.nonMem (y ^ n₀) := by
        rw [ifRadical_self_nonMem_of_isIFIdeal hA]
        simpa only [Y, ← Set.range_comp, Function.comp_def, iInf] using hinfN
      exact Or.inr ⟨n₀, hm.trans_eq hM, hN.symm.trans_le hn⟩

/-- An intuitionistic fuzzy submodule `A` of `R` with the `sup` property is an intuitionistic
fuzzy primary submodule if and only if `A` is an intuitionistic fuzzy weakly primary ideal of `R`.
-/
theorem isIFPrimarySubmodule_iff_isIFWeaklyPrimaryIdeal
    {A : AIFS R} (hA : IsIFSubmodule R A) (hsup : HasSupProperty A) :
    IsIFPrimarySubmodule R A ↔ IsIFWeaklyPrimaryIdeal A := by
  have hI : IsIFIdeal A := (isIFSubmodule_self_iff.mp hA).2.2
  rw [isIFPrimarySubmodule_iff, isIFWeaklyPrimaryIdeal_iff_radical_cond hI hsup]
  simp only [hA, true_and, smul_eq_mul]

end ColonAndRadical

section ModuleColonAndRadical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `A` is an intuitionistic fuzzy primary submodule of `M` with the `sup` property, then its
residual colon ideal `ifColon R A` is an intuitionistic fuzzy weakly primary ideal of `R`. -/
theorem isIFWeaklyPrimaryIdeal_ifColon
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) (hsup : HasSupProperty A) :
    IsIFWeaklyPrimaryIdeal (ifColon R A) := by
  have hC : IsIFIdeal (ifColon R A) := isIFIdeal_ifColon hA.isIFSubmodule
  rw [isIFWeaklyPrimaryIdeal_iff]
  refine ⟨hC, fun r₁ r₂ ↦ ?_⟩
  by_cases h :
      ∃ m₀ : M,
        A.mem (r₂ • (r₁ • m₀)) ≤ (ifRadical R A).mem r₂ ∧
        (ifRadical R A).nonMem r₂ ≤ A.nonMem (r₂ • (r₁ • m₀))
  · right
    obtain ⟨m₀, hm₀1, hm₀2⟩ := h
    have hsmul : (r₁ * r₂) • m₀ = r₂ • (r₁ • m₀) := by rw [mul_comm, mul_smul]
    rw [← hsmul] at hm₀1 hm₀2
    have hmem : (ifColon R A).mem (r₁ * r₂) ≤ (ifRadical R A).mem r₂ := by
      rw [ifColon_mem]
      exact (ciInf_le (bddBelow_mem_smul A (r₁ * r₂)) m₀).trans hm₀1
    have hnon : (ifRadical R A).nonMem r₂ ≤ (ifColon R A).nonMem (r₁ * r₂) := by
      rw [ifColon_nonMem]
      exact hm₀2.trans (le_ciSup (bddAbove_nonMem_smul A (r₁ * r₂)) m₀)
    let S : ℕ → Set M := fun n ↦ Set.range fun m : M ↦ r₂ ^ n • m
    have hS : ∀ n, (S n).Nonempty := fun n ↦ Set.range_nonempty _
    obtain ⟨n₂, hn₂⟩ := hsup.exists_iSup_sInf_eq S hS
    obtain ⟨n₁, hn₁⟩ := hsup.exists_iInf_sSup_eq S hS
    have hM : (ifRadical R A).mem r₂ = (ifColon R A).mem (r₂ ^ n₂) := by
      rw [ifRadical_mem, ifColon_mem]
      simpa only [S, ← Set.range_comp, Function.comp_def, iInf] using hn₂
    have hN : (ifRadical R A).nonMem r₂ = (ifColon R A).nonMem (r₂ ^ n₁) := by
      rw [ifRadical_nonMem, ifColon_nonMem]
      simpa only [S, ← Set.range_comp, Function.comp_def, iSup] using hn₁
    refine ⟨n₁ + n₂, ?_, ?_⟩
    · exact (hmem.trans_eq hM).trans (hC.mem_pow_mono r₂ (Nat.le_add_left n₂ n₁))
    · exact (hC.nonMem_pow_anti r₂ (Nat.le_add_right n₁ n₂)).trans (hN.symm.trans_le hnon)
  · left
    push Not at h
    have hall : ∀ m : M,
        A.mem ((r₁ * r₂) • m) = A.mem (r₁ • m) ∧
        A.nonMem ((r₁ * r₂) • m) = A.nonMem (r₁ • m) := by
      intro m
      have hsmul : (r₁ * r₂) • m = r₂ • (r₁ • m) := by rw [mul_comm, mul_smul]
      rw [hsmul]
      rcases hA.primary_cond r₂ (r₁ • m) with h1 | h2
      · exact h1
      · exact False.elim (lt_irrefl _ ((h m h2.1).trans_le h2.2))
    constructor
    · simp only [ifColon_mem]
      congr 1 with m
      exact (hall m).1
    · simp only [ifColon_nonMem]
      congr 1 with m
      exact (hall m).2

/-- The intuitionistic fuzzy radical `ifRadical R A` of any intuitionistic fuzzy primary submodule
`A` of `M` is an intuitionistic fuzzy prime ideal of `R` (without requiring the `sup` property).
-/
theorem isIFPrimeIdeal_ifRadical {A : AIFS M} (hA : IsIFPrimarySubmodule R A) :
    IsIFPrimeIdeal (ifRadical R A) := by
  have hRad : IsIFIdeal (ifRadical R A) := isIFIdeal_ifRadical hA.isIFSubmodule
  have hC : IsIFIdeal (ifColon R A) := isIFIdeal_ifColon hA.isIFSubmodule
  rw [isIFPrimeIdeal_iff]
  refine ⟨hRad, fun x y ↦ ?_⟩
  let L : ℕ → Prop := fun k ↦
    (ifColon R A).mem ((x * y) ^ k) ≤ (ifRadical R A).mem x ∧
      (ifRadical R A).nonMem x ≤ (ifColon R A).nonMem ((x * y) ^ k)
  let R' : ℕ → Prop := fun k ↦
    (ifColon R A).mem ((x * y) ^ k) ≤ (ifRadical R A).mem y ∧
      (ifRadical R A).nonMem y ≤ (ifColon R A).nonMem ((x * y) ^ k)
  have hLR : ∀ k : ℕ, 1 ≤ k → L k ∨ R' k := by
    intro k hk
    by_cases h :
        ∃ m₀ : M,
          A.mem (y ^ k • (x ^ k • m₀)) ≤ (ifRadical R A).mem (y ^ k) ∧
          (ifRadical R A).nonMem (y ^ k) ≤ A.nonMem (y ^ k • (x ^ k • m₀))
    · right
      obtain ⟨m₀, hm₀1, hm₀2⟩ := h
      have hpow := ifRadical_pow_of_pos hA.isIFSubmodule y hk
      have hsmul : (x * y) ^ k • m₀ = y ^ k • (x ^ k • m₀) := by
        rw [mul_pow, mul_comm, mul_smul]
      rw [hpow.1, ← hsmul] at hm₀1
      rw [hpow.2, ← hsmul] at hm₀2
      refine ⟨?_, ?_⟩
      · rw [ifColon_mem]
        exact (ciInf_le (bddBelow_mem_smul A ((x * y) ^ k)) m₀).trans hm₀1
      · rw [ifColon_nonMem]
        exact hm₀2.trans (le_ciSup (bddAbove_nonMem_smul A ((x * y) ^ k)) m₀)
    · left
      push Not at h
      have hall : ∀ m : M,
          A.mem ((x * y) ^ k • m) = A.mem (x ^ k • m) ∧
          A.nonMem ((x * y) ^ k • m) = A.nonMem (x ^ k • m) := by
        intro m
        have hsmul : (x * y) ^ k • m = y ^ k • (x ^ k • m) := by
          rw [mul_pow, mul_comm, mul_smul]
        rw [hsmul]
        rcases hA.primary_cond (y ^ k) (x ^ k • m) with h1 | h2
        · exact h1
        · exact False.elim (lt_irrefl _ ((h m h2.1).trans_le h2.2))
      refine ⟨?_, ?_⟩
      · rw [ifColon_mem, ifRadical_mem]
        have heq : (⨅ m : M, A.mem ((x * y) ^ k • m)) = ⨅ m : M, A.mem (x ^ k • m) := by
          congr 1 with m
          exact (hall m).1
        rw [heq]
        exact le_ciSup (bddAbove_iInf_mem_pow A x) k
      · rw [ifColon_nonMem, ifRadical_nonMem]
        have heq : (⨆ m : M, A.nonMem ((x * y) ^ k • m)) = ⨆ m : M, A.nonMem (x ^ k • m) := by
          congr 1 with m
          exact (hall m).2
        rw [heq]
        exact ciInf_le (bddBelow_iSup_nonMem_pow A x) k
  by_cases hL : ∀ K : ℕ, ∃ k ≥ max K 1, L k
  · left
    refine ⟨le_antisymm ?_ (hRad.mem_le_mul_right x y),
      le_antisymm (hRad.nonMem_mul_le_left x y) ?_⟩
    · rw [ifRadical_mem A (x * y)]
      refine ciSup_le fun n ↦ ?_
      obtain ⟨k, hk, hLk⟩ := hL n
      have hnk : n ≤ k := (le_max_left n 1).trans hk
      simpa only [ifColon_mem] using (hC.mem_pow_mono (x * y) hnk).trans hLk.1
    · rw [ifRadical_nonMem A (x * y)]
      refine le_ciInf fun n ↦ ?_
      obtain ⟨k, hk, hLk⟩ := hL n
      have hnk : n ≤ k := (le_max_left n 1).trans hk
      simpa only [ifColon_nonMem] using hLk.2.trans (hC.nonMem_pow_anti (x * y) hnk)
  · right
    push Not at hL
    obtain ⟨K, hK⟩ := hL
    have hR : ∀ k ≥ max K 1, R' k := fun k hk ↦
      (hLR k ((le_max_right K 1).trans hk)).resolve_left (hK k hk)
    refine ⟨le_antisymm ?_ (hRad.mem_le_mul_left x y),
      le_antisymm (hRad.nonMem_mul_le_right x y) ?_⟩
    · rw [ifRadical_mem A (x * y)]
      refine ciSup_le fun n ↦ ?_
      have hRk := hR (max n (max K 1)) (le_max_right n (max K 1))
      simpa only [ifColon_mem] using
        (hC.mem_pow_mono (x * y) (le_max_left n (max K 1))).trans hRk.1
    · rw [ifRadical_nonMem A (x * y)]
      refine le_ciInf fun n ↦ ?_
      have hRk := hR (max n (max K 1)) (le_max_right n (max K 1))
      simpa only [ifColon_nonMem] using
        hRk.2.trans (hC.nonMem_pow_anti (x * y) (le_max_left n (max K 1)))

/-- If an intuitionistic fuzzy subset `A` of `M` is not constantly `(1, 0)`, then its
intuitionistic fuzzy radical `ifRadical R A` is not constantly `(1, 0)`. -/
theorem ifRadical_ne_top_of_ne_top {A : AIFS M} (hA : A ≠ ⊤) :
    ifRadical R A ≠ ⊤ := by
  intro htop
  apply hA
  ext m
  · have h1 : (ifRadical R A).mem 1 = 1 := by rw [htop, AIFS.top_mem]
    simp only [ifRadical_mem, one_pow, one_smul, ciSup_const] at h1
    have hbdd : BddBelow (Set.range A.mem) := ⟨0, by rintro _ ⟨x, rfl⟩; exact A.mem_nonneg x⟩
    have hle : 1 ≤ A.mem m := h1.symm.trans_le (ciInf_le hbdd m)
    rw [AIFS.top_mem]
    exact le_antisymm (A.mem_le_one m) hle
  · have h1 : (ifRadical R A).nonMem 1 = 0 := by rw [htop, AIFS.top_nonMem]
    simp only [ifRadical_nonMem, one_pow, one_smul, ciInf_const] at h1
    have hbdd : BddAbove (Set.range A.nonMem) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact A.nonMem_le_one x⟩
    have hle : A.nonMem m ≤ 0 := (le_ciSup hbdd m).trans_eq h1
    rw [AIFS.top_nonMem]
    exact le_antisymm hle (A.nonMem_nonneg m)

end ModuleColonAndRadical

/-! ### Homomorphic images and inverse images of intuitionistic fuzzy primary submodules -/

section HomomorphicImagesAndPreimages

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- If `f : M →ₗ[R] N` is a surjective `R`-linear map and `A` is an intuitionistic fuzzy primary
submodule of `M` that is constant on `LinearMap.ker f`, then `ifImage f A` is an intuitionistic
fuzzy primary submodule of `N`. -/
theorem isIFPrimarySubmodule_ifImage (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {A : AIFS M} (hA : IsIFPrimarySubmodule R A) (hconst : IsConstOnKer f A) :
    IsIFPrimarySubmodule R (ifImage f A) := by
  rw [isIFPrimarySubmodule_iff]
  refine ⟨isIFSubmodule_ifImage f hA.isIFSubmodule, fun r m' ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hf m'
  have h1 := hconst.ifImage_apply hA.isIFSubmodule m
  have h2 := hconst.ifImage_apply hA.isIFSubmodule (r • m)
  rw [map_smul] at h2
  rcases hA.primary_cond r m with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · exact Or.inl ⟨h2.1.trans (hm.trans h1.1.symm), h2.2.trans (hn.trans h1.2.symm)⟩
  · have hrad := (AIFS.le_iff.mp (ifRadical_le_ifRadical_ifImage f hf hA.isIFSubmodule)) r
    exact Or.inr ⟨h2.1.le.trans (hm.trans hrad.1), (hrad.2.trans hn).trans h2.2.symm.le⟩

/-- If `f : M →ₗ[R] N` is an `R`-linear map and `B` is an intuitionistic fuzzy primary submodule
of `N`, then `ifPreimage f B` is an intuitionistic fuzzy primary submodule of `M`. -/
theorem isIFPrimarySubmodule_ifPreimage (f : M →ₗ[R] N) {B : AIFS N}
    (hB : IsIFPrimarySubmodule R B) :
    IsIFPrimarySubmodule R (ifPreimage f B) := by
  rw [isIFPrimarySubmodule_iff]
  refine ⟨isIFSubmodule_ifPreimage f hB.isIFSubmodule, fun r m ↦ ?_⟩
  simp only [ifPreimage_mem, ifPreimage_nonMem, map_smul]
  rcases hB.primary_cond r (f m) with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · exact Or.inl ⟨hm, hn⟩
  · have hrad := (AIFS.le_iff.mp (ifRadical_le_ifRadical_ifPreimage f hB.isIFSubmodule)) r
    exact Or.inr ⟨hm.trans hrad.1, hrad.2.trans hn⟩

end HomomorphicImagesAndPreimages

end Papers.arxiv_2207_09772

end
