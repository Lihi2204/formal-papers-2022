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

public import Papers.arxiv_2207_09772.LevelCutsAndMaps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Intuitionistic Fuzzy Radicals, Residual Colon Ideals, Level Cuts, and Homomorphisms

This module establishes the structural, lattice-theoretic, level-cut, and functorial properties
of the intuitionistic fuzzy radical `ifRadical R A` and the residual colon ideal `ifColon R A`
of an intuitionistic fuzzy submodule `A` of an `R`-module `M`, all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2207_09772.isIFIdeal_ifRadical`,
  `Papers.arxiv_2207_09772.isIFSubmodule_ifRadical`,
  `Papers.arxiv_2207_09772.ifRadical_ifRadical`,
  `Papers.arxiv_2207_09772.ifRadical_mono`,
  `Papers.arxiv_2207_09772.ifRadical_inf`,
  `Papers.arxiv_2207_09772.ifRadical_ifAdd_ifRadical_le`,
  `Papers.arxiv_2207_09772.ifRadical_pow_of_pos`,
  `Papers.arxiv_2207_09772.ifRadical_charAIFS`.
- `Papers.arxiv_2207_09772.levelCutSet_ifRadical`,
  `Papers.arxiv_2207_09772.levelCutSet_ifRadical_of_isFiniteValued`,
  `Papers.arxiv_2207_09772.strictLevelCutSet_ifRadical_subset`.
- `Papers.arxiv_2207_09772.isIFIdeal_ifColon`,
  `Papers.arxiv_2207_09772.isIFSubmodule_ifColon`,
  `Papers.arxiv_2207_09772.ifRadical_ifColon`,
  `Papers.arxiv_2207_09772.levelCutSet_ifColon`,
  `Papers.arxiv_2207_09772.ifColon_ifColon`,
  `Papers.arxiv_2207_09772.ifColon_mono`,
  `Papers.arxiv_2207_09772.ifColon_inf`,
  `Papers.arxiv_2207_09772.ifAdd_ifColon_le`.
- `Papers.arxiv_2207_09772.ifColon_le_ifColon_ifImage`,
  `Papers.arxiv_2207_09772.ifColon_ifImage_of_isConstOnKer`,
  `Papers.arxiv_2207_09772.ifColon_le_ifColon_ifPreimage`,
  `Papers.arxiv_2207_09772.ifColon_ifPreimage_of_surjective`,
  `Papers.arxiv_2207_09772.ifRadical_le_ifRadical_ifImage`,
  `Papers.arxiv_2207_09772.ifRadical_ifImage_of_isConstOnKer`,
  `Papers.arxiv_2207_09772.ifRadical_le_ifRadical_ifPreimage`,
  `Papers.arxiv_2207_09772.ifRadical_ifPreimage_of_surjective`.

## Source correspondence

All anchors refer to `arXiv:2207.09772v1`
(`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

- Proposition 2.5 (, L172-246): `isIFIdeal_ifRadical`, `isIFSubmodule_ifRadical`.
- Proposition 2.6 (L248-292): `ifRadical_ifRadical`, `ifRadical_mono`, `ifRadical_inf`,
  `ifRadical_ifAdd_ifRadical_le`.
- Proposition 2.8 (, L307-316): `ifRadical_charAIFS`.
- Proposition 2.11 (, L322-342) and finite-valued variant (L601):
  `levelCutSet_ifRadical`, `levelCutSet_ifRadical_of_isFiniteValued`.
- Strict level-cut remark (L343, forward inclusion): `strictLevelCutSet_ifRadical_subset`.
- Proposition 3.2 (L353-370): `isIFIdeal_ifColon`, `isIFSubmodule_ifColon`.
- Remark 1 (, L371-381): `ifRadical_ifColon`.
- Proposition 3.3 (L382-400): `levelCutSet_ifColon`.
- Theorem 3.5 (, L419-452): `ifColon_le_ifColon_ifImage`,
  `ifColon_ifImage_of_isConstOnKer`.
- Theorem 3.6 (, L453-469): `ifColon_le_ifColon_ifPreimage`,
  `ifColon_ifPreimage_of_surjective`.
- Proposition 3.7 (L470-507): `ifColon_ifColon`, `ifColon_mono`, `ifColon_inf`,
  `ifAdd_ifColon_le`.
- Proposition 3.20 (L815-821): `ifRadical_le_ifRadical_ifImage`,
  `ifRadical_ifImage_of_isConstOnKer`.
- Proposition 3.21 (L822-827): `ifRadical_le_ifRadical_ifPreimage`,
  `ifRadical_ifPreimage_of_surjective`.

## Formalization Notes

See `README.md#formalization-notes` for the strict level-cut remark at L343 (the forward
inclusion `strictLevelCutSet_ifRadical_subset` holds unconditionally, whereas the reverse
inclusion can fail on infinite modules).
-/

public section

namespace Papers.arxiv_2207_09772

open IntuitionisticFuzzy

/-! ### Private boundedness and monotonicity helpers -/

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

private lemma iInf_mem_pow_mono {A : AIFS M} (hA : IsIFSubmodule R A) (r : R)
    {k n : ℕ} (hkn : k ≤ n) :
    (⨅ m : M, A.mem (r ^ k • m)) ≤ ⨅ m : M, A.mem (r ^ n • m) :=
  le_ciInf fun m ↦
    (ciInf_le (bddBelow_mem_smul A (r ^ k)) m).trans (hA.mem_pow_smul_mono r m hkn)

private lemma iSup_nonMem_pow_anti {A : AIFS M} (hA : IsIFSubmodule R A) (r : R)
    {k n : ℕ} (hkn : k ≤ n) :
    (⨆ m : M, A.nonMem (r ^ n • m)) ≤ ⨆ m : M, A.nonMem (r ^ k • m) :=
  ciSup_le fun m ↦
    (hA.nonMem_pow_smul_anti r m hkn).trans (le_ciSup (bddAbove_nonMem_smul A (r ^ k)) m)

private lemma mem_neg_pow_smul {A : AIFS M} (hA : IsIFSubmodule R A) (r : R) (n : ℕ) (m : M) :
    A.mem ((-r) ^ n • m) = A.mem (r ^ n • m) := by
  have h1 : (-r) ^ n • m = (-1 : R) ^ n • (r ^ n • m) := by
    rw [← mul_smul, ← mul_pow, neg_one_mul]
  have h2 : r ^ n • m = (-1 : R) ^ n • ((-r) ^ n • m) := by
    rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg]
  apply le_antisymm
  · rw [h2]; exact hA.mem_smul ((-1 : R) ^ n) _
  · rw [h1]; exact hA.mem_smul ((-1 : R) ^ n) _

private lemma nonMem_neg_pow_smul {A : AIFS M} (hA : IsIFSubmodule R A) (r : R) (n : ℕ) (m : M) :
    A.nonMem ((-r) ^ n • m) = A.nonMem (r ^ n • m) := by
  have h1 : (-r) ^ n • m = (-1 : R) ^ n • (r ^ n • m) := by
    rw [← mul_smul, ← mul_pow, neg_one_mul]
  have h2 : r ^ n • m = (-1 : R) ^ n • ((-r) ^ n • m) := by
    rw [← mul_smul, ← mul_pow, neg_one_mul, neg_neg]
  apply le_antisymm
  · rw [h1]; exact hA.nonMem_smul ((-1 : R) ^ n) _
  · rw [h2]; exact hA.nonMem_smul ((-1 : R) ^ n) _

private lemma ifRadical_mem_neg {A : AIFS M} (hA : IsIFSubmodule R A) (r : R) :
    (ifRadical R A).mem (-r) = (ifRadical R A).mem r := by
  simp only [ifRadical_mem, mem_neg_pow_smul hA]

private lemma ifRadical_nonMem_neg {A : AIFS M} (hA : IsIFSubmodule R A) (r : R) :
    (ifRadical R A).nonMem (-r) = (ifRadical R A).nonMem r := by
  simp only [ifRadical_nonMem, nonMem_neg_pow_smul hA]

private lemma inf_iInf_mem_pow_le_add {A : AIFS M} (hA : IsIFSubmodule R A)
    (r₁ r₂ : R) (n₁ n₂ : ℕ) :
    (⨅ m : M, A.mem (r₁ ^ n₁ • m)) ⊓ (⨅ m : M, A.mem (r₂ ^ n₂ • m)) ≤
      ⨅ m : M, A.mem ((r₁ + r₂) ^ (n₁ + n₂) • m) := by
  set c : ℝ := (⨅ m : M, A.mem (r₁ ^ n₁ • m)) ⊓ (⨅ m : M, A.mem (r₂ ^ n₂ • m))
  have hc1 : c ≤ 1 :=
    inf_le_left.trans ((ciInf_le (bddBelow_mem_smul A (r₁ ^ n₁)) 0).trans (A.mem_le_one _))
  refine le_ciInf fun m ↦ ?_
  rw [add_pow, Finset.sum_smul]
  refine hA.le_mem_sum (Finset.range (n₁ + n₂ + 1)) _ hc1 fun k _ ↦ ?_
  by_cases hkn : n₁ ≤ k
  · have hterm :
        (r₁ ^ k * r₂ ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) • m =
          (r₂ ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) • (r₁ ^ k • m) := by
      rw [← mul_smul]; congr 1; ring
    rw [hterm]
    exact (inf_le_left.trans ((ciInf_le (bddBelow_mem_smul A (r₁ ^ n₁)) m).trans
      (hA.mem_pow_smul_mono r₁ m hkn))).trans (hA.mem_smul _ _)
  · have hk2 : n₂ ≤ n₁ + n₂ - k := by omega
    have hterm :
        (r₁ ^ k * r₂ ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) • m =
          (r₁ ^ k * ((n₁ + n₂).choose k : R)) • (r₂ ^ (n₁ + n₂ - k) • m) := by
      rw [← mul_smul]; congr 1; ring
    rw [hterm]
    exact (inf_le_right.trans ((ciInf_le (bddBelow_mem_smul A (r₂ ^ n₂)) m).trans
      (hA.mem_pow_smul_mono r₂ m hk2))).trans (hA.mem_smul _ _)

private lemma iSup_nonMem_pow_add_le_sup {A : AIFS M} (hA : IsIFSubmodule R A)
    (r₁ r₂ : R) (n₁ n₂ : ℕ) :
    (⨆ m : M, A.nonMem ((r₁ + r₂) ^ (n₁ + n₂) • m)) ≤
      (⨆ m : M, A.nonMem (r₁ ^ n₁ • m)) ⊔ (⨆ m : M, A.nonMem (r₂ ^ n₂ • m)) := by
  set c : ℝ := (⨆ m : M, A.nonMem (r₁ ^ n₁ • m)) ⊔ (⨆ m : M, A.nonMem (r₂ ^ n₂ • m))
  have hc0 : 0 ≤ c :=
    ((A.nonMem_nonneg _).trans (le_ciSup (bddAbove_nonMem_smul A (r₁ ^ n₁)) 0)).trans le_sup_left
  refine ciSup_le fun m ↦ ?_
  rw [add_pow, Finset.sum_smul]
  refine hA.nonMem_sum_le (Finset.range (n₁ + n₂ + 1)) _ hc0 fun k _ ↦ ?_
  by_cases hkn : n₁ ≤ k
  · have hterm :
        (r₁ ^ k * r₂ ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) • m =
          (r₂ ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) • (r₁ ^ k • m) := by
      rw [← mul_smul]; congr 1; ring
    rw [hterm]
    exact (hA.nonMem_smul _ _).trans
      (((hA.nonMem_pow_smul_anti r₁ m hkn).trans
        (le_ciSup (bddAbove_nonMem_smul A (r₁ ^ n₁)) m)).trans le_sup_left)
  · have hk2 : n₂ ≤ n₁ + n₂ - k := by omega
    have hterm :
        (r₁ ^ k * r₂ ^ (n₁ + n₂ - k) * ((n₁ + n₂).choose k : R)) • m =
          (r₁ ^ k * ((n₁ + n₂).choose k : R)) • (r₂ ^ (n₁ + n₂ - k) • m) := by
      rw [← mul_smul]; congr 1; ring
    rw [hterm]
    exact (hA.nonMem_smul _ _).trans
      (((hA.nonMem_pow_smul_anti r₂ m hk2).trans
        (le_ciSup (bddAbove_nonMem_smul A (r₂ ^ n₂)) m)).trans le_sup_right)

private lemma ifRadical_mem_add {A : AIFS M} (hA : IsIFSubmodule R A) (r₁ r₂ : R) :
    (ifRadical R A).mem r₁ ⊓ (ifRadical R A).mem r₂ ≤ (ifRadical R A).mem (r₁ + r₂) := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  rw [lt_inf_iff, ifRadical_mem, ifRadical_mem] at ht
  obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup ht.1
  obtain ⟨n₂, hn₂⟩ := exists_lt_of_lt_ciSup ht.2
  rw [ifRadical_mem]
  exact ((le_inf hn₁.le hn₂.le).trans (inf_iInf_mem_pow_le_add hA r₁ r₂ n₁ n₂)).trans
    (le_ciSup (bddAbove_iInf_mem_pow A (r₁ + r₂)) (n₁ + n₂))

private lemma ifRadical_nonMem_add {A : AIFS M} (hA : IsIFSubmodule R A) (r₁ r₂ : R) :
    (ifRadical R A).nonMem (r₁ + r₂) ≤
      (ifRadical R A).nonMem r₁ ⊔ (ifRadical R A).nonMem r₂ := by
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  rw [sup_lt_iff, ifRadical_nonMem, ifRadical_nonMem] at ht
  obtain ⟨n₁, hn₁⟩ := exists_lt_of_ciInf_lt ht.1
  obtain ⟨n₂, hn₂⟩ := exists_lt_of_ciInf_lt ht.2
  rw [ifRadical_nonMem]
  exact (ciInf_le (bddBelow_iSup_nonMem_pow A (r₁ + r₂)) (n₁ + n₂)).trans
    ((iSup_nonMem_pow_add_le_sup hA r₁ r₂ n₁ n₂).trans (sup_le hn₁.le hn₂.le))

private lemma ifRadical_mem_le_mul_right {A : AIFS M} (hA : IsIFSubmodule R A) (r₁ r₂ : R) :
    (ifRadical R A).mem r₁ ≤ (ifRadical R A).mem (r₁ * r₂) := by
  rw [ifRadical_mem, ifRadical_mem]
  refine ciSup_le fun n ↦ ?_
  refine (le_ciInf fun m ↦ ?_).trans (le_ciSup (bddAbove_iInf_mem_pow A (r₁ * r₂)) n)
  rw [mul_pow, mul_comm, mul_smul]
  exact (ciInf_le (bddBelow_mem_smul A (r₁ ^ n)) m).trans (hA.mem_smul (r₂ ^ n) _)

private lemma ifRadical_nonMem_mul_le_left {A : AIFS M} (hA : IsIFSubmodule R A) (r₁ r₂ : R) :
    (ifRadical R A).nonMem (r₁ * r₂) ≤ (ifRadical R A).nonMem r₁ := by
  rw [ifRadical_nonMem, ifRadical_nonMem]
  refine le_ciInf fun n ↦ ?_
  refine (ciInf_le (bddBelow_iSup_nonMem_pow A (r₁ * r₂)) n).trans (ciSup_le fun m ↦ ?_)
  rw [mul_pow, mul_comm, mul_smul]
  exact (hA.nonMem_smul (r₂ ^ n) _).trans (le_ciSup (bddAbove_nonMem_smul A (r₁ ^ n)) m)

end Helpers

/-! ### Ideal, lattice, characteristic, and level-cut properties of `ifRadical` -/

section RadicalProperties

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The intuitionistic fuzzy radical `ifRadical R A` of an intuitionistic fuzzy submodule `A` of
an `R`-module `M` is an intuitionistic fuzzy ideal of `R`. -/
theorem isIFIdeal_ifRadical {A : AIFS M} (hA : IsIFSubmodule R A) :
    IsIFIdeal (ifRadical R A) := by
  rw [isIFIdeal_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    rw [sub_eq_add_neg, ← ifRadical_mem_neg hA y]
    exact ifRadical_mem_add hA x (-y)
  · intro x y
    rw [sub_eq_add_neg, ← ifRadical_nonMem_neg hA y]
    exact ifRadical_nonMem_add hA x (-y)
  · intro x y
    refine sup_le (ifRadical_mem_le_mul_right hA x y) ?_
    rw [mul_comm]
    exact ifRadical_mem_le_mul_right hA y x
  · intro x y
    refine le_inf (ifRadical_nonMem_mul_le_left hA x y) ?_
    rw [mul_comm]
    exact ifRadical_nonMem_mul_le_left hA y x

/-- The intuitionistic fuzzy radical `ifRadical R A` of an intuitionistic fuzzy submodule `A` of
an `R`-module `M` is an intuitionistic fuzzy submodule of `R`. -/
theorem isIFSubmodule_ifRadical {A : AIFS M} (hA : IsIFSubmodule R A) :
    IsIFSubmodule R (ifRadical R A) := by
  rw [isIFSubmodule_self_iff]
  refine ⟨?_, ?_, isIFIdeal_ifRadical hA⟩
  · apply le_antisymm ((ifRadical R A).mem_le_one 0)
    rw [ifRadical_mem]
    refine (le_ciInf fun m ↦ ?_).trans (le_ciSup (bddAbove_iInf_mem_pow A 0) 1)
    simp [hA.mem_zero]
  · apply le_antisymm _ ((ifRadical R A).nonMem_nonneg 0)
    rw [ifRadical_nonMem]
    refine (ciInf_le (bddBelow_iSup_nonMem_pow A 0) 1).trans (ciSup_le fun m ↦ ?_)
    simp [hA.nonMem_zero]

/-- The intuitionistic fuzzy radical is idempotent on intuitionistic fuzzy submodules:
`ifRadical R (ifRadical R A) = ifRadical R A`. -/
theorem ifRadical_ifRadical {A : AIFS M} (hA : IsIFSubmodule R A) :
    ifRadical R (ifRadical R A) = ifRadical R A := by
  have hI : IsIFIdeal (ifRadical R A) := isIFIdeal_ifRadical hA
  ext r
  · rw [ifRadical_self_mem_of_isIFIdeal hI r]
    apply le_antisymm
    · refine ciSup_le fun n ↦ ?_
      rw [ifRadical_mem, ifRadical_mem]
      refine ciSup_le fun k ↦ ?_
      simp only [← pow_mul]
      exact le_ciSup (bddAbove_iInf_mem_pow A r) (n * k)
    · have hbdd : BddAbove (Set.range fun n : ℕ ↦ (ifRadical R A).mem (r ^ n)) :=
        ⟨1, by rintro _ ⟨n, rfl⟩; exact (ifRadical R A).mem_le_one _⟩
      simpa using le_ciSup hbdd 1
  · rw [ifRadical_self_nonMem_of_isIFIdeal hI r]
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fun n : ℕ ↦ (ifRadical R A).nonMem (r ^ n)) :=
        ⟨0, by rintro _ ⟨n, rfl⟩; exact (ifRadical R A).nonMem_nonneg _⟩
      simpa using ciInf_le hbdd 1
    · refine le_ciInf fun n ↦ ?_
      rw [ifRadical_nonMem, ifRadical_nonMem]
      refine le_ciInf fun k ↦ ?_
      simp only [← pow_mul]
      exact ciInf_le (bddBelow_iSup_nonMem_pow A r) (n * k)

/-- The intuitionistic fuzzy radical is monotone: `A ≤ B` implies
`ifRadical R A ≤ ifRadical R B`. -/
theorem ifRadical_mono {A B : AIFS M} (hAB : A ≤ B) :
    ifRadical R A ≤ ifRadical R B := by
  rw [AIFS.le_iff] at hAB ⊢
  intro r
  constructor
  · rw [ifRadical_mem, ifRadical_mem]
    refine ciSup_le fun n ↦ ?_
    exact (le_ciInf fun m ↦ (ciInf_le (bddBelow_mem_smul A (r ^ n)) m).trans (hAB _).1).trans
      (le_ciSup (bddAbove_iInf_mem_pow B r) n)
  · rw [ifRadical_nonMem, ifRadical_nonMem]
    refine le_ciInf fun n ↦ ?_
    exact (ciInf_le (bddBelow_iSup_nonMem_pow B r) n).trans
      (ciSup_le fun m ↦ (hAB _).2.trans (le_ciSup (bddAbove_nonMem_smul A (r ^ n)) m))

/-- The intuitionistic fuzzy radical preserves finite intersections of intuitionistic fuzzy
submodules: `ifRadical R (A ⊓ B) = ifRadical R A ⊓ ifRadical R B`. -/
theorem ifRadical_inf {A B : AIFS M} (hA : IsIFSubmodule R A) (hB : IsIFSubmodule R B) :
    ifRadical R (A ⊓ B) = ifRadical R A ⊓ ifRadical R B := by
  apply le_antisymm (le_inf (ifRadical_mono inf_le_left) (ifRadical_mono inf_le_right))
  rw [AIFS.le_iff]
  intro r
  constructor
  · simp only [AIFS.inf_mem]
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    rw [lt_inf_iff, ifRadical_mem, ifRadical_mem] at ht
    obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup ht.1
    obtain ⟨n₂, hn₂⟩ := exists_lt_of_lt_ciSup ht.2
    let n : ℕ := max n₁ n₂
    have h1 : t ≤ ⨅ m : M, A.mem (r ^ n • m) :=
      hn₁.le.trans (iInf_mem_pow_mono hA r (le_max_left n₁ n₂))
    have h2 : t ≤ ⨅ m : M, B.mem (r ^ n • m) :=
      hn₂.le.trans (iInf_mem_pow_mono hB r (le_max_right n₁ n₂))
    rw [ifRadical_mem]
    refine (le_ciInf fun m ↦ ?_).trans (le_ciSup (bddAbove_iInf_mem_pow (A ⊓ B) r) n)
    rw [AIFS.inf_mem]
    exact le_inf (h1.trans (ciInf_le (bddBelow_mem_smul A (r ^ n)) m))
      (h2.trans (ciInf_le (bddBelow_mem_smul B (r ^ n)) m))
  · simp only [AIFS.inf_nonMem]
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    rw [sup_lt_iff, ifRadical_nonMem, ifRadical_nonMem] at ht
    obtain ⟨n₁, hn₁⟩ := exists_lt_of_ciInf_lt ht.1
    obtain ⟨n₂, hn₂⟩ := exists_lt_of_ciInf_lt ht.2
    let n : ℕ := max n₁ n₂
    have h1 : (⨆ m : M, A.nonMem (r ^ n • m)) ≤ t :=
      (iSup_nonMem_pow_anti hA r (le_max_left n₁ n₂)).trans hn₁.le
    have h2 : (⨆ m : M, B.nonMem (r ^ n • m)) ≤ t :=
      (iSup_nonMem_pow_anti hB r (le_max_right n₁ n₂)).trans hn₂.le
    rw [ifRadical_nonMem]
    refine (ciInf_le (bddBelow_iSup_nonMem_pow (A ⊓ B) r) n).trans (ciSup_le fun m ↦ ?_)
    rw [AIFS.inf_nonMem]
    exact sup_le ((le_ciSup (bddAbove_nonMem_smul A (r ^ n)) m).trans h1)
      ((le_ciSup (bddAbove_nonMem_smul B (r ^ n)) m).trans h2)

/-- For intuitionistic fuzzy submodules `A` and `B`,
`ifRadical R (ifAdd (ifRadical R A) (ifRadical R B)) ≤ ifRadical R (ifAdd A B)`. -/
theorem ifRadical_ifAdd_ifRadical_le {A B : AIFS M}
    (hA : IsIFSubmodule R A) (hB : IsIFSubmodule R B) :
    ifRadical R (ifAdd (ifRadical R A) (ifRadical R B)) ≤ ifRadical R (ifAdd A B) := by
  have hAB : IsIFSubmodule R (ifAdd A B) := isIFSubmodule_ifAdd hA hB
  have hrA : ifRadical R A ≤ ifRadical R (ifAdd A B) :=
    ifRadical_mono (le_ifAdd_left hB.mem_zero hB.nonMem_zero)
  have hrB : ifRadical R B ≤ ifRadical R (ifAdd A B) :=
    ifRadical_mono (le_ifAdd_right hA.mem_zero hA.nonMem_zero)
  have hsum : ifAdd (ifRadical R A) (ifRadical R B) ≤ ifRadical R (ifAdd A B) :=
    ifAdd_le_of_isIFIdeal hrA hrB (isIFIdeal_ifRadical hAB)
  exact (ifRadical_mono hsum).trans_eq (ifRadical_ifRadical hAB)

/-- For any positive natural exponent `k` and any intuitionistic fuzzy submodule `A`, the
intuitionistic fuzzy radical assigns `r ^ k` the same grades as `r`. -/
theorem ifRadical_pow_of_pos {A : AIFS M} (hA : IsIFSubmodule R A) (r : R)
    {k : ℕ} (hk : 0 < k) :
    (ifRadical R A).mem (r ^ k) = (ifRadical R A).mem r ∧
    (ifRadical R A).nonMem (r ^ k) = (ifRadical R A).nonMem r := by
  constructor
  · apply le_antisymm
    · rw [ifRadical_mem, ifRadical_mem]
      refine ciSup_le fun n ↦ ?_
      simp only [← pow_mul]
      exact le_ciSup (bddAbove_iInf_mem_pow A r) (k * n)
    · rw [ifRadical_mem, ifRadical_mem]
      refine ciSup_le fun n ↦ ?_
      have hle : n ≤ k * n := Nat.le_mul_of_pos_left n hk
      refine (iInf_mem_pow_mono hA r hle).trans ?_
      simp only [pow_mul]
      exact le_ciSup (bddAbove_iInf_mem_pow A (r ^ k)) n
  · apply le_antisymm
    · rw [ifRadical_nonMem, ifRadical_nonMem]
      refine le_ciInf fun n ↦ ?_
      refine (ciInf_le (bddBelow_iSup_nonMem_pow A (r ^ k)) n).trans ?_
      simp only [← pow_mul]
      exact iSup_nonMem_pow_anti hA r (Nat.le_mul_of_pos_left n hk)
    · rw [ifRadical_nonMem, ifRadical_nonMem]
      refine le_ciInf fun n ↦ ?_
      simp only [← pow_mul]
      exact ciInf_le (bddBelow_iSup_nonMem_pow A r) (k * n)

/-- The intuitionistic fuzzy radical of the characteristic AIFS `charAIFS N` of a submodule `N`
equals the characteristic AIFS of the radical ideal `(N.colon Set.univ).radical`. -/
theorem ifRadical_charAIFS (N : Submodule R M) :
    ifRadical R (charAIFS N) = charAIFS (N.colon Set.univ).radical := by
  ext r
  · by_cases hr : r ∈ (N.colon Set.univ).radical
    · rw [charAIFS_mem_of_mem hr]
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
      apply le_antisymm ((ifRadical R (charAIFS N)).mem_le_one r)
      rw [ifRadical_mem]
      refine (le_ciInf fun m ↦ ?_).trans (le_ciSup (bddAbove_iInf_mem_pow (charAIFS N) r) n)
      rw [charAIFS_mem_of_mem (Submodule.mem_colon.mp hn m (Set.mem_univ m))]
    · rw [charAIFS_mem_of_notMem hr]
      apply le_antisymm _ ((ifRadical R (charAIFS N)).mem_nonneg r)
      rw [ifRadical_mem]
      refine ciSup_le fun n ↦ ?_
      have hnot : r ^ n ∉ N.colon Set.univ := fun h ↦ hr (Ideal.mem_radical_iff.mpr ⟨n, h⟩)
      rw [Submodule.mem_colon] at hnot
      push Not at hnot
      obtain ⟨m, -, hm⟩ := hnot
      exact (ciInf_le (bddBelow_mem_smul (charAIFS N) (r ^ n)) m).trans_eq
        (charAIFS_mem_of_notMem hm)
  · by_cases hr : r ∈ (N.colon Set.univ).radical
    · rw [charAIFS_nonMem_of_mem hr]
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
      apply le_antisymm _ ((ifRadical R (charAIFS N)).nonMem_nonneg r)
      rw [ifRadical_nonMem]
      refine (ciInf_le (bddBelow_iSup_nonMem_pow (charAIFS N) r) n).trans (ciSup_le fun m ↦ ?_)
      rw [charAIFS_nonMem_of_mem (Submodule.mem_colon.mp hn m (Set.mem_univ m))]
    · rw [charAIFS_nonMem_of_notMem hr]
      apply le_antisymm ((ifRadical R (charAIFS N)).nonMem_le_one r)
      rw [ifRadical_nonMem]
      refine le_ciInf fun n ↦ ?_
      have hnot : r ^ n ∉ N.colon Set.univ := fun h ↦ hr (Ideal.mem_radical_iff.mpr ⟨n, h⟩)
      rw [Submodule.mem_colon] at hnot
      push Not at hnot
      obtain ⟨m, -, hm⟩ := hnot
      exact (charAIFS_nonMem_of_notMem hm).symm.trans_le
        (le_ciSup (bddAbove_nonMem_smul (charAIFS N) (r ^ n)) m)

private lemma levelCutSet_ifRadical_of_attains {A : AIFS M} (hA : IsIFSubmodule R A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hattM : ∀ r : R, ∃ n₁ : ℕ, (ifRadical R A).mem r = ⨅ m : M, A.mem (r ^ n₁ • m))
    (hattN : ∀ r : R, ∃ n₂ : ℕ, (ifRadical R A).nonMem r = ⨆ m : M, A.nonMem (r ^ n₂ • m)) :
    levelCutSet (ifRadical R A) α β =
      (((levelCutSubmodule R A hA hα hβ).colon Set.univ).radical : Set R) := by
  ext r
  simp only [mem_levelCutSet, SetLike.mem_coe, Ideal.mem_radical_iff, Submodule.mem_colon,
    Set.mem_univ, forall_const, mem_levelCutSubmodule]
  constructor
  · rintro ⟨hmem, hnon⟩
    obtain ⟨n₁, hn₁⟩ := hattM r
    obtain ⟨n₂, hn₂⟩ := hattN r
    rw [hn₁] at hmem
    rw [hn₂] at hnon
    refine ⟨n₁ + n₂, fun m ↦ ⟨?_, ?_⟩⟩
    · exact (hmem.trans (ciInf_le (bddBelow_mem_smul A (r ^ n₁)) m)).trans
        (hA.mem_pow_smul_mono r m (Nat.le_add_right n₁ n₂))
    · exact (hA.nonMem_pow_smul_anti r m (Nat.le_add_left n₂ n₁)).trans
        ((le_ciSup (bddAbove_nonMem_smul A (r ^ n₂)) m).trans hnon)
  · rintro ⟨n, hn⟩
    constructor
    · rw [ifRadical_mem]
      exact (le_ciInf fun m ↦ (hn m).1).trans (le_ciSup (bddAbove_iInf_mem_pow A r) n)
    · rw [ifRadical_nonMem]
      exact (ciInf_le (bddBelow_iSup_nonMem_pow A r) n).trans (ciSup_le fun m ↦ (hn m).2)

/-- For an intuitionistic fuzzy submodule `A` satisfying the `sup` property, the `(α, β)`-level
cut of `ifRadical R A` equals the radical ideal of the `(α, β)`-level cut submodule of `A`. -/
theorem levelCutSet_ifRadical {A : AIFS M} (hA : IsIFSubmodule R A) (hsup : HasSupProperty A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) :
    levelCutSet (ifRadical R A) α β =
      (((levelCutSubmodule R A hA hα hβ).colon Set.univ).radical : Set R) := by
  refine levelCutSet_ifRadical_of_attains hA hα hβ (fun r ↦ ?_) (fun r ↦ ?_)
  · let S : ℕ → Set M := fun n ↦ Set.range fun m : M ↦ r ^ n • m
    have hS : ∀ n, (S n).Nonempty := fun n ↦ Set.range_nonempty _
    obtain ⟨n₁, hn₁⟩ := hsup.exists_iSup_sInf_eq S hS
    refine ⟨n₁, ?_⟩
    simpa only [ifRadical_mem, S, ← Set.range_comp, Function.comp_def, iInf] using hn₁
  · let S : ℕ → Set M := fun n ↦ Set.range fun m : M ↦ r ^ n • m
    have hS : ∀ n, (S n).Nonempty := fun n ↦ Set.range_nonempty _
    obtain ⟨n₂, hn₂⟩ := hsup.exists_iInf_sSup_eq S hS
    refine ⟨n₂, ?_⟩
    simpa only [ifRadical_nonMem, S, ← Set.range_comp, Function.comp_def, iSup] using hn₂

/-- For a finite-valued intuitionistic fuzzy submodule `A`, the `(α, β)`-level cut of
`ifRadical R A` equals the radical ideal of the `(α, β)`-level cut submodule of `A`. -/
theorem levelCutSet_ifRadical_of_isFiniteValued {A : AIFS M} (hA : IsIFSubmodule R A)
    (hfin : IsFiniteValued A) {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) :
    levelCutSet (ifRadical R A) α β =
      (((levelCutSubmodule R A hA hα hβ).colon Set.univ).radical : Set R) := by
  refine levelCutSet_ifRadical_of_attains hA hα hβ (fun r ↦ ?_) (fun r ↦ ?_)
  · let S : ℕ → Set M := fun n ↦ Set.range fun m : M ↦ r ^ n • m
    have hS : ∀ n, (S n).Nonempty := fun n ↦ Set.range_nonempty _
    obtain ⟨n₁, hn₁⟩ := hfin.exists_iSup_sInf_eq S hS
    refine ⟨n₁, ?_⟩
    simpa only [ifRadical_mem, S, ← Set.range_comp, Function.comp_def, iInf] using hn₁
  · let S : ℕ → Set M := fun n ↦ Set.range fun m : M ↦ r ^ n • m
    have hS : ∀ n, (S n).Nonempty := fun n ↦ Set.range_nonempty _
    obtain ⟨n₂, hn₂⟩ := hfin.exists_iInf_sSup_eq S hS
    refine ⟨n₂, ?_⟩
    simpa only [ifRadical_nonMem, S, ← Set.range_comp, Function.comp_def, iSup] using hn₂

/-- For any intuitionistic fuzzy submodule `A`, the strict `(α, β)`-level cut of `ifRadical R A`
is contained in the radical ideal of the strict `(α, β)`-level cut submodule of `A`. -/
theorem strictLevelCutSet_ifRadical_subset {A : AIFS M} (hA : IsIFSubmodule R A)
    {α β : ℝ} (hα : α < 1) (hβ : 0 < β) :
    strictLevelCutSet (ifRadical R A) α β ⊆
      (((strictLevelCutSubmodule R A hA hα hβ).colon Set.univ).radical : Set R) := by
  intro r hr
  simp only [mem_strictLevelCutSet, ifRadical_mem, ifRadical_nonMem] at hr
  obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup hr.1
  obtain ⟨n₂, hn₂⟩ := exists_lt_of_ciInf_lt hr.2
  simp only [SetLike.mem_coe, Ideal.mem_radical_iff, Submodule.mem_colon, Set.mem_univ,
    forall_const, mem_strictLevelCutSubmodule]
  refine ⟨n₁ + n₂, fun m ↦ ⟨?_, ?_⟩⟩
  · exact (hn₁.trans_le (ciInf_le (bddBelow_mem_smul A (r ^ n₁)) m)).trans_le
      (hA.mem_pow_smul_mono r m (Nat.le_add_right n₁ n₂))
  · exact ((hA.nonMem_pow_smul_anti r m (Nat.le_add_left n₂ n₁)).trans
      (le_ciSup (bddAbove_nonMem_smul A (r ^ n₂)) m)).trans_lt hn₂

end RadicalProperties

/-! ### Residual colon ideals, level cuts, and lattice properties -/

section ColonProperties

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The residual colon intuitionistic fuzzy subset `ifColon R A` of an intuitionistic fuzzy
submodule `A` of an `R`-module `M` is an intuitionistic fuzzy ideal of `R`. -/
theorem isIFIdeal_ifColon {A : AIFS M} (hA : IsIFSubmodule R A) :
    IsIFIdeal (ifColon R A) := by
  rw [isIFIdeal_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r₁ r₂
    simp only [ifColon_mem]
    refine le_ciInf fun m ↦ ?_
    rw [sub_smul]
    exact (le_inf (inf_le_left.trans (ciInf_le (bddBelow_mem_smul A r₁) m))
      (inf_le_right.trans (ciInf_le (bddBelow_mem_smul A r₂) m))).trans
        (hA.mem_sub (r₁ • m) (r₂ • m))
  · intro r₁ r₂
    simp only [ifColon_nonMem]
    refine ciSup_le fun m ↦ ?_
    rw [sub_smul]
    exact (hA.nonMem_sub (r₁ • m) (r₂ • m)).trans
      (sup_le ((le_ciSup (bddAbove_nonMem_smul A r₁) m).trans le_sup_left)
        ((le_ciSup (bddAbove_nonMem_smul A r₂) m).trans le_sup_right))
  · intro r₁ r₂
    simp only [ifColon_mem]
    refine sup_le (le_ciInf fun m ↦ ?_) (le_ciInf fun m ↦ ?_)
    · rw [mul_smul]
      exact ciInf_le (bddBelow_mem_smul A r₁) (r₂ • m)
    · rw [mul_comm, mul_smul]
      exact ciInf_le (bddBelow_mem_smul A r₂) (r₁ • m)
  · intro r₁ r₂
    simp only [ifColon_nonMem]
    refine le_inf (ciSup_le fun m ↦ ?_) (ciSup_le fun m ↦ ?_)
    · rw [mul_smul]
      exact le_ciSup (bddAbove_nonMem_smul A r₁) (r₂ • m)
    · rw [mul_comm, mul_smul]
      exact le_ciSup (bddAbove_nonMem_smul A r₂) (r₁ • m)

/-- The residual colon intuitionistic fuzzy subset `ifColon R A` of an intuitionistic fuzzy
submodule `A` of an `R`-module `M` is an intuitionistic fuzzy submodule of `R`. -/
theorem isIFSubmodule_ifColon {A : AIFS M} (hA : IsIFSubmodule R A) :
    IsIFSubmodule R (ifColon R A) := by
  rw [isIFSubmodule_self_iff]
  refine ⟨?_, ?_, isIFIdeal_ifColon hA⟩
  · apply le_antisymm ((ifColon R A).mem_le_one 0)
    rw [ifColon_mem]
    exact le_ciInf fun m ↦ by simp [hA.mem_zero]
  · apply le_antisymm _ ((ifColon R A).nonMem_nonneg 0)
    rw [ifColon_nonMem]
    exact ciSup_le fun m ↦ by simp [hA.nonMem_zero]

/-- The intuitionistic fuzzy radical of an intuitionistic fuzzy submodule `A` coincides with the
intuitionistic fuzzy radical of its residual colon ideal `ifColon R A`. -/
theorem ifRadical_ifColon {A : AIFS M} (hA : IsIFSubmodule R A) :
    ifRadical R (ifColon R A) = ifRadical R A := by
  ext r
  · rw [ifRadical_self_mem_of_isIFIdeal (isIFIdeal_ifColon hA) r]
    simp only [ifColon_mem, ifRadical_mem]
  · rw [ifRadical_self_nonMem_of_isIFIdeal (isIFIdeal_ifColon hA) r]
    simp only [ifColon_nonMem, ifRadical_nonMem]

/-- The `(α, β)`-level cut of the residual colon ideal `ifColon R A` equals the colon ideal
`(levelCutSubmodule R A hA hα hβ).colon Set.univ`. -/
theorem levelCutSet_ifColon {A : AIFS M} (hA : IsIFSubmodule R A)
    {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) :
    levelCutSet (ifColon R A) α β =
      ((levelCutSubmodule R A hA hα hβ).colon Set.univ : Set R) := by
  ext r
  simp only [mem_levelCutSet, ifColon_mem, ifColon_nonMem, SetLike.mem_coe, Submodule.mem_colon,
    Set.mem_univ, forall_const, mem_levelCutSubmodule]
  constructor
  · rintro ⟨hmem, hnon⟩ m
    exact ⟨hmem.trans (ciInf_le (bddBelow_mem_smul A r) m),
      (le_ciSup (bddAbove_nonMem_smul A r) m).trans hnon⟩
  · intro h
    exact ⟨le_ciInf fun m ↦ (h m).1, ciSup_le fun m ↦ (h m).2⟩

/-- Taking the residual colon ideal is idempotent on intuitionistic fuzzy submodules:
`ifColon R (ifColon R A) = ifColon R A`. -/
theorem ifColon_ifColon {A : AIFS M} (hA : IsIFSubmodule R A) :
    ifColon R (ifColon R A) = ifColon R A :=
  ifColon_self_eq_of_isIFIdeal (isIFIdeal_ifColon hA)

/-- The residual colon ideal operation is monotone: `A ≤ B` implies
`ifColon R A ≤ ifColon R B`. -/
theorem ifColon_mono {A B : AIFS M} (hAB : A ≤ B) :
    ifColon R A ≤ ifColon R B := by
  rw [AIFS.le_iff] at hAB ⊢
  intro r
  constructor
  · rw [ifColon_mem, ifColon_mem]
    exact le_ciInf fun m ↦ (ciInf_le (bddBelow_mem_smul A r) m).trans (hAB (r • m)).1
  · rw [ifColon_nonMem, ifColon_nonMem]
    exact ciSup_le fun m ↦ (hAB (r • m)).2.trans (le_ciSup (bddAbove_nonMem_smul A r) m)

/-- The residual colon ideal operation preserves finite intersections:
`ifColon R (A ⊓ B) = ifColon R A ⊓ ifColon R B`. -/
theorem ifColon_inf (A B : AIFS M) :
    ifColon R (A ⊓ B) = ifColon R A ⊓ ifColon R B := by
  apply le_antisymm (le_inf (ifColon_mono inf_le_left) (ifColon_mono inf_le_right))
  rw [AIFS.le_iff]
  intro r
  constructor
  · simp only [AIFS.inf_mem, ifColon_mem]
    exact le_ciInf fun m ↦
      le_inf (inf_le_left.trans (ciInf_le (bddBelow_mem_smul A r) m))
        (inf_le_right.trans (ciInf_le (bddBelow_mem_smul B r) m))
  · simp only [AIFS.inf_nonMem, ifColon_nonMem]
    exact ciSup_le fun m ↦
      sup_le ((le_ciSup (bddAbove_nonMem_smul A r) m).trans le_sup_left)
        ((le_ciSup (bddAbove_nonMem_smul B r) m).trans le_sup_right)

/-- For intuitionistic fuzzy submodules `A` and `B`,
`ifAdd (ifColon R A) (ifColon R B) ≤ ifColon R (ifAdd A B)`. -/
theorem ifAdd_ifColon_le {A B : AIFS M} (hA : IsIFSubmodule R A) (hB : IsIFSubmodule R B) :
    ifAdd (ifColon R A) (ifColon R B) ≤ ifColon R (ifAdd A B) :=
  ifAdd_le_of_isIFIdeal
    (ifColon_mono (le_ifAdd_left hB.mem_zero hB.nonMem_zero))
    (ifColon_mono (le_ifAdd_right hA.mem_zero hA.nonMem_zero))
    (isIFIdeal_ifColon (isIFSubmodule_ifAdd hA hB))

end ColonProperties

/-! ### Behavior of `ifColon` and `ifRadical` under module homomorphisms -/

section Homomorphisms

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- For a surjective `R`-linear map `f : M →ₗ[R] N` and any intuitionistic fuzzy subset `A` of
`M`, `ifColon R A ≤ ifColon R (ifImage f A)`. -/
theorem ifColon_le_ifColon_ifImage (f : M →ₗ[R] N) (hf : Function.Surjective f) (A : AIFS M) :
    ifColon R A ≤ ifColon R (ifImage f A) := by
  rw [AIFS.le_iff]
  intro r
  constructor
  · simp only [ifColon_mem]
    refine le_ciInf fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    rw [← map_smul]
    exact (ciInf_le (bddBelow_mem_smul A r) x).trans (mem_le_ifImage_mem f A (r • x))
  · simp only [ifColon_nonMem]
    refine ciSup_le fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    rw [← map_smul]
    exact (ifImage_nonMem_le_nonMem f A (r • x)).trans (le_ciSup (bddAbove_nonMem_smul A r) x)

/-- If `f : M →ₗ[R] N` is a surjective `R`-linear map and an intuitionistic fuzzy submodule `A`
of `M` is constant on `LinearMap.ker f`, then `ifColon R (ifImage f A) = ifColon R A`. -/
theorem ifColon_ifImage_of_isConstOnKer (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {A : AIFS M} (hA : IsIFSubmodule R A) (hconst : IsConstOnKer f A) :
    ifColon R (ifImage f A) = ifColon R A := by
  apply le_antisymm _ (ifColon_le_ifColon_ifImage f hf A)
  rw [AIFS.le_iff]
  intro r
  constructor
  · simp only [ifColon_mem]
    refine le_ciInf fun m ↦ ?_
    rw [← (hconst.ifImage_apply hA (r • m)).1, map_smul]
    exact ciInf_le (bddBelow_mem_smul (ifImage f A) r) (f m)
  · simp only [ifColon_nonMem]
    refine ciSup_le fun m ↦ ?_
    rw [← (hconst.ifImage_apply hA (r • m)).2, map_smul]
    exact le_ciSup (bddAbove_nonMem_smul (ifImage f A) r) (f m)

/-- For an `R`-linear map `f : M →ₗ[R] N` and any intuitionistic fuzzy subset `B` of `N`,
`ifColon R B ≤ ifColon R (ifPreimage f B)`. -/
theorem ifColon_le_ifColon_ifPreimage (f : M →ₗ[R] N) (B : AIFS N) :
    ifColon R B ≤ ifColon R (ifPreimage f B) := by
  rw [AIFS.le_iff]
  intro r
  constructor
  · simp only [ifColon_mem, ifPreimage_mem, map_smul]
    exact le_ciInf fun m ↦ ciInf_le (bddBelow_mem_smul B r) (f m)
  · simp only [ifColon_nonMem, ifPreimage_nonMem, map_smul]
    exact ciSup_le fun m ↦ le_ciSup (bddAbove_nonMem_smul B r) (f m)

/-- For a surjective `R`-linear map `f : M →ₗ[R] N` and any intuitionistic fuzzy subset `B` of
`N`, `ifColon R (ifPreimage f B) = ifColon R B`. -/
theorem ifColon_ifPreimage_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (B : AIFS N) :
    ifColon R (ifPreimage f B) = ifColon R B := by
  apply le_antisymm _ (ifColon_le_ifColon_ifPreimage f B)
  rw [AIFS.le_iff]
  intro r
  constructor
  · simp only [ifColon_mem, ifPreimage_mem]
    refine le_ciInf fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    simpa [map_smul] using ciInf_le (bddBelow_mem_smul (ifPreimage f B) r) x
  · simp only [ifColon_nonMem, ifPreimage_nonMem]
    refine ciSup_le fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    simpa [map_smul] using le_ciSup (bddAbove_nonMem_smul (ifPreimage f B) r) x

/-- For a surjective `R`-linear map `f : M →ₗ[R] N` and an intuitionistic fuzzy submodule `A`
of `M`, `ifRadical R A ≤ ifRadical R (ifImage f A)`. -/
theorem ifRadical_le_ifRadical_ifImage (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {A : AIFS M} (hA : IsIFSubmodule R A) :
    ifRadical R A ≤ ifRadical R (ifImage f A) := by
  rw [← ifRadical_ifColon hA, ← ifRadical_ifColon (isIFSubmodule_ifImage f hA)]
  exact ifRadical_mono (ifColon_le_ifColon_ifImage f hf A)

/-- If `f : M →ₗ[R] N` is a surjective `R`-linear map and an intuitionistic fuzzy submodule `A`
of `M` is constant on `LinearMap.ker f`, then `ifRadical R (ifImage f A) = ifRadical R A`. -/
theorem ifRadical_ifImage_of_isConstOnKer (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {A : AIFS M} (hA : IsIFSubmodule R A) (hconst : IsConstOnKer f A) :
    ifRadical R (ifImage f A) = ifRadical R A := by
  rw [← ifRadical_ifColon (isIFSubmodule_ifImage f hA), ← ifRadical_ifColon hA,
    ifColon_ifImage_of_isConstOnKer f hf hA hconst]

/-- For an `R`-linear map `f : M →ₗ[R] N` and an intuitionistic fuzzy submodule `B` of `N`,
`ifRadical R B ≤ ifRadical R (ifPreimage f B)`. -/
theorem ifRadical_le_ifRadical_ifPreimage (f : M →ₗ[R] N) {B : AIFS N} (hB : IsIFSubmodule R B) :
    ifRadical R B ≤ ifRadical R (ifPreimage f B) := by
  rw [← ifRadical_ifColon hB, ← ifRadical_ifColon (isIFSubmodule_ifPreimage f hB)]
  exact ifRadical_mono (ifColon_le_ifColon_ifPreimage f B)

/-- For a surjective `R`-linear map `f : M →ₗ[R] N` and an intuitionistic fuzzy submodule `B`
of `N`, `ifRadical R (ifPreimage f B) = ifRadical R B`. -/
theorem ifRadical_ifPreimage_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {B : AIFS N} (hB : IsIFSubmodule R B) :
    ifRadical R (ifPreimage f B) = ifRadical R B := by
  rw [← ifRadical_ifColon (isIFSubmodule_ifPreimage f hB), ← ifRadical_ifColon hB,
    ifColon_ifPreimage_of_surjective f hf B]

end Homomorphisms

end Papers.arxiv_2207_09772

end
