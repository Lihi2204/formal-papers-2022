module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2207_14770.Sparsity

import Mathlib.Analysis.Matrix.Normed

/-!
# Sparse Data-Driven Control and Reweighted Optimization

Formalizes Section 5 of Eising and Cortés (`arXiv:2207.14770v1`, 2022-07-29):

1. **Block cardinality (`\bcard_{p,q}`)**: `indicatorPhi` ($\phi(x) = 0$ if $x = 0$, $1$ if
   $x \neq 0$) and `blockCard` counting nonzero blocks `sigmaBlock M i j`, together with the
   exact equivalences with minimum sparsity-mask weight (`blockCard_eq_sInf_maskWeight`) and
   Frobenius-norm indicator sum (`blockCard_eq_sum_indicatorPhi`), elementwise `1 × 1`
   specialization (`blockCard_one_by_one`), and non-homogeneity / non-convexity
   (`blockCard_not_homogeneous`, `blockCard_not_convex`).
2. **Maximal sparsity problem (, `\eqref{eq:min prob}`)**:
   `feasibleQuadStabGains`, `minBlockCardQuadStab`, attainment of the minimum block cardinality
   whenever data are informative (`exists_minBlockCardQuadStab`), exhaustive-search equivalence
   over sparsity masks (`minBlockCardQuadStab_le_iff_exists_structQuadStab`), and networked
   interpretations (`Remark 5.1`).
3. **LMI reformulation (, `\eqref{eq:min prob alt}`)**: `feasibleStabLMIPairs`,
   objective-set coincidence (`cor_alt_image_eq`), minimum-value coincidence (`cor_alt_min_eq`),
   minimizer equivalence (`cor_alt_minimizer_iff`), positive-homogeneity scaling
   (`mem_feasibleStabLMIPairs_smul`), and the canonical `β = 1` scale normalization
   (`feasibleStabLMIPairsUnit`, `mem_feasibleStabLMIPairsUnit_iff`,
   `feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs`,
   `mem_feasibleStabLMIPairs_iff_exists_smul_unit`, `cor_alt_unit_image_eq`,
   `cor_alt_unit_min_eq`, `cor_alt_unit_minimizer_iff`).
4. **Reweighted optimization (, `\eqref{eq:relaxed}`) and fixed-point analysis**:
`reweightedWeight`, `reweightedObj`, `reweightedObj_smul_right`,
   `IsReweightedUpdateStep`, initialization feasibility (`alg_init_feasible`), self-evaluation
   identity (`reweightedObj_self_eq_blockCard`), closed-loop quadratic stabilization at any fixed
   point (`isQuadraticallyStabilizingFor_of_reweighted_fixed_point`), sharp global-optimality
   conditions (`reweighted_fixed_point_global_min_of_weighted_le`,
   `reweighted_fixed_point_zero_global_min`), unnormalized ill-posedness and `L = 0` collapse
   (`reweightedUpdateStep_not_exists_of_zero_not_feasible`, `reweighted_fixed_point_eq_zero`,
   `reweighted_fixed_point_global_min_literal`), and the canonical `β = 1` normalized update step
   (`IsNormalizedReweightedUpdateStep`, `isNormalizedReweightedUpdateStep_def`,
   `alg_unit_init_feasible`, `isQuadraticallyStabilizingFor_of_normalized_reweighted_fixed_point`,
   `normalized_reweighted_fixed_point_global_min_of_weighted_le`,
   `normalized_reweighted_fixed_point_zero_global_min`).

## Main declarations

- `Papers.arxiv_2207_14770.indicatorPhi`, `Papers.arxiv_2207_14770.blockCard`,
  `Papers.arxiv_2207_14770.blockCard_eq_sInf_maskWeight`,
  `Papers.arxiv_2207_14770.blockCard_eq_sum_indicatorPhi`,
  `Papers.arxiv_2207_14770.blockCard_one_by_one`,
  `Papers.arxiv_2207_14770.blockCard_not_homogeneous`,
  `Papers.arxiv_2207_14770.blockCard_not_convex`
- `Papers.arxiv_2207_14770.feasibleQuadStabGains`,
  `Papers.arxiv_2207_14770.minBlockCardQuadStab`,
  `Papers.arxiv_2207_14770.exists_minBlockCardQuadStab`,
  `Papers.arxiv_2207_14770.minBlockCardQuadStab_le_iff_exists_structQuadStab`
- `Papers.arxiv_2207_14770.feasibleStabLMIPairs`,
  `Papers.arxiv_2207_14770.cor_alt_image_eq`,
  `Papers.arxiv_2207_14770.cor_alt_min_eq`,
  `Papers.arxiv_2207_14770.cor_alt_minimizer_iff`,
  `Papers.arxiv_2207_14770.mem_feasibleStabLMIPairs_smul`,
  `Papers.arxiv_2207_14770.feasibleStabLMIPairsUnit`,
  `Papers.arxiv_2207_14770.mem_feasibleStabLMIPairsUnit_iff`,
  `Papers.arxiv_2207_14770.feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs`,
  `Papers.arxiv_2207_14770.mem_feasibleStabLMIPairs_iff_exists_smul_unit`,
  `Papers.arxiv_2207_14770.cor_alt_unit_image_eq`,
  `Papers.arxiv_2207_14770.cor_alt_unit_min_eq`,
  `Papers.arxiv_2207_14770.cor_alt_unit_minimizer_iff`
- `Papers.arxiv_2207_14770.reweightedWeight`,
  `Papers.arxiv_2207_14770.reweightedObj`,
  `Papers.arxiv_2207_14770.reweightedObj_smul_right`,
  `Papers.arxiv_2207_14770.IsReweightedUpdateStep`,
  `Papers.arxiv_2207_14770.alg_init_feasible`,
  `Papers.arxiv_2207_14770.reweightedObj_self_eq_blockCard`,
  `Papers.arxiv_2207_14770.isQuadraticallyStabilizingFor_of_reweighted_fixed_point`,
  `Papers.arxiv_2207_14770.reweighted_fixed_point_global_min_of_weighted_le`,
  `Papers.arxiv_2207_14770.reweighted_fixed_point_zero_global_min`,
  `Papers.arxiv_2207_14770.reweightedUpdateStep_not_exists_of_zero_not_feasible`,
  `Papers.arxiv_2207_14770.reweighted_fixed_point_eq_zero`,
  `Papers.arxiv_2207_14770.reweighted_fixed_point_global_min_literal`,
  `Papers.arxiv_2207_14770.IsNormalizedReweightedUpdateStep`,
  `Papers.arxiv_2207_14770.isNormalizedReweightedUpdateStep_def`,
  `Papers.arxiv_2207_14770.alg_unit_init_feasible`,
  `Papers.arxiv_2207_14770.isQuadraticallyStabilizingFor_of_normalized_reweighted_fixed_point`,
  `Papers.arxiv_2207_14770.normalized_reweighted_fixed_point_global_min_of_weighted_le`,
  `Papers.arxiv_2207_14770.normalized_reweighted_fixed_point_zero_global_min`

## Source correspondence

Formalizes Section 5 (, Problem , `\eqref{eq:min prob}`,
Remark 5.1, Corollary , `\eqref{eq:min prob alt}`, Algorithm ,
`\eqref{eq:relaxed}`, and Theorem ) of `arXiv:2207.14770v1` (`2022-07-29`).

## Formalization notes

Under the unnormalized LMI feasible set (`feasibleStabLMIPairs`), `IsReweightedUpdateStep` is
ill-posed whenever `0` does not quadratically stabilize `Σ`
(`reweightedUpdateStep_not_exists_of_zero_not_feasible`) and forces `L = 0` at any fixed point
(`reweighted_fixed_point_eq_zero`), so the literal fixed-point optimality implication holds
(`reweighted_fixed_point_global_min_literal`). Under the canonical `β = 1` scale normalization
(`feasibleStabLMIPairsUnit`, `IsNormalizedReweightedUpdateStep`), which preserves the feasible gain
set and optimal value (`cor_alt_unit_image_eq`, `cor_alt_unit_min_eq`), fixed points `(L, P)` with
`L ≠ 0` exist and can fail global optimality
(`SparseCounterexample.lean::thm_alg_normalized_counterexample`);
`normalized_reweighted_fixed_point_global_min_of_weighted_le` gives the sharp sufficient condition.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius ENNReal

namespace Papers.arxiv_2207_14770

/-! ### Block cardinality and equivalent formulations -/

section BlockCardinality

/-- The scalar zero/nonzero indicator function `\phi : ℝ → ℝ` defined by `\phi(0) = 0` and
`\phi(x) = 1` for `x ≠ 0`. -/
noncomputable def indicatorPhi (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1

/-- Definitional expansion of `indicatorPhi`. -/
lemma indicatorPhi_def (x : ℝ) : indicatorPhi x = if x = 0 then 0 else 1 := by rfl

@[simp, grind =]
lemma indicatorPhi_zero : indicatorPhi 0 = 0 := by simp [indicatorPhi_def]

@[simp]
lemma indicatorPhi_of_ne_zero {x : ℝ} (hx : x ≠ 0) : indicatorPhi x = 1 := by
  simp [indicatorPhi_def, hx]

/-- The *block cardinality* `\bcard_{p,q}(M)` of a partitioned matrix
`M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ`, counting the number of
nonzero blocks `sigmaBlock M i j`. -/
noncomputable def blockCard {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) : ℕ :=
  @Finset.card (Fin k × Fin ℓ)
    (@Finset.filter (Fin k × Fin ℓ) (fun ij ↦ sigmaBlock M ij.1 ij.2 ≠ 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ)

/-- Definitional expansion of `blockCard` in terms of `blockSupportPattern`. -/
theorem blockCard_eq_card_blockSupportPattern {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    blockCard M = (Finset.univ.filter fun ij : Fin k × Fin ℓ ↦
      blockSupportPattern M ij.1 ij.2 = true).card := by
  unfold blockCard
  congr 1

/-- `blockCard M` equals the sum of `1` over `(i, j)` with `blockSupportPattern M i j = true`. -/
theorem blockCard_eq_sum_mask {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    blockCard M = ∑ i : Fin k, ∑ j : Fin ℓ, if blockSupportPattern M i j = true then 1 else 0 := by
  rw [blockCard_eq_card_blockSupportPattern, Finset.card_filter, Fintype.sum_prod_type]

/-- The zero matrix has block cardinality `0`. -/
@[simp, grind =]
theorem blockCard_zero {k ℓ : ℕ} (p : Fin k → ℕ) (q : Fin ℓ → ℕ) :
    blockCard (0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) = 0 := by
  rw [blockCard_eq_card_blockSupportPattern, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨i, j⟩ _ htrue
  have hne := (blockSupportPattern_apply_eq_true_iff
    (0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) i j).mp htrue
  exact hne (sigmaBlock_zero i j)

/-- `blockCard M ≤ k * ℓ`. -/
theorem blockCard_le_mul {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    blockCard M ≤ k * ℓ := by
  rw [blockCard_eq_card_blockSupportPattern]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `blockCard M = 0` if and only if `M = 0`. -/
theorem blockCard_eq_zero_iff {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    blockCard M = 0 ↔ M = 0 := by
  rw [blockCard_eq_card_blockSupportPattern, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    sigmaBlock_ext_iff]
  refine ⟨fun h i j ↦ ?_, fun h ⟨i, j⟩ _ htrue ↦ ?_⟩
  · by_contra hne
    have hmem : (⟨i, j⟩ : Fin k × Fin ℓ) ∈ Finset.univ := Finset.mem_univ _
    exact h hmem ((blockSupportPattern_apply_eq_true_iff M i j).mpr hne)
  · exact (blockSupportPattern_apply_eq_true_iff M i j).mp htrue (h i j)

/-- Nonzero scalar multiplication preserves `blockCard`. -/
theorem blockCard_smul_of_ne_zero {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {c : ℝ} (hc : c ≠ 0)
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    blockCard (c • M) = blockCard M := by
  rw [blockCard_eq_card_blockSupportPattern, blockCard_eq_card_blockSupportPattern]
  congr 1
  refine Finset.ext fun ij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSupportPattern_apply_eq_true_iff,
    sigmaBlock_smul, smul_ne_zero_iff]
  exact and_iff_right hc

/-- If `M ∈ blockSparseSubmodule p q σ`, then `blockCard M` is bounded above by the number of
`true` entries of `σ`. -/
theorem blockCard_le_sum_of_mem_blockSparseSubmodule {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hM : M ∈ blockSparseSubmodule p q σ) :
    blockCard M ≤ ∑ i : Fin k, ∑ j : Fin ℓ, if σ i j = true then 1 else 0 := by
  rw [blockCard_eq_sum_mask]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hpat hσ hσ
  · exact le_rfl
  · exact absurd (blockSupportPattern_subset_iff.mpr hM i j hpat) hσ
  · exact Nat.zero_le 1
  · exact le_rfl

/-- **Minimum-mask characterization of `blockCard`**: `\bcard_{p,q}(M)` equals the minimum number of
active entries among all sparsity masks `σ` containing `M`. -/
theorem blockCard_eq_sInf_maskWeight {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    blockCard M = sInf { s : ℕ | ∃ σ : Matrix (Fin k) (Fin ℓ) Bool,
      M ∈ blockSparseSubmodule p q σ ∧
      s = ∑ i : Fin k, ∑ j : Fin ℓ, if σ i j = true then 1 else 0 } := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨_, blockSupportPattern M, mem_blockSparseSubmodule_blockSupportPattern M, rfl⟩
    · rintro s ⟨σ, hM, rfl⟩
      exact blockCard_le_sum_of_mem_blockSparseSubmodule hM
  · exact Nat.sInf_le ⟨blockSupportPattern M, mem_blockSparseSubmodule_blockSupportPattern M,
      blockCard_eq_sum_mask M⟩

/-- **Frobenius-norm indicator formula**: `(blockCard M : ℝ) = ∑ i, ∑ j, indicatorPhi ‖M_{ij}‖_F`.
-/
theorem blockCard_eq_sum_indicatorPhi {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    (blockCard M : ℝ) =
      ∑ i : Fin k, ∑ j : Fin ℓ, indicatorPhi ‖sigmaBlock M i j‖ := by
  rw [blockCard_eq_sum_mask]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hblk : sigmaBlock M i j = 0
  · have hpat : blockSupportPattern M i j ≠ true := by
      rw [ne_eq, blockSupportPattern_apply_eq_true_iff]; exact not_not.mpr hblk
    have hnorm : ‖sigmaBlock M i j‖ = 0 := by rw [hblk, norm_zero]
    rw [ite_eq_right hpat, hnorm, indicatorPhi_zero]
  · have hpat : blockSupportPattern M i j = true :=
      (blockSupportPattern_apply_eq_true_iff M i j).mpr hblk
    have hnorm : ‖sigmaBlock M i j‖ ≠ 0 := norm_ne_zero_iff.mpr hblk
    rw [ite_eq_left hpat, indicatorPhi_of_ne_zero hnorm]

/-- When `p_i = 1` and `q_j = 1` for all `i, j`, `blockCard M` equals the number of nonzero entries
of `M` (`\ell_0` cardinality). -/
theorem blockCard_one_by_one {k ℓ : ℕ}
    (M : Matrix ((_ : Fin k) × Fin 1) ((_ : Fin ℓ) × Fin 1) ℝ) :
    blockCard M = (Finset.univ.filter fun ij : Fin k × Fin ℓ ↦
      M ⟨ij.1, (0 : Fin 1)⟩ ⟨ij.2, (0 : Fin 1)⟩ ≠ 0).card := by
  rw [blockCard_eq_card_blockSupportPattern]
  congr 1
  refine Finset.ext fun ij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSupportPattern_apply_eq_true_iff,
    ne_eq, sigmaBlock_eq_zero_iff]
  refine not_iff_not.mpr ⟨fun hall ↦ hall (0 : Fin 1) (0 : Fin 1), fun h0 a b ↦ ?_⟩
  have ha : a = (0 : Fin 1) := Subsingleton.elim a 0
  have hb : b = (0 : Fin 1) := Subsingleton.elim b 0
  subst ha hb
  exact h0

/-- `blockCard` is not homogeneous: scaling a nonzero matrix by `2` leaves `blockCard` unchanged. -/
theorem blockCard_not_homogeneous :
    let p : Fin 1 → ℕ := fun _ ↦ 1
    let q : Fin 1 → ℕ := fun _ ↦ 1
    let M : Matrix ((i : Fin 1) × Fin (p i)) ((j : Fin 1) × Fin (q j)) ℝ := 1
    (blockCard ((2 : ℝ) • M) : ℝ) ≠ (2 : ℝ) * (blockCard M : ℝ) := by
  dsimp only
  let p : Fin 1 → ℕ := fun _ ↦ 1
  let q : Fin 1 → ℕ := fun _ ↦ 1
  let M : Matrix ((i : Fin 1) × Fin (p i)) ((j : Fin 1) × Fin (q j)) ℝ := 1
  have h1 : blockCard M = 1 := by
    rw [blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 1 × Fin 1 ↦ M ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) =
        Finset.univ := by
      refine Finset.ext fun ij ↦ ?_
      rcases ij with ⟨i, j⟩
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi hj
      simp [M]
    rw [hset]
    simp
  rw [blockCard_smul_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0) M, h1]
  norm_num

/-- `blockCard` is not convex on `k = 2, ℓ = 2` with `1 × 1` blocks. -/
theorem blockCard_not_convex :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℕ := fun _ ↦ 1
    let M₁ : Matrix ((i : Fin 2) × Fin (p i)) ((j : Fin 2) × Fin (q j)) ℝ :=
      Matrix.of fun r c ↦ if r.1 = 0 ∧ c.1 = 0 then 2 else 0
    let M₂ : Matrix ((i : Fin 2) × Fin (p i)) ((j : Fin 2) × Fin (q j)) ℝ :=
      Matrix.of fun r c ↦ if r.1 = 1 ∧ c.1 = 1 then 2 else 0
    ¬ ((blockCard ((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂) : ℝ) ≤
        (1 / 2 : ℝ) * (blockCard M₁ : ℝ) + (1 / 2 : ℝ) * (blockCard M₂ : ℝ)) := by
  dsimp only
  let p : Fin 2 → ℕ := fun _ ↦ 1
  let q : Fin 2 → ℕ := fun _ ↦ 1
  let M₁ : Matrix ((i : Fin 2) × Fin (p i)) ((j : Fin 2) × Fin (q j)) ℝ :=
    Matrix.of fun r c ↦ if r.1 = 0 ∧ c.1 = 0 then 2 else 0
  let M₂ : Matrix ((i : Fin 2) × Fin (p i)) ((j : Fin 2) × Fin (q j)) ℝ :=
    Matrix.of fun r c ↦ if r.1 = 1 ∧ c.1 = 1 then 2 else 0
  have hc1 : blockCard M₁ = 1 := by
    rw [blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦ M₁ ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) =
        {(0, 0)} := by
      refine Finset.ext fun ij ↦ ?_
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [M₁]
    rw [hset]
    simp
  have hc2 : blockCard M₂ = 1 := by
    rw [blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦ M₂ ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) =
        {(1, 1)} := by
      refine Finset.ext fun ij ↦ ?_
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [M₂]
    rw [hset]
    simp
  have hc12 : blockCard ((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂) = 2 := by
    rw [blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦
        ((1 / 2 : ℝ) • M₁ + (1 / 2 : ℝ) • M₂) ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) =
        {(0, 0), (1, 1)} := by
      refine Finset.ext fun ij ↦ ?_
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
    rw [hset]
    decide
  rw [hc1, hc2, hc12]
  norm_num

end BlockCardinality

/-! ### Maximal sparsity stabilization problem and Corollary 5.2 -/

section MaximalSparsity

/-- The set of feedback gains `K` for which there exists `P > 0` quadratically stabilizing all
consistent systems `A ∈ Σ` (`\eqref{eq:min prob}`). -/
@[expose]
def feasibleQuadStabGains {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) :
    Set (Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :=
  { K | ∃ P, IsQuadraticallyStabilizingFor B (consistentMatrices Φ B X_plus X_minus U_minus) K P }

/-- Membership characterization of `feasibleQuadStabGains`. -/
@[grind =]
lemma mem_feasibleQuadStabGains_iff {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {K : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ} :
    K ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ↔
      ∃ P, IsQuadraticallyStabilizingFor B (consistentMatrices Φ B X_plus X_minus U_minus) K P :=
  Iff.rfl

/-- The optimal value of **Problem 2 (, `\eqref{eq:min prob}`)**: the minimum
block cardinality `\bcard_{p,q}(K)` over all quadratically stabilizing controllers `K`. -/
noncomputable def minBlockCardQuadStab {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) : ℕ :=
  sInf (blockCard '' feasibleQuadStabGains p q Φ B X_plus X_minus U_minus)

/-- Whenever `(U_minus, X_minus, X_plus)` are informative for quadratic stabilization, the feasible
set of `\eqref{eq:min prob}` is nonempty and attains `minBlockCardQuadStab`. -/
theorem exists_minBlockCardQuadStab {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hinf : IsInformativeForQuadStab Φ B X_plus X_minus U_minus) :
    ∃ K ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus,
      blockCard K = minBlockCardQuadStab p q Φ B X_plus X_minus U_minus := by
  obtain ⟨K₀, P₀, hKP₀⟩ := hinf
  have hne : (blockCard '' feasibleQuadStabGains p q Φ B X_plus X_minus U_minus).Nonempty :=
    ⟨blockCard K₀, K₀, ⟨P₀, hKP₀⟩, rfl⟩
  obtain ⟨K, hK, hcard⟩ := Nat.sInf_mem hne
  exact ⟨K, hK, hcard⟩

/-- Every feasible quadratically stabilizing gain `K` has `minBlockCardQuadStab ≤ blockCard K`. -/
theorem minBlockCardQuadStab_le {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {K : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hK : K ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus) :
    minBlockCardQuadStab p q Φ B X_plus X_minus U_minus ≤ blockCard K :=
  Nat.sInf_le ⟨K, hK, rfl⟩

/-- **Exhaustive-search equivalence**: `(U_minus, X_minus, X_plus)` are informative for quadratic
stabilization with minimum block cardinality at most `s` if and only if there exists a sparsity
mask `σ` with at most `s` `true` entries for which `IsInformativeForStructQuadStab p q σ` holds. -/
theorem minBlockCardQuadStab_le_iff_exists_structQuadStab {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ} (s : ℕ) :
    (IsInformativeForQuadStab Φ B X_plus X_minus U_minus ∧
      minBlockCardQuadStab p q Φ B X_plus X_minus U_minus ≤ s) ↔
      ∃ σ : Matrix (Fin k) (Fin ℓ) Bool,
        (∑ i : Fin k, ∑ j : Fin ℓ, if σ i j = true then 1 else 0) ≤ s ∧
        IsInformativeForStructQuadStab p q σ Φ B X_plus X_minus U_minus := by
  constructor
  · rintro ⟨hinf, hle⟩
    obtain ⟨K, hK, hcard⟩ := exists_minBlockCardQuadStab p q hinf
    refine ⟨blockSupportPattern K, ?_, ?_⟩
    · rw [← blockCard_eq_sum_mask, hcard]
      exact hle
    · obtain ⟨P, hKP⟩ := hK
      exact ⟨K, mem_blockSparseSubmodule_blockSupportPattern K, P, hKP⟩
  · rintro ⟨σ, hσ, K, hKσ, P, hKP⟩
    refine ⟨⟨K, P, hKP⟩, ?_⟩
    exact (minBlockCardQuadStab_le p q ⟨P, hKP⟩).trans
      ((blockCard_le_sum_of_mem_blockSparseSubmodule hKσ).trans hσ)

/-- The set of LMI-feasible pairs `(L, P)` in **Corollary 5.2 (,
`\eqref{eq:min prob alt}`)**: `P.PosDef` and
`∃ α ≥ 0, ∃ β > 0, (stabLMI N B P L α β).PosSemidef`. -/
@[expose]
def feasibleStabLMIPairs {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) :
    Set (Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ ×
      Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :=
  { LP | LP.2.PosDef ∧ ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
      (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B LP.2 LP.1 α β).PosSemidef }

/-- **Corollary 5.2, objective-set coincidence**: under the standing Section 3
assumptions (`hΦ`, `hΦ₂₂`, `hne`), the set of achievable block cardinalities `\bcard_{p,q}(K)` in
`\eqref{eq:min prob}` coincides with the set of `\bcard_{p,q}(L P⁻¹)` over
`\eqref{eq:min prob alt}`. -/
theorem cor_alt_image_eq {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    blockCard '' feasibleQuadStabGains p q Φ B X_plus X_minus U_minus =
      (fun LP ↦ blockCard (LP.1 * LP.2⁻¹)) ''
        feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus := by
  ext s
  constructor
  · rintro ⟨K, ⟨P, hKP⟩, rfl⟩
    obtain ⟨hP, α, hα, β, hβ, hLMI⟩ :=
      (isQuadraticallyStabilizingFor_iff_exists_stabLMI hΦ hΦ₂₂ hne K P).mp hKP
    let _ : Invertible P := hP.isUnit.invertible
    refine ⟨(K * P, P), ⟨hP, α, hα, β, hβ, hLMI⟩, ?_⟩
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  · rintro ⟨⟨L, P⟩, ⟨hP, α, hα, β, hβ, hLMI⟩, rfl⟩
    exact ⟨L * P⁻¹, ⟨P, isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI⟩, rfl⟩

/-- **Corollary 5.2, optimal-value coincidence**: under `hΦ`, `hΦ₂₂`, and `hne`,
the infimum of `\bcard_{p,q}(K)` in `\eqref{eq:min prob}` equals the infimum of
`\bcard_{p,q}(L P⁻¹)` in `\eqref{eq:min prob alt}`. -/
theorem cor_alt_min_eq {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    minBlockCardQuadStab p q Φ B X_plus X_minus U_minus =
      sInf ((fun LP ↦ blockCard (LP.1 * LP.2⁻¹)) ''
        feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus) := by
  rw [minBlockCardQuadStab, cor_alt_image_eq p q hΦ hΦ₂₂ hne]

/-- **Corollary 5.2, minimizer equivalence**: under `hΦ`, `hΦ₂₂`, and `hne`,
`(L, P)` is a global minimizer of `\eqref{eq:min prob alt}` if and only if `(L, P)` is LMI-feasible
and `K := L P⁻¹` is a global minimizer of `\eqref{eq:min prob}`. -/
theorem cor_alt_minimizer_iff {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty)
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    ((L, P) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus ∧
      ∀ L' P', (L', P') ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus →
        blockCard (L * P⁻¹) ≤ blockCard (L' * P'⁻¹)) ↔
      ((L, P) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus ∧
        L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
        ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
          blockCard (L * P⁻¹) ≤ blockCard K') := by
  refine and_congr_right fun hLP ↦ ?_
  obtain ⟨hP, α, hα, β, hβ, hLMI⟩ := hLP
  have hK : L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus :=
    ⟨P, isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI⟩
  refine ⟨fun hopt ↦ ⟨hK, fun K' ⟨P', hKP'⟩ ↦ ?_⟩,
    fun ⟨_, hopt⟩ L' P' hLP' ↦ hopt (L' * P'⁻¹)
      ⟨P', isQuadraticallyStabilizingFor_of_stabLMI hLP'.1 hLP'.2.choose_spec.1
        hLP'.2.choose_spec.2.choose_spec.1 hLP'.2.choose_spec.2.choose_spec.2⟩⟩
  obtain ⟨hP', α', hα', β', hβ', hLMI'⟩ :=
    (isQuadraticallyStabilizingFor_iff_exists_stabLMI hΦ hΦ₂₂ hne K' P').mp hKP'
  let _ : Invertible P' := hP'.isUnit.invertible
  have hrew : (K' * P') * P'⁻¹ = K' := by
    rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  simpa only [hrew] using hopt (K' * P') P' ⟨hP', α', hα', β', hβ', hLMI'⟩

end MaximalSparsity

/-! ### Reweighted optimization and fixed-point theorems -/

section ReweightedOptimization

/-- The extended-real block weight `w_{ij}(t) ∈ [0, ∞]` in **Algorithm 1**:
`⊤` (`∞`) if the block `B = (L_t P_t⁻¹)_{ij}` vanishes, and `‖B‖_F⁻¹` otherwise. -/
noncomputable def reweightedWeight {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : ℝ≥0∞ :=
  @ite _ (B = 0) (Classical.propDecidable _) ⊤ (ENNReal.ofReal (‖B‖⁻¹))

/-- Definitional expansion of `reweightedWeight`. -/
lemma reweightedWeight_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    reweightedWeight B =
      @ite _ (B = 0) (Classical.propDecidable _) ⊤ (ENNReal.ofReal (‖B‖⁻¹)) := by rfl

@[simp]
lemma reweightedWeight_zero {m n : Type*} [Fintype m] [Fintype n] :
    reweightedWeight (0 : Matrix m n ℝ) = ⊤ := by
  unfold reweightedWeight
  exact ite_eq_left rfl

lemma reweightedWeight_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} (hB : B ≠ 0) :
    reweightedWeight B = ENNReal.ofReal (‖B‖⁻¹) := by
  unfold reweightedWeight
  exact ite_eq_right hB

/-- Self-pairing `reweightedWeight B * ENNReal.ofReal ‖B‖` equals `0` if `B = 0` and `1` if
`B ≠ 0`. -/
theorem reweightedWeight_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    reweightedWeight B * ENNReal.ofReal ‖B‖ =
      @ite _ (B = 0) (Classical.propDecidable _) 0 1 := by
  by_cases hB : B = 0
  · subst hB
    simp
  · rw [reweightedWeight_of_ne_zero hB, ite_eq_right hB,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg B)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB), ENNReal.ofReal_one]

/-- The reweighted objective function
`f_t(L) = ∑_{i,j} w_{ij}(t) ‖(L P_t⁻¹)_{ij}‖_F ∈ [0, ∞]` in **Algorithm 1 (,
`\eqref{eq:relaxed}`)**. -/
noncomputable def reweightedObj {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) : ℝ≥0∞ :=
  ∑ i : Fin k, ∑ j : Fin ℓ,
    reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i j) *
      ENNReal.ofReal ‖sigmaBlock (L * P_t⁻¹) i j‖

/-- Definitional expansion of `reweightedObj`. -/
lemma reweightedObj_def {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    reweightedObj L_t P_t L =
      ∑ i : Fin k, ∑ j : Fin ℓ,
        reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i j) *
          ENNReal.ofReal ‖sigmaBlock (L * P_t⁻¹) i j‖ := by rfl

/-- Evaluating `f_t` at `L = L_t` recovers `\bcard_{p,q}(L_t P_t⁻¹)`:
`reweightedObj L_t P_t L_t = (blockCard (L_t * P_t⁻¹) : ℝ≥0∞)`. -/
theorem reweightedObj_self_eq_blockCard {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    reweightedObj L_t P_t L_t = (blockCard (L_t * P_t⁻¹) : ℝ≥0∞) := by
  classical
  rw [reweightedObj_def, blockCard_eq_sum_mask]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reweightedWeight_mul_self]
  by_cases hblk : sigmaBlock (L_t * P_t⁻¹) i j = 0
  · have hpat : blockSupportPattern (L_t * P_t⁻¹) i j ≠ true := by
      rw [ne_eq, blockSupportPattern_apply_eq_true_iff]; exact not_not.mpr hblk
    rw [ite_eq_left hblk, ite_eq_right hpat]
  · have hpat : blockSupportPattern (L_t * P_t⁻¹) i j = true :=
      (blockSupportPattern_apply_eq_true_iff (L_t * P_t⁻¹) i j).mpr hblk
    rw [ite_eq_right hblk, ite_eq_left hpat]

/-- One update step `(L_{t+1}, P_{t+1}) ∈ \argmin_{(L, P)} f_t(L)` of **Algorithm 1
(, `\eqref{eq:relaxed}`)**: `(L_{t+1}, P_{t+1})` is LMI-feasible and minimizes
`reweightedObj L_t P_t L` over all LMI-feasible `(L, P)`. -/
@[expose]
def IsReweightedUpdateStep {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ)
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (L_next : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_next : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) : Prop :=
  (L_next, P_next) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus ∧
    ∀ L' P', (L', P') ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus →
      reweightedObj L_t P_t L_next ≤ reweightedObj L_t P_t L'

/-- **Theorem 5.3, initialization feasibility**: under the standing Section 3
assumptions (`hΦ`, `hΦ₂₂`, `hne`), if `(U_minus, X_minus, X_plus)` are informative for quadratic
stabilization, then there exists an initial LMI-feasible pair `(L₀, P₀)` for Algorithm 1. -/
theorem alg_init_feasible {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty)
    (hinf : IsInformativeForQuadStab Φ B X_plus X_minus U_minus) :
    ∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus := by
  obtain ⟨P₀, L₀, α, hα, β, hβ, hP₀, hLMI⟩ :=
    (isInformativeForQuadStab_iff_exists_stabLMI hΦ hΦ₂₂ hne).mp hinf
  exact ⟨L₀, P₀, hP₀, α, hα, β, hβ, hLMI⟩

/-- Any fixed point `(L_{t-1}, P_{t-1}) = (L_t, P_t) = (L, P)` of Algorithm 1 produces a feedback
gain `K := L P⁻¹` that quadratically stabilizes all consistent systems `A ∈ Σ`. -/
theorem isQuadraticallyStabilizingFor_of_reweighted_fixed_point {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsReweightedUpdateStep p q Φ B X_plus X_minus U_minus L P L P) :
    IsQuadraticallyStabilizingFor B
      (consistentMatrices Φ B X_plus X_minus U_minus) (L * P⁻¹) P := by
  obtain ⟨⟨hP, α, hα, β, hβ, hLMI⟩, _⟩ := hfix
  exact isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI

/-- **Sharp global-optimality criterion for Algorithm 1 fixed points**: if `(L, P)` is a fixed
point of `IsReweightedUpdateStep` and an optimal LMI pair `(L^*, P^*)` satisfies the weighted-norm
comparison `reweightedObj L P L^* ≤ (blockCard (L^* * (P^*)⁻¹) : ℝ≥0∞)`, then `L P⁻¹` is a global
minimizer of `\eqref{eq:min prob}`. -/
theorem reweighted_fixed_point_global_min_of_weighted_le {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsReweightedUpdateStep p q Φ B X_plus X_minus U_minus L P L P)
    {L_opt : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P_opt : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hopt_mem : (L_opt, P_opt) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus)
    (hopt_min : ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
      blockCard (L_opt * P_opt⁻¹) ≤ blockCard K')
    (hwt : reweightedObj L P L_opt ≤ (blockCard (L_opt * P_opt⁻¹) : ℝ≥0∞)) :
    L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
      ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
        blockCard (L * P⁻¹) ≤ blockCard K' := by
  have hK : L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus :=
    ⟨P, isQuadraticallyStabilizingFor_of_reweighted_fixed_point hfix⟩
  refine ⟨hK, fun K' hK' ↦ ?_⟩
  have hle_enn : (blockCard (L * P⁻¹) : ℝ≥0∞) ≤ (blockCard (L_opt * P_opt⁻¹) : ℝ≥0∞) := by
    calc (blockCard (L * P⁻¹) : ℝ≥0∞)
        = reweightedObj L P L := (reweightedObj_self_eq_blockCard L P).symm
      _ ≤ reweightedObj L P L_opt := hfix.2 L_opt P_opt hopt_mem
      _ ≤ (blockCard (L_opt * P_opt⁻¹) : ℝ≥0∞) := hwt
  exact (Nat.cast_le.mp hle_enn).trans (hopt_min K' hK')

/-- In particular, if `(0, P)` is a fixed point of Algorithm 1, then `0 * P⁻¹ = 0` has block
cardinality `0` and is unconditionally a global minimizer of `\eqref{eq:min prob}`. -/
theorem reweighted_fixed_point_zero_global_min {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsReweightedUpdateStep p q Φ B X_plus X_minus U_minus 0 P 0 P) :
    (0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) * P⁻¹ ∈
        feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
      ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
        blockCard ((0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) * P⁻¹) ≤
          blockCard K' := by
  refine ⟨⟨P, isQuadraticallyStabilizingFor_of_reweighted_fixed_point hfix⟩, fun K' _ ↦ ?_⟩
  rw [Matrix.zero_mul, blockCard_zero]
  exact Nat.zero_le _

/-- Positive-homogeneity of the reweighted objective in its second argument `L`: for `0 ≤ c`,
`reweightedObj L_t P_t (c • L) = ENNReal.ofReal c * reweightedObj L_t P_t L`. -/
theorem reweightedObj_smul_right {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    reweightedObj L_t P_t (c • L) = ENNReal.ofReal c * reweightedObj L_t P_t L := by
  rw [reweightedObj_def, reweightedObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, sigmaBlock_smul, norm_smul, Real.norm_of_nonneg hc,
    ENNReal.ofReal_mul hc, mul_left_comm]

/-- Positive-cone scaling invariance of `feasibleStabLMIPairs`: if `0 < c` and `(L, P)` is
LMI-feasible, then `(c • L, c • P)` is also LMI-feasible. -/
theorem mem_feasibleStabLMIPairs_smul {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {c : ℝ} (hc : 0 < c)
    (hLP : (L, P) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus) :
    (c • L, c • P) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus := by
  obtain ⟨hP, α, hα, β, hβ, hLMI⟩ := hLP
  refine ⟨hP.smul hc, c * α, mul_nonneg hc.le hα, c * β, mul_pos hc hβ, ?_⟩
  rw [stabLMI_smul]
  exact hLMI.smul hc.le

/-- **Ill-posedness of unnormalized `IsReweightedUpdateStep`**: if `0` does not quadratically
stabilize `Σ`, then from any LMI-feasible pair `(L_t, P_t)` there exists no minimizer
`(L_next, P_next)` of `reweightedObj L_t P_t` over the unnormalized cone `feasibleStabLMIPairs`.
-/
theorem reweightedUpdateStep_not_exists_of_zero_not_feasible {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hz : 0 ∉ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus)
    {L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (ht : (L_t, P_t) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus) :
    ¬ ∃ L_next P_next,
      IsReweightedUpdateStep p q Φ B X_plus X_minus U_minus L_t P_t L_next P_next := by
  rintro ⟨L_next, P_next, hmem, hmin⟩
  have hL_ne : L_next ≠ 0 := by
    rintro rfl
    obtain ⟨hPnext, α, hα, β, hβ, hLMI⟩ := hmem
    have h0 : (0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) ∈
        feasibleQuadStabGains p q Φ B X_plus X_minus U_minus := by
      refine ⟨P_next, ?_⟩
      simpa only [Matrix.zero_mul] using
        isQuadraticallyStabilizingFor_of_stabLMI hPnext hα hβ hLMI
    exact hz h0
  let _ : Invertible P_t := ht.1.isUnit.invertible
  have hLP_ne : L_next * P_t⁻¹ ≠ 0 := by
    intro h0
    apply hL_ne
    calc L_next = (L_next * P_t⁻¹) * P_t := by
          rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  obtain ⟨i₀, j₀, hij_next⟩ : ∃ i j, sigmaBlock (L_next * P_t⁻¹) i j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hLP_ne (sigmaBlock_ext_iff.mpr hnone)
  have hobj_lt_top : reweightedObj L_t P_t L_next < ⊤ := by
    calc reweightedObj L_t P_t L_next
        ≤ reweightedObj L_t P_t L_t := hmin L_t P_t ht
      _ = (blockCard (L_t * P_t⁻¹) : ℝ≥0∞) := reweightedObj_self_eq_blockCard L_t P_t
      _ < ⊤ := ENNReal.natCast_lt_top _
  have hij_t : sigmaBlock (L_t * P_t⁻¹) i₀ j₀ ≠ 0 := by
    intro ht0
    have hterm_top :
        reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i₀ j₀) *
          ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i₀ j₀‖ = ⊤ := by
      rw [ht0, reweightedWeight_zero, ENNReal.top_mul]
      exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hij_next)).ne'
    have hle_top : ⊤ ≤ reweightedObj L_t P_t L_next := by
      rw [reweightedObj_def, ← hterm_top]
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin ℓ,
          reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i j) *
            ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i j‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
      exact Finset.single_le_sum (f := fun j ↦
          reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i₀ j) *
            ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i₀ j‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
    exact (not_le_of_gt hobj_lt_top) hle_top
  have hobj_pos : 0 < reweightedObj L_t P_t L_next := by
    have hw_pos : 0 < reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i₀ j₀) := by
      rw [reweightedWeight_of_ne_zero hij_t, ENNReal.ofReal_pos, inv_pos, norm_pos_iff]
      exact hij_t
    have hn_pos : 0 < ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i₀ j₀‖ :=
      ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hij_next)
    have hterm_pos :
        0 < reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i₀ j₀) *
          ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i₀ j₀‖ :=
      ENNReal.mul_pos hw_pos.ne' hn_pos.ne'
    refine lt_of_lt_of_le hterm_pos ?_
    rw [reweightedObj_def]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin ℓ,
        reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i j) *
          ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i j‖)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
    exact Finset.single_le_sum (f := fun j ↦
        reweightedWeight (sigmaBlock (L_t * P_t⁻¹) i₀ j) *
          ENNReal.ofReal ‖sigmaBlock (L_next * P_t⁻¹) i₀ j‖)
      (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
  have hsmul : ((1 / 2 : ℝ) • L_next, (1 / 2 : ℝ) • P_next) ∈
      feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus :=
    mem_feasibleStabLMIPairs_smul (by norm_num) hmem
  have hle_half :
      reweightedObj L_t P_t L_next ≤
        ENNReal.ofReal (1 / 2 : ℝ) * reweightedObj L_t P_t L_next := by
    calc reweightedObj L_t P_t L_next
        ≤ reweightedObj L_t P_t ((1 / 2 : ℝ) • L_next) :=
          hmin ((1 / 2 : ℝ) • L_next) ((1 / 2 : ℝ) • P_next) hsmul
      _ = ENNReal.ofReal (1 / 2 : ℝ) * reweightedObj L_t P_t L_next :=
          reweightedObj_smul_right L_t P_t L_next (by norm_num)
  have hreal_le :
      (reweightedObj L_t P_t L_next).toReal ≤
        (1 / 2 : ℝ) * (reweightedObj L_t P_t L_next).toReal := by
    have h := (ENNReal.toReal_le_toReal hobj_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hobj_lt_top.ne)).mpr hle_half
    rwa [ENNReal.toReal_ofReal_mul (1 / 2 : ℝ) _ (by norm_num)] at h
  have hreal_pos : 0 < (reweightedObj L_t P_t L_next).toReal :=
    ENNReal.toReal_pos hobj_pos.ne' hobj_lt_top.ne
  linarith

/-- Under the unnormalized LMI feasible set `feasibleStabLMIPairs`, any fixed point `(L, P)` of
`IsReweightedUpdateStep` must satisfy `L = 0`. -/
theorem reweighted_fixed_point_eq_zero {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsReweightedUpdateStep p q Φ B X_plus X_minus U_minus L P L P) :
    L = 0 := by
  by_contra hL0
  let _ : Invertible P := hfix.1.1.isUnit.invertible
  have hLP0 : L * P⁻¹ ≠ 0 := by
    intro h0
    apply hL0
    calc L = (L * P⁻¹) * P := by
          rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hpos : 0 < blockCard (L * P⁻¹) :=
    Nat.pos_of_ne_zero fun h ↦ hLP0 ((blockCard_eq_zero_iff (L * P⁻¹)).mp h)
  have hsmul : ((1 / 2 : ℝ) • L, (1 / 2 : ℝ) • P) ∈
      feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus :=
    mem_feasibleStabLMIPairs_smul (by norm_num) hfix.1
  have hle :
      (blockCard (L * P⁻¹) : ℝ≥0∞) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * (blockCard (L * P⁻¹) : ℝ≥0∞) := by
    calc (blockCard (L * P⁻¹) : ℝ≥0∞)
        = reweightedObj L P L := (reweightedObj_self_eq_blockCard L P).symm
      _ ≤ reweightedObj L P ((1 / 2 : ℝ) • L) :=
          hfix.2 ((1 / 2 : ℝ) • L) ((1 / 2 : ℝ) • P) hsmul
      _ = ENNReal.ofReal (1 / 2 : ℝ) * reweightedObj L P L :=
          reweightedObj_smul_right L P L (by norm_num)
      _ = ENNReal.ofReal (1 / 2 : ℝ) * (blockCard (L * P⁻¹) : ℝ≥0∞) := by
          rw [reweightedObj_self_eq_blockCard L P]
  have hreal_le : (blockCard (L * P⁻¹) : ℝ) ≤ (1 / 2 : ℝ) * (blockCard (L * P⁻¹) : ℝ) := by
    have h := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))).mpr hle
    rwa [ENNReal.toReal_ofReal_mul (1 / 2 : ℝ) _ (by norm_num), ENNReal.toReal_natCast] at h
  have hreal_pos : (0 : ℝ) < (blockCard (L * P⁻¹) : ℝ) := Nat.cast_pos.mpr hpos
  linarith

/-- **Literal fixed-point optimality under unnormalized `feasibleStabLMIPairs`**: because any fixed
point `(L, P)` of the unnormalized `IsReweightedUpdateStep` necessarily has `L = 0`, its gain
`L * P⁻¹ = 0` is a global minimizer of `\eqref{eq:min prob}`. -/
theorem reweighted_fixed_point_global_min_literal {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsReweightedUpdateStep p q Φ B X_plus X_minus U_minus L P L P) :
    L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
      ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
        blockCard (L * P⁻¹) ≤ blockCard K' := by
  obtain rfl := reweighted_fixed_point_eq_zero hfix
  exact reweighted_fixed_point_zero_global_min hfix

/-- The canonical `β = 1` scale-normalized LMI feasible set for **Corollary 5.2** and **Algorithm
1**: `P.PosDef` and `∃ α ≥ 0, (stabLMI N B P L α 1).PosSemidef`. -/
@[expose]
def feasibleStabLMIPairsUnit {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) :
    Set (Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ ×
      Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :=
  { LP | LP.2.PosDef ∧ ∃ α ≥ (0 : ℝ),
      (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B LP.2 LP.1 α 1).PosSemidef }

/-- Membership characterization of `feasibleStabLMIPairsUnit`. -/
@[grind =]
lemma mem_feasibleStabLMIPairsUnit_iff {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {LP : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ ×
      Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ} :
    LP ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus ↔
      LP.2.PosDef ∧ ∃ α ≥ (0 : ℝ),
        (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B LP.2 LP.1 α 1).PosSemidef :=
  Iff.rfl

/-- Every normalized (`β = 1`) LMI-feasible pair belongs to `feasibleStabLMIPairs`. -/
theorem feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) :
    feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus ⊆
      feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus := by
  rintro ⟨L, P⟩ ⟨hP, α, hα, hLMI⟩
  exact ⟨hP, α, hα, 1, zero_lt_one, hLMI⟩

/-- A pair `(L, P)` belongs to `feasibleStabLMIPairs` if and only if some positive scalar multiple
`(c • L, c • P)` belongs to the `β = 1` normalized feasible set `feasibleStabLMIPairsUnit`. -/
theorem mem_feasibleStabLMIPairs_iff_exists_smul_unit {k ℓ : ℕ} {T : Type*} [Fintype T]
    {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ} :
    (L, P) ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus ↔
      ∃ c > (0 : ℝ), (c • L, c • P) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus := by
  constructor
  · rintro ⟨hP, α, hα, β, hβ, hLMI⟩
    have hβinv : 0 < β⁻¹ := inv_pos.mpr hβ
    refine ⟨β⁻¹, hβinv, hP.smul hβinv, β⁻¹ * α, mul_nonneg hβinv.le hα, ?_⟩
    rw [← inv_mul_cancel₀ hβ.ne', stabLMI_smul]
    exact hLMI.smul hβinv.le
  · rintro ⟨c, hc, hPc, α, hα, hLMI⟩
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
    have hP : P.PosDef := by
      simpa only [inv_smul_smul₀ hc.ne'] using hPc.smul hcinv
    refine ⟨hP, c⁻¹ * α, mul_nonneg hcinv.le hα, c⁻¹, hcinv, ?_⟩
    have hLMI' :
        (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B (c⁻¹ • (c • P))
          (c⁻¹ • (c • L)) (c⁻¹ * α) (c⁻¹ * 1)).PosSemidef := by
      rw [stabLMI_smul]
      exact hLMI.smul hcinv.le
    simpa only [inv_smul_smul₀ hc.ne', mul_one] using hLMI'

private lemma smul_mul_smul_inv_eq {m n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : c ≠ 0) (L : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsUnit P) :
    (c • L) * (c • P)⁻¹ = L * P⁻¹ := by
  let _ : Invertible P := hP.invertible
  have hPinv : (c • P)⁻¹ = c⁻¹ • P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_inv_of_invertible]
  rw [hPinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **Normalized Corollary 5.2, objective-set coincidence**: under `hΦ`,
`hΦ₂₂`, and `hne`, the set of achievable block cardinalities in `\eqref{eq:min prob}` coincides with
the set of `\bcard_{p,q}(L P⁻¹)` over the `β = 1` normalized feasible set
`feasibleStabLMIPairsUnit`. -/
theorem cor_alt_unit_image_eq {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    blockCard '' feasibleQuadStabGains p q Φ B X_plus X_minus U_minus =
      (fun LP ↦ blockCard (LP.1 * LP.2⁻¹)) ''
        feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus := by
  rw [cor_alt_image_eq p q hΦ hΦ₂₂ hne]
  ext s
  constructor
  · rintro ⟨⟨L, P⟩, hLP, rfl⟩
    obtain ⟨c, hc, hunit⟩ := mem_feasibleStabLMIPairs_iff_exists_smul_unit.mp hLP
    refine ⟨(c • L, c • P), hunit, ?_⟩
    dsimp only
    rw [smul_mul_smul_inv_eq hc.ne' L hLP.1.isUnit]
  · rintro ⟨LP, hunit, rfl⟩
    exact ⟨LP,
      feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus hunit,
      rfl⟩

/-- **Normalized Corollary 5.2, optimal-value coincidence**: under `hΦ`,
`hΦ₂₂`, and `hne`, the infimum of `\bcard_{p,q}(K)` in `\eqref{eq:min prob}` equals the infimum
of `\bcard_{p,q}(L P⁻¹)` over `feasibleStabLMIPairsUnit`. -/
theorem cor_alt_unit_min_eq {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    minBlockCardQuadStab p q Φ B X_plus X_minus U_minus =
      sInf ((fun LP ↦ blockCard (LP.1 * LP.2⁻¹)) ''
        feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus) := by
  rw [minBlockCardQuadStab, cor_alt_unit_image_eq p q hΦ hΦ₂₂ hne]

/-- **Normalized Corollary 5.2, minimizer equivalence**: under `hΦ`, `hΦ₂₂`,
and `hne`, `(L, P)` is a global minimizer over `feasibleStabLMIPairsUnit` if and only if
`(L, P) ∈ feasibleStabLMIPairsUnit` and `K := L P⁻¹` is a global minimizer of
`\eqref{eq:min prob}`. -/
theorem cor_alt_unit_minimizer_iff {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty)
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    ((L, P) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus ∧
      ∀ L' P', (L', P') ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus →
        blockCard (L * P⁻¹) ≤ blockCard (L' * P'⁻¹)) ↔
      ((L, P) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus ∧
        L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
        ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
          blockCard (L * P⁻¹) ≤ blockCard K') := by
  refine and_congr_right fun hLP ↦ ?_
  have hLP_cone :=
    feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus hLP
  obtain ⟨hP, α, hα, β, hβ, hLMI⟩ := hLP_cone
  have hK : L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus :=
    ⟨P, isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI⟩
  refine ⟨fun hopt ↦ ⟨hK, fun K' ⟨P', hKP'⟩ ↦ ?_⟩, fun ⟨_, hopt⟩ L' P' hunit' ↦ ?_⟩
  · obtain ⟨hP', α', hα', β', hβ', hLMI'⟩ :=
      (isQuadraticallyStabilizingFor_iff_exists_stabLMI hΦ hΦ₂₂ hne K' P').mp hKP'
    have hmem' : (K' * P', P') ∈ feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus :=
      ⟨hP', α', hα', β', hβ', hLMI'⟩
    obtain ⟨c, hc, hunit'⟩ := mem_feasibleStabLMIPairs_iff_exists_smul_unit.mp hmem'
    let _ : Invertible P' := hP'.isUnit.invertible
    have hrew : (c • (K' * P')) * (c • P')⁻¹ = K' := by
      rw [smul_mul_smul_inv_eq hc.ne' (K' * P') hP'.isUnit, Matrix.mul_assoc,
        Matrix.mul_inv_of_invertible, Matrix.mul_one]
    simpa only [hrew] using hopt (c • (K' * P')) (c • P') hunit'
  · obtain ⟨hP', α', hα', hLMI'⟩ := hunit'
    exact hopt (L' * P'⁻¹)
      ⟨P', isQuadraticallyStabilizingFor_of_stabLMI hP' hα' zero_lt_one hLMI'⟩

/-- One normalized (`β = 1`) update step `(L_{t+1}, P_{t+1}) ∈ \argmin_{(L, P)} f_t(L)` of
**Algorithm 1 (, `\eqref{eq:relaxed}`)**: `(L_{t+1}, P_{t+1})` belongs to
`feasibleStabLMIPairsUnit` and minimizes `reweightedObj L_t P_t L` over all pairs in
`feasibleStabLMIPairsUnit`. -/
@[expose]
def IsNormalizedReweightedUpdateStep {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ)
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (L_next : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_next : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) : Prop :=
  (L_next, P_next) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus ∧
    ∀ L' P', (L', P') ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus →
      reweightedObj L_t P_t L_next ≤ reweightedObj L_t P_t L'

/-- Definitional expansion of `IsNormalizedReweightedUpdateStep`. -/
lemma isNormalizedReweightedUpdateStep_def {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ)
    (L_t : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_t : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (L_next : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (P_next : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    IsNormalizedReweightedUpdateStep p q Φ B X_plus X_minus U_minus L_t P_t L_next P_next =
      ((L_next, P_next) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus ∧
        ∀ L' P', (L', P') ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus →
          reweightedObj L_t P_t L_next ≤ reweightedObj L_t P_t L') := rfl

/-- **Normalized initialization feasibility**: under `hΦ`, `hΦ₂₂`, and `hne`, if data are
informative for quadratic stabilization, then `feasibleStabLMIPairsUnit` is nonempty. -/
theorem alg_unit_init_feasible {k ℓ : ℕ} {T : Type*} [Fintype T]
    (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty)
    (hinf : IsInformativeForQuadStab Φ B X_plus X_minus U_minus) :
    ∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus := by
  obtain ⟨L₀, P₀, hmem⟩ := alg_init_feasible p q hΦ hΦ₂₂ hne hinf
  obtain ⟨c, _, hunit⟩ := mem_feasibleStabLMIPairs_iff_exists_smul_unit.mp hmem
  exact ⟨c • L₀, c • P₀, hunit⟩

/-- Any fixed point `(L, P)` of `IsNormalizedReweightedUpdateStep` yields a feedback gain
`K := L P⁻¹` that quadratically stabilizes all consistent systems `A ∈ Σ`. -/
theorem isQuadraticallyStabilizingFor_of_normalized_reweighted_fixed_point
    {k ℓ : ℕ} {T : Type*} [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsNormalizedReweightedUpdateStep p q Φ B X_plus X_minus U_minus L P L P) :
    IsQuadraticallyStabilizingFor B
      (consistentMatrices Φ B X_plus X_minus U_minus) (L * P⁻¹) P := by
  obtain ⟨hP, α, hα, β, hβ, hLMI⟩ :=
    feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs p q Φ B X_plus X_minus U_minus hfix.1
  exact isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI

/-- **Sharp global-optimality criterion for normalized Algorithm 1 fixed points**: if `(L, P)` is
a fixed point of `IsNormalizedReweightedUpdateStep` and an optimal normalized pair `(L^*, P^*)`
satisfies `reweightedObj L P L^* ≤ (blockCard (L^* * (P^*)⁻¹) : ℝ≥0∞)`, then `L P⁻¹` is a global
minimizer of `\eqref{eq:min prob}`. -/
theorem normalized_reweighted_fixed_point_global_min_of_weighted_le
    {k ℓ : ℕ} {T : Type*} [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsNormalizedReweightedUpdateStep p q Φ B X_plus X_minus U_minus L P L P)
    {L_opt : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {P_opt : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hopt_mem : (L_opt, P_opt) ∈ feasibleStabLMIPairsUnit p q Φ B X_plus X_minus U_minus)
    (hopt_min : ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
      blockCard (L_opt * P_opt⁻¹) ≤ blockCard K')
    (hwt : reweightedObj L P L_opt ≤ (blockCard (L_opt * P_opt⁻¹) : ℝ≥0∞)) :
    L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
      ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
        blockCard (L * P⁻¹) ≤ blockCard K' := by
  have hK : L * P⁻¹ ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus :=
    ⟨P, isQuadraticallyStabilizingFor_of_normalized_reweighted_fixed_point hfix⟩
  refine ⟨hK, fun K' hK' ↦ ?_⟩
  have hle_enn : (blockCard (L * P⁻¹) : ℝ≥0∞) ≤ (blockCard (L_opt * P_opt⁻¹) : ℝ≥0∞) := by
    calc (blockCard (L * P⁻¹) : ℝ≥0∞)
        = reweightedObj L P L := (reweightedObj_self_eq_blockCard L P).symm
      _ ≤ reweightedObj L P L_opt := hfix.2 L_opt P_opt hopt_mem
      _ ≤ (blockCard (L_opt * P_opt⁻¹) : ℝ≥0∞) := hwt
  exact (Nat.cast_le.mp hle_enn).trans (hopt_min K' hK')

/-- In particular, if `(0, P)` is a fixed point of `IsNormalizedReweightedUpdateStep`, then
`0 * P⁻¹ = 0` has block cardinality `0` and is unconditionally a global minimizer of
`\eqref{eq:min prob}`. -/
theorem normalized_reweighted_fixed_point_zero_global_min
    {k ℓ : ℕ} {T : Type*} [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hfix : IsNormalizedReweightedUpdateStep p q Φ B X_plus X_minus U_minus 0 P 0 P) :
    (0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) * P⁻¹ ∈
        feasibleQuadStabGains p q Φ B X_plus X_minus U_minus ∧
      ∀ K', K' ∈ feasibleQuadStabGains p q Φ B X_plus X_minus U_minus →
        blockCard ((0 : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) * P⁻¹) ≤
          blockCard K' := by
  refine ⟨⟨P, isQuadraticallyStabilizingFor_of_normalized_reweighted_fixed_point hfix⟩,
    fun K' _ ↦ ?_⟩
  rw [Matrix.zero_mul, blockCard_zero]
  exact Nat.zero_le _

end ReweightedOptimization

end Papers.arxiv_2207_14770
