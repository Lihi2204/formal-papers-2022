/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03757.JacobiAndMeans

/-!
# Weighted `ℓ¹` Convergence of Randomized and Greedy Relaxation

Formalization of the weighted `ℓ¹` contraction framework (Section 3, , lines
637–795) from Andreas Frommer and Daniel B. Szyld, *On the Convergence of Randomized and Greedy
Relaxation Schemes for Solving Nonsingular Linear Systems of Equations* (`arXiv:2209.03757`).

## Main declarations

* `weightedL1OpNorm_eq_sup'`, `weightedL1VecNorm_precondResidual_relaxStep_le`,
  `one_sub_weightedL1ColSum_pos`, `one_le_inv_one_sub_weightedL1ColSum`,
  `inv_sum_inv_one_sub_weightedL1ColSum_pos`, `inv_sum_inv_one_sub_weightedL1ColSum_le_one`:
  weighted `ℓ¹` operator norm formula, single-step contraction (`\eqref{basic_inequality:eq}`), and
  column-sum slack bounds.
* `weightedL1RandAlpha_pos`, `weightedL1RandAlpha_le_opt`, `weightedL1RandAlpha_opt_eq`,
  `sum_mul_weightedL1VecNorm_precondResidual_relaxStep_le`, `condExp_randRelaxIter_weightedL1_le`,
  `integral_randRelaxIter_weightedL1_le`, `condExp_randRelaxIter_randChoiceMeasure_weightedL1_le`,
  `integral_randRelaxIter_randChoiceMeasure_weightedL1_le`,
  `integral_randRelaxIter_opt_weightedL1_le`: randomized relaxation convergence and optimal
  sampling probabilities (`\ref{H_conv:thm}`(i)).
* `weightedL1GreedyAlpha_pos`, `weightedL1GreedyAlpha_le_opt`, `weightedL1GreedyAlpha_opt_eq`,
  `weightedL1VecNorm_precondResidual_le_of_isWeightedPrecondGreedy`,
  `weightedL1VecNorm_precondResidual_greedyPrecondSeq_le`,
  `weightedL1VecNorm_precondResidual_opt_le_of_isWeightedPrecondGreedy`,
  `weightedL1VecNorm_precondResidual_greedyPrecondSeq_opt_le`: greedy relaxation convergence and
  optimal greedy weights (`\ref{H_conv:thm}`(ii)).
* `limsup_norm_sub_rpow_inv_le_of_weightedL1_bound`,
  `limsup_norm_sub_rpow_inv_greedyPrecondSeq_le`, `weightedL1RandAlpha_uniform_eq`,
  `weightedL1GreedyAlpha_self_eq`, `weightedL1GreedyAlpha_one_eq`,
  `weightedL1GreedyAlpha_one_le_opt`, `exists_weightedL1GreedyAlpha_one_lt_and_gt_uniform`: $R_1$
  root-convergence factor bound and uniform vs. standard greedy rate comparisons.

## Formalization notes

* In the proof of Theorem `\ref{H_conv:thm}`(ii) (`randomized_greedy_rev.tex`:734), the subscript
  in the denominator inside `\min_{j=1}^n` prints `\gamma_i` instead of `\gamma_j` (and `r^k`
  for `\hat r^k`); the theorem statement itself (lines 686–699) is unaffected.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal Topology

/-! ### 1. Weighted `ℓ¹` operator norm formula, single-step contraction, and slack bounds -/

section SingleStepAndParameters

/-- Supremum column-sum formula for the weighted `ℓ¹` operator norm on a nonempty finite index
type with nonnegative weights. -/
theorem weightedL1OpNorm_eq_sup' {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (A : Matrix ι ι E) :
    weightedL1OpNorm u A =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u j)⁻¹ * ∑ i, u i * ‖A i j‖) := by
  have hcol : (fun j ↦ (u j)⁻¹ * ∑ i, u i * ‖A i j‖) = weightedL1ColSum u A :=
    funext fun j ↦ (weightedL1ColSum_def u A j).symm
  rw [hcol]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (weightedL1ColSum u A)
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (weightedL1ColSum u A) :=
    hj₀ ▸ weightedL1ColSum_nonneg hu A j₀
  refine le_antisymm ((weightedL1OpNorm_le_iff u A).mpr ⟨hsup_nn, fun j ↦
    Finset.le_sup' (weightedL1ColSum u A) (Finset.mem_univ j)⟩) ?_
  rw [hj₀]
  exact weightedL1ColSum_le_weightedL1OpNorm u A j₀

/-- Single-step weighted `ℓ¹` inequality for the preconditioned residual under one coordinate
relaxation step at coordinate `i`, for strictly positive weights `u`. -/
theorem weightedL1VecNorm_precondResidual_relaxStep_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [SeminormedCommRing 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) (H : Matrix ι ι 𝕜) (c : ι → 𝕜) (i : ι) (x : ι → 𝕜) :
    weightedL1VecNorm u (precondResidual H c (relaxStep H c i x)) ≤
      weightedL1VecNorm u (precondResidual H c x) -
        (1 - weightedL1ColSum u H i) * u i * ‖precondResidual H c x i‖ := by
  let r := precondResidual H c x
  let r' := precondResidual H c (relaxStep H c i x)
  have hr'_self : u i * ‖r' i‖ ≤ ‖r i‖ * (u i * ‖H i i‖) := by
    have hstep : r' i = r i * H i i := by
      simpa only [r', r, ↓reduceIte] using precondResidual_relaxStep_apply H c i i x
    exact (mul_le_mul_of_nonneg_left (hstep ▸ norm_mul_le _ _) (hu i).le).trans_eq (by ring)
  have hr'_ne : ∀ l ∈ Finset.univ.erase i,
      u l * ‖r' l‖ ≤ u l * ‖r l‖ + ‖r i‖ * (u l * ‖H l i‖) := fun l hl ↦ by
    have hstep : r' l = r l + r i * H l i := by
      dsimp only [r', r]; rw [precondResidual_relaxStep_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h (Finset.mem_erase.mp hl).1
    exact (mul_le_mul_of_nonneg_left (hstep ▸ (norm_add_le _ _).trans
      (add_le_add_right (norm_mul_le _ _) _)) (hu l).le).trans_eq (by ring)
  have hsum_ne : ∑ l ∈ Finset.univ.erase i, u l * ‖r' l‖ ≤
      ∑ l ∈ Finset.univ.erase i, u l * ‖r l‖ +
        ‖r i‖ * ∑ l ∈ Finset.univ.erase i, u l * ‖H l i‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hr'_ne
  have hcol : u i * ‖H i i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖H l i‖ =
      u i * weightedL1ColSum u H i := by
    rw [Finset.add_sum_erase Finset.univ (fun l ↦ u l * ‖H l i‖) (Finset.mem_univ i),
      mul_weightedL1ColSum_eq (hu i).ne' H]
  have hr_split : u i * ‖r i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖r l‖ =
      weightedL1VecNorm u r := by
    rw [weightedL1VecNorm_def,
      Finset.add_sum_erase Finset.univ (fun l ↦ u l * ‖r l‖) (Finset.mem_univ i)]
  have htot : weightedL1VecNorm u r' = u i * ‖r' i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖r' l‖ := by
    rw [weightedL1VecNorm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  calc weightedL1VecNorm u r'
      = u i * ‖r' i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖r' l‖ := htot
    _ ≤ ‖r i‖ * (u i * ‖H i i‖) +
          (∑ l ∈ Finset.univ.erase i, u l * ‖r l‖ +
            ‖r i‖ * ∑ l ∈ Finset.univ.erase i, u l * ‖H l i‖) := add_le_add hr'_self hsum_ne
    _ = (u i * ‖r i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖r l‖) -
          u i * ‖r i‖ + ‖r i‖ * (u i * ‖H i i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖H l i‖) := by
        ring
    _ = weightedL1VecNorm u r - u i * ‖r i‖ + ‖r i‖ * (u i * weightedL1ColSum u H i) := by
        rw [hr_split, hcol]
    _ = weightedL1VecNorm u r - (1 - weightedL1ColSum u H i) * u i * ‖r i‖ := by ring

section Parameters

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]

/-- When `weightedL1OpNorm u H < 1`, every weighted column sum slack `1 - weightedL1ColSum u H j`
is strictly positive. -/
theorem one_sub_weightedL1ColSum_pos {u : ι → ℝ} {H : Matrix ι ι E}
    (hH : weightedL1OpNorm u H < 1) (j : ι) : 0 < 1 - weightedL1ColSum u H j :=
  sub_pos.mpr (((weightedL1OpNorm_lt_iff u H).mp hH).2 j)

/-- When `0 ≤ u` and `weightedL1OpNorm u H < 1`, each reciprocal slack
`(1 - weightedL1ColSum u H j)⁻¹` is at least `1`. -/
theorem one_le_inv_one_sub_weightedL1ColSum {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {H : Matrix ι ι E}
    (hH : weightedL1OpNorm u H < 1) (j : ι) : 1 ≤ (1 - weightedL1ColSum u H j)⁻¹ :=
  (one_le_inv₀ (one_sub_weightedL1ColSum_pos hH j)).mpr
    (sub_le_self 1 (weightedL1ColSum_nonneg hu H j))

/-- On a nonempty index type with `weightedL1OpNorm u H < 1`, the reciprocal sum of reciprocal
slacks `(∑ j, (1 - weightedL1ColSum u H j)⁻¹)⁻¹` is strictly positive. -/
theorem inv_sum_inv_one_sub_weightedL1ColSum_pos [Nonempty ι] {u : ι → ℝ} {H : Matrix ι ι E}
    (hH : weightedL1OpNorm u H < 1) : 0 < (∑ j, (1 - weightedL1ColSum u H j)⁻¹)⁻¹ :=
  inv_pos.mpr (Finset.sum_pos
    (fun j _ ↦ inv_pos.mpr (one_sub_weightedL1ColSum_pos hH j)) Finset.univ_nonempty)

/-- On a nonempty index type with `0 ≤ u` and `weightedL1OpNorm u H < 1`, the optimal contraction
parameter `(∑ j, (1 - weightedL1ColSum u H j)⁻¹)⁻¹` is at most `1`. -/
theorem inv_sum_inv_one_sub_weightedL1ColSum_le_one [Nonempty ι] {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) {H : Matrix ι ι E} (hH : weightedL1OpNorm u H < 1) :
    (∑ j, (1 - weightedL1ColSum u H j)⁻¹)⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  calc (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    _ = ∑ _j : ι, (1 : ℝ) := by simp
    _ ≤ ∑ j : ι, (1 - weightedL1ColSum u H j)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ one_le_inv_one_sub_weightedL1ColSum hu hH j

end Parameters

end SingleStepAndParameters

/-! ### 2. Convergence of randomized and greedy relaxation under `‖H‖_{1,u} < 1` -/

section WeightedL1Convergence

section Randomized

/-- Positivity of the randomized weighted `ℓ¹` contraction factor
`α = min_j (p j / γ j)` when `0 < p` and `weightedL1OpNorm u H < 1`. -/
theorem weightedL1RandAlpha_pos {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} {H : Matrix ι ι E} (hH : weightedL1OpNorm u H < 1) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j) :=
  (Finset.lt_inf'_iff _).mpr fun j _ ↦
    div_pos (hp j) (inv_pos.mpr (one_sub_weightedL1ColSum_pos hH j))

/-- Optimality upper bound for the randomized weighted `ℓ¹` contraction factor:
`min_j (p j / γ j) ≤ (∑ j, γ j)⁻¹` whenever `∑ i, p i = 1` and `weightedL1OpNorm u H < 1`. -/
theorem weightedL1RandAlpha_le_opt {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} {H : Matrix ι ι E} (hH : weightedL1OpNorm u H < 1) {p : ι → ℝ}
    (hp1 : ∑ i, p i = 1) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j) ≤ (∑ j, γ j)⁻¹ := by
  intro γ
  have h := inf_mul_le_sum_div_sum_inv (γ := p) (one_sub_weightedL1ColSum_pos hH)
  simp only [hp1, one_div] at h
  have hfn : (fun j ↦ p j / γ j) = fun j ↦ p j * (1 - weightedL1ColSum u H j) :=
    funext fun j ↦ div_inv_eq_mul _ _
  simpa only [hfn, inv_inv] using h

/-- Optimality attainment for the randomized weighted `ℓ¹` contraction factor at
`pOpt i = γ i / ∑ j, γ j` when `weightedL1OpNorm u H < 1`. -/
theorem weightedL1RandAlpha_opt_eq {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} {H : Matrix ι ι E} (hH : weightedL1OpNorm u H < 1) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let pOpt : ι → ℝ := fun i ↦ γ i / ∑ j, γ j
    (∀ i, 0 < pOpt i) ∧ ∑ i, pOpt i = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pOpt j / γ j) = (∑ j, γ j)⁻¹ := by
  intro γ pOpt
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ inv_pos.mpr (one_sub_weightedL1ColSum_pos hH j)
  have hsum_pos : 0 < ∑ j, γ j := Finset.sum_pos (fun j _ ↦ hγ_pos j) Finset.univ_nonempty
  refine ⟨fun i ↦ div_pos (hγ_pos i) hsum_pos, ?_, ?_⟩
  · simp only [pOpt, ← Finset.sum_div, div_self hsum_pos.ne']
  · have hconst : (fun j ↦ pOpt j / γ j) = fun _ ↦ (∑ j, γ j)⁻¹ := funext fun j ↦ by
      dsimp only [pOpt]; rw [div_div, mul_comm, ← div_div, div_self (hγ_pos j).ne', one_div]
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    rw [hconst]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ j₀))
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)

/-- Pointwise weighted-`ℓ¹` one-step expected contraction:
`∑ i, p i * ‖r̂(relaxStep H c i x)‖_{1,u} ≤ (1 - α) * ‖r̂(x)‖_{1,u}` where
`α = min_j (p j / γ j)`. -/
theorem sum_mul_weightedL1VecNorm_precondResidual_relaxStep_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) (H : Matrix ι ι 𝕜) (c : ι → 𝕜) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (x : ι → 𝕜) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    ∑ i : ι, p i * weightedL1VecNorm u (precondResidual H c (relaxStep H c i x)) ≤
      (1 - α) * weightedL1VecNorm u (precondResidual H c x) := by
  intro γ α
  let r := precondResidual H c x
  have hstep : ∀ i : ι, p i * weightedL1VecNorm u (precondResidual H c (relaxStep H c i x)) ≤
      p i * weightedL1VecNorm u r - (p i / γ i) * (u i * ‖r i‖) := fun i ↦
    (mul_le_mul_of_nonneg_left (weightedL1VecNorm_precondResidual_relaxStep_le hu H c i x)
      (hp0 i)).trans_eq (by dsimp only [γ]; rw [mul_sub, div_inv_eq_mul]; ring)
  have hinf : α * weightedL1VecNorm u r ≤ ∑ i : ι, (p i / γ i) * (u i * ‖r i‖) := by
    rw [weightedL1VecNorm_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j ↦ p j / γ j) (Finset.mem_univ i))
      (mul_nonneg (hu i).le (norm_nonneg (r i)))
  calc ∑ i : ι, p i * weightedL1VecNorm u (precondResidual H c (relaxStep H c i x))
      ≤ ∑ i : ι, (p i * weightedL1VecNorm u r - (p i / γ i) * (u i * ‖r i‖)) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (∑ i : ι, p i) * weightedL1VecNorm u r - ∑ i : ι, (p i / γ i) * (u i * ‖r i‖) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ ≤ (1 - α) * weightedL1VecNorm u r := by rw [hp1]; linarith

/-- Conditional expectation bound for randomized relaxation:
`P[‖r̂^{k+1}‖_{1,u} | ℱ_k] ≤ᵐ[P] (1 - α) * ‖r̂^k‖_{1,u}`. -/
theorem condExp_randRelaxIter_weightedL1_le
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {u : ι → ℝ} (hu : ∀ j, 0 < u j) (H : Matrix ι ι 𝕜) (c x₀ : ι → 𝕜)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {ξ : ℕ → Ω → ι}
    (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    P[fun ω ↦ weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ (k + 1) ω)) |
        relaxPrefixFiltration ξ k] ≤ᵐ[P]
      fun ω ↦ (1 - α) * weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ k ω)) :=
  (condExp_randRelaxIter_eq hp0 hp1 hξ hIndep hLaw H c x₀ k
      (fun y ↦ weightedL1VecNorm u (precondResidual H c y))).mono fun _ hω ↦
    hω.le.trans (sum_mul_weightedL1VecNorm_precondResidual_relaxStep_le hu H c hp0 hp1 _)

/-- Unconditional expectation contraction bound for randomized relaxation:
`𝔼[‖r̂^k‖_{1,u}] ≤ (1 - α)^k * ‖r̂^0‖_{1,u}`. -/
theorem integral_randRelaxIter_weightedL1_le
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜}
    (hH : weightedL1OpNorm u H < 1) (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    ∫ ω, weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ k ω)) ∂P ≤
      (1 - α) ^ k * weightedL1VecNorm u (precondResidual H c x₀) := by
  intro γ α
  have hα_le : α ≤ 1 :=
    (weightedL1RandAlpha_le_opt hH hp1).trans
      (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun i ↦ (hu i).le) hH)
  exact integral_randRelaxIter_le_pow hp0 hp1 hξ hIndep hLaw H c x₀
    (fun y ↦ weightedL1VecNorm u (precondResidual H c y)) (sub_nonneg.mpr hα_le)
    (sum_mul_weightedL1VecNorm_precondResidual_relaxStep_le hu H c hp0 hp1) k

/-- Conditional expectation bound specialized to the canonical i.i.d. product measure
`randChoiceMeasure`. -/
theorem condExp_randRelaxIter_randChoiceMeasure_weightedL1_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) (H : Matrix ι ι 𝕜) (c x₀ : ι → 𝕜) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    let ξ : ℕ → (ℕ → ι) → ι := fun n ω ↦ ω n
    (randChoiceMeasure p hp0 hp1)[fun ω ↦
        weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ (k + 1) ω)) |
        relaxPrefixFiltration ξ k] ≤ᵐ[randChoiceMeasure p hp0 hp1]
      fun ω ↦ (1 - α) * weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ k ω)) :=
  condExp_randRelaxIter_weightedL1_le hu H c x₀ hp0 hp1 measurable_pi_apply
    (iIndepFun_randChoiceMeasure p hp0 hp1) (map_eval_randChoiceMeasure p hp0 hp1) k

/-- Unconditional expectation contraction bound specialized to the canonical i.i.d. product measure
`randChoiceMeasure`. -/
theorem integral_randRelaxIter_randChoiceMeasure_weightedL1_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    let ξ : ℕ → (ℕ → ι) → ι := fun n ω ↦ ω n
    ∫ ω, weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ k ω))
        ∂(randChoiceMeasure p hp0 hp1) ≤
      (1 - α) ^ k * weightedL1VecNorm u (precondResidual H c x₀) :=
  integral_randRelaxIter_weightedL1_le hu hH c x₀ hp0 hp1 measurable_pi_apply
    (iIndepFun_randChoiceMeasure p hp0 hp1) (map_eval_randChoiceMeasure p hp0 hp1) k

/-- Unconditional expectation contraction bound at the optimal sampling distribution
`pOpt i = γ i / ∑ j, γ j`, attaining the contraction factor `1 - (∑ j, γ j)⁻¹`. -/
theorem integral_randRelaxIter_opt_weightedL1_le
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜}
    (hH : weightedL1OpNorm u H < 1) (c x₀ : ι → 𝕜) {ξ : ℕ → Ω → ι}
    (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
      let pOpt : ι → ℝ := fun i ↦ γ i / ∑ j, γ j
      have hOpt := weightedL1RandAlpha_opt_eq hH
      ∀ n, P.map (ξ n) = (probVecPMF pOpt (fun i ↦ (hOpt.1 i).le) hOpt.2.1).toMeasure)
    (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    ∫ ω, weightedL1VecNorm u (precondResidual H c (randRelaxIter H c ξ x₀ k ω)) ∂P ≤
      (1 - (∑ j, γ j)⁻¹) ^ k * weightedL1VecNorm u (precondResidual H c x₀) := by
  intro γ
  have hOpt := weightedL1RandAlpha_opt_eq hH
  have h := integral_randRelaxIter_weightedL1_le hu hH c x₀
    (fun i ↦ (hOpt.1 i).le) hOpt.2.1 hξ hIndep hLaw k
  dsimp only at h
  rwa [hOpt.2.2] at h

end Randomized

section Greedy

/-- Positivity of the greedy weighted `ℓ¹` contraction factor `min_j (π j / γ j)` when `0 < u`,
`0 < β`, and `weightedL1OpNorm u H < 1`. -/
theorem weightedL1GreedyAlpha_pos {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι E}
    (hH : weightedL1OpNorm u H < 1) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j) := by
  have hden : 0 < ∑ l : ι, u l / β l :=
    Finset.sum_pos (fun l _ ↦ div_pos (hu l) (hβ l)) Finset.univ_nonempty
  exact weightedL1RandAlpha_pos hH fun j ↦ div_pos (div_pos (hu j) (hβ j)) hden

/-- Optimality upper bound for the greedy weighted `ℓ¹` contraction factor:
`min_j (π j / γ j) ≤ (∑ j, γ j)⁻¹` where `π j = (u j / β j) / ∑ l, (u l / β l)`. -/
theorem weightedL1GreedyAlpha_le_opt {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι E}
    (hH : weightedL1OpNorm u H < 1) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j) ≤ (∑ j, γ j)⁻¹ := by
  intro γ π
  have hden : 0 < ∑ l : ι, u l / β l :=
    Finset.sum_pos (fun l _ ↦ div_pos (hu l) (hβ l)) Finset.univ_nonempty
  have hsum1 : ∑ j : ι, π j = 1 := by simp only [π, ← Finset.sum_div, div_self hden.ne']
  exact weightedL1RandAlpha_le_opt hH hsum1

/-- Optimality attainment for the greedy weighted `ℓ¹` contraction factor at
`βOpt j = u j / γ j`. -/
theorem weightedL1GreedyAlpha_opt_eq {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι E}
    (hH : weightedL1OpNorm u H < 1) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let βOpt : ι → ℝ := fun j ↦ u j / γ j
    let πOpt : ι → ℝ := fun j ↦ (u j / βOpt j) / ∑ l, (u l / βOpt l)
    (∀ j, 0 < βOpt j) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ πOpt j / γ j) = (∑ j, γ j)⁻¹ := by
  intro γ βOpt πOpt
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ inv_pos.mpr (one_sub_weightedL1ColSum_pos hH j)
  have hπ_eq : πOpt = fun j ↦ γ j / ∑ l, γ l := funext fun j ↦ by
    dsimp only [πOpt, βOpt]
    have hdiv : ∀ l : ι, u l / (u l / γ l) = γ l := fun l ↦ by
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self (hu l).ne', mul_one]
    simp_rw [hdiv]
  refine ⟨fun j ↦ div_pos (hu j) (hγ_pos j), ?_⟩
  rw [hπ_eq]
  exact (weightedL1RandAlpha_opt_eq hH).2.2

/-- Deterministic weighted `ℓ¹` convergence bound for any relaxation sequence `x` governed by
the weighted preconditioned greedy pick rule `IsWeightedPrecondGreedy H c β idx x`. -/
theorem weightedL1VecNorm_precondResidual_le_of_isWeightedPrecondGreedy
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c : ι → 𝕜) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {idx : ℕ → ι} {x : ℕ → ι → 𝕜}
    (hseq : IsRelaxSeq H c idx x) (hgr : IsWeightedPrecondGreedy H c β idx x) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j)
    weightedL1VecNorm u (precondResidual H c (x k)) ≤
      (1 - αGr) ^ k * weightedL1VecNorm u (precondResidual H c (x 0)) := by
  intro γ π αGr
  have hα_le : αGr ≤ 1 :=
    (weightedL1GreedyAlpha_le_opt hu hH hβ).trans
      (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun j ↦ (hu j).le) hH)
  have h1α : 0 ≤ 1 - αGr := sub_nonneg.mpr hα_le
  have hden : 0 < ∑ l : ι, u l / β l :=
    Finset.sum_pos (fun l _ ↦ div_pos (hu l) (hβ l)) Finset.univ_nonempty
  have hstep : ∀ m : ℕ, weightedL1VecNorm u (precondResidual H c (x (m + 1))) ≤
      (1 - αGr) * weightedL1VecNorm u (precondResidual H c (x m)) := fun m ↦ by
    let i := idx m
    let r := precondResidual H c (x m)
    have hr_sum : weightedL1VecNorm u r ≤ (∑ j : ι, u j / β j) * (β i * ‖r i‖) := by
      rw [weightedL1VecNorm_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hpick := (isWeightedPrecondGreedy_def H c β idx x).mp hgr m j
      calc u j * ‖r j‖ = (u j / β j) * (β j * ‖r j‖) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (hβ j).ne']
        _ ≤ (u j / β j) * (β i * ‖r i‖) :=
              mul_le_mul_of_nonneg_left hpick (div_pos (hu j) (hβ j)).le
    have hinv_le : (∑ l : ι, u l / β l)⁻¹ * weightedL1VecNorm u r ≤ β i * ‖r i‖ :=
      (inv_mul_le_iff₀ hden).mpr hr_sum
    have hlow : (π i / γ i) * weightedL1VecNorm u r ≤
        (1 - weightedL1ColSum u H i) * u i * ‖r i‖ := by
      have hmul := mul_le_mul_of_nonneg_left hinv_le
        (div_pos (div_pos (hu i) (hβ i)) (inv_pos.mpr (one_sub_weightedL1ColSum_pos hH i))).le
      have hγi : (γ i)⁻¹ = 1 - weightedL1ColSum u H i := inv_inv _
      calc (π i / γ i) * weightedL1VecNorm u r
          = ((u i / β i) / γ i) * ((∑ l : ι, u l / β l)⁻¹ * weightedL1VecNorm u r) := by
              dsimp only [π]; rw [div_eq_mul_inv (u i / β i)]; ring
        _ ≤ ((u i / β i) / γ i) * (β i * ‖r i‖) := hmul
        _ = (1 - weightedL1ColSum u H i) * u i * ‖r i‖ := by
              rw [← hγi]; field_simp [(hβ i).ne']
    have hα_mul : αGr * weightedL1VecNorm u r ≤ (π i / γ i) * weightedL1VecNorm u r :=
      mul_le_mul_of_nonneg_right (Finset.inf'_le (fun j ↦ π j / γ j) (Finset.mem_univ i))
        (weightedL1VecNorm_nonneg (fun j ↦ (hu j).le) r)
    rw [(isRelaxSeq_def H c idx x).mp hseq m]
    linarith [weightedL1VecNorm_precondResidual_relaxStep_le hu H c i (x m)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (hstep k).trans (mul_le_mul_of_nonneg_left ih h1α)

/-- Deterministic weighted `ℓ¹` convergence bound instantiated on the canonical greedy
trajectory `greedyPrecondSeq`. -/
theorem weightedL1VecNorm_precondResidual_greedyPrecondSeq_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c : ι → 𝕜) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (x₀ : ι → 𝕜) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j)
    weightedL1VecNorm u (precondResidual H c (greedyPrecondSeq H c β x₀ k)) ≤
      (1 - αGr) ^ k * weightedL1VecNorm u (precondResidual H c x₀) :=
  have hcan := isWeightedPrecondGreedy_greedyPrecondSeq H c β x₀
  weightedL1VecNorm_precondResidual_le_of_isWeightedPrecondGreedy hu hH c hβ hcan.1 hcan.2 k

/-- Deterministic weighted `ℓ¹` convergence bound at the optimal greedy weights
`βOpt j = u j / γ j`, attaining the contraction factor `1 - (∑ j, γ j)⁻¹`. -/
theorem weightedL1VecNorm_precondResidual_opt_le_of_isWeightedPrecondGreedy
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c : ι → 𝕜) {idx : ℕ → ι} {x : ℕ → ι → 𝕜} (hseq : IsRelaxSeq H c idx x)
    (hgr : let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
      IsWeightedPrecondGreedy H c (fun j ↦ u j / γ j) idx x) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    weightedL1VecNorm u (precondResidual H c (x k)) ≤
      (1 - (∑ j, γ j)⁻¹) ^ k * weightedL1VecNorm u (precondResidual H c (x 0)) := by
  intro γ
  have hOpt := weightedL1GreedyAlpha_opt_eq hu hH
  have h :=
    weightedL1VecNorm_precondResidual_le_of_isWeightedPrecondGreedy hu hH c hOpt.1 hseq hgr k
  dsimp only at h
  rwa [hOpt.2] at h

/-- Canonical greedy trajectory bound at the optimal greedy weights `βOpt j = u j / γ j`,
attaining the contraction factor `1 - (∑ j, γ j)⁻¹`. -/
theorem weightedL1VecNorm_precondResidual_greedyPrecondSeq_opt_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c : ι → 𝕜) (x₀ : ι → 𝕜) (k : ℕ) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let βOpt : ι → ℝ := fun j ↦ u j / γ j
    weightedL1VecNorm u (precondResidual H c (greedyPrecondSeq H c βOpt x₀ k)) ≤
      (1 - (∑ j, γ j)⁻¹) ^ k * weightedL1VecNorm u (precondResidual H c x₀) := by
  intro γ βOpt
  have hcan := isWeightedPrecondGreedy_greedyPrecondSeq H c βOpt x₀
  exact weightedL1VecNorm_precondResidual_opt_le_of_isWeightedPrecondGreedy hu hH c hcan.1 hcan.2 k

end Greedy

end WeightedL1Convergence

/-! ### 3. `R₁` convergence factor bound and uniform vs. greedy rate comparisons -/

section Remarks

/-- Root-convergence (`R₁`) factor bound from a geometric weighted `ℓ¹` residual bound: over a
complete normed field with `weightedL1OpNorm u H < 1`, if
`‖precondResidual H c (x k)‖_{1,u} ≤ q ^ k * ‖precondResidual H c (x 0)‖_{1,u}` with `0 ≤ q`,
then `limsup_k ‖x k - x*‖ ^ (1 / k) ≤ q` where `x* = (1 - H)⁻¹ *ᵥ c`. -/
theorem limsup_norm_sub_rpow_inv_le_of_weightedL1_bound
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜] [CompleteSpace 𝕜]
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c : ι → 𝕜) {x : ℕ → ι → 𝕜} {q : ℝ} (hq : 0 ≤ q)
    (hx : ∀ k, weightedL1VecNorm u (precondResidual H c (x k)) ≤
      q ^ k * weightedL1VecNorm u (precondResidual H c (x 0))) :
    let xStar := (1 - H)⁻¹ *ᵥ c
    Filter.limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ ((k : ℝ)⁻¹)) atTop ≤ q := by
  intro xStar
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖x k - xStar‖ ^ ((k : ℝ)⁻¹)) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.frequently (eventually_atTop.mpr
        ⟨0, fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _⟩))
  rcases isEmpty_or_nonempty ι with _ | hNonempty
  · refine limsup_le_of_le hcob ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hxk : x k = xStar := funext isEmptyElim
    have hk_ne : ((k : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk))
    rw [hxk, sub_self, norm_zero, Real.zero_rpow hk_ne]
    exact hq
  · have : Nonempty ι := hNonempty
    have hdet : IsUnit (1 - H).det :=
      (1 - H).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_weightedL1OpNorm_lt_one hu hH)
    have hsol : (1 - H) *ᵥ xStar = c := by
      dsimp only [xStar]; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have hsub_eq : ∀ k, x k - xStar = -((1 - H)⁻¹ *ᵥ precondResidual H c (x k)) := fun k ↦ by
      have hres : precondResidual H c (x k) = -((1 - H) *ᵥ (x k - xStar)) := by
        rw [precondResidual_def, mulVec_sub, ← hsol]; abel
      rw [hres, mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    obtain ⟨i₀⟩ := hNonempty
    let invSup : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (u i)⁻¹)
    have hinvSup_nn : 0 ≤ invSup :=
      (inv_pos.mpr (hu i₀)).le.trans (Finset.le_sup' (fun i ↦ (u i)⁻¹) (Finset.mem_univ i₀))
    let M₀ : ℝ := invSup * weightedL1OpNorm u (1 - H)⁻¹
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg hinvSup_nn (weightedL1OpNorm_nonneg _ _)
    have hnorm_le : ∀ k, ‖x k - xStar‖ ≤ M₀ * weightedL1VecNorm u (precondResidual H c (x k)) :=
      fun k ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg hM₀_nn
        (weightedL1VecNorm_nonneg (fun i ↦ (hu i).le) _))).mpr fun i ↦ by
        rw [hsub_eq k, Pi.neg_apply, norm_neg]
        have hi_le : u i * ‖((1 - H)⁻¹ *ᵥ precondResidual H c (x k)) i‖ ≤
            weightedL1VecNorm u ((1 - H)⁻¹ *ᵥ precondResidual H c (x k)) := by
          rw [weightedL1VecNorm_def]
          exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hu j).le (norm_nonneg _))
            (Finset.mem_univ i)
        have h1 := (le_inv_mul_iff₀ (hu i)).mpr hi_le
        have h2 := mul_le_mul (Finset.le_sup' (fun j ↦ (u j)⁻¹) (Finset.mem_univ i))
          (weightedL1VecNorm_mulVec_le hu (1 - H)⁻¹ (precondResidual H c (x k)))
          (weightedL1VecNorm_nonneg (fun j ↦ (hu j).le) _) hinvSup_nn
        exact h1.trans (h2.trans_eq (by dsimp only [M₀]; ring))
    let r₀ := weightedL1VecNorm u (precondResidual H c (x 0))
    have hr₀_nn : 0 ≤ r₀ := weightedL1VecNorm_nonneg (fun i ↦ (hu i).le) _
    let C : ℝ := (M₀ + 1) * (r₀ + 1)
    have hC_pos : 0 < C := mul_pos (by linarith) (by linarith)
    have hgeom : ∀ k, ‖x k - xStar‖ ≤ C * q ^ k := fun k ↦ by
      have hM1 : (0 : ℝ) ≤ M₀ + 1 := by linarith
      calc ‖x k - xStar‖ ≤ M₀ * weightedL1VecNorm u (precondResidual H c (x k)) := hnorm_le k
        _ ≤ (M₀ + 1) * (q ^ k * r₀) := mul_le_mul (by linarith) (hx k)
            (weightedL1VecNorm_nonneg (fun i ↦ (hu i).le) _) hM1
        _ = (M₀ + 1) * r₀ * q ^ k := by ring
        _ ≤ C * q ^ k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hM1) (pow_nonneg hq k)
    refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcob ?_
    rcases hq.eq_or_lt with rfl | hq_pos
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
      have hxk0 : ‖x k - xStar‖ = 0 :=
        le_antisymm ((hgeom k).trans_eq (by rw [zero_pow hk0, mul_zero])) (norm_nonneg _)
      rw [hxk0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk0)), zero_add]
      exact hε.le
    · have htend : Tendsto (fun k : ℕ ↦ C ^ ((k : ℝ)⁻¹) * q) atTop (𝓝 q) := by
        simpa using (tendsto_const_nhds.rpow
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          (Or.inl hC_pos.ne')).mul_const q
      filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp htend).2 (q + ε) (by linarith)]
        with k hk hk_lt
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hC_eq : (C * q ^ k) ^ ((k : ℝ)⁻¹) = C ^ ((k : ℝ)⁻¹) * q := by
        rw [Real.mul_rpow hC_pos.le (pow_nonneg hq_pos.le k), ← Real.rpow_natCast q k,
          ← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
      exact ((Real.rpow_le_rpow (norm_nonneg _) (hgeom k) (inv_nonneg.mpr hkpos.le)).trans_eq
        hC_eq).trans hk_lt.le

/-- Root-convergence (`R₁`) factor bound specialized to the canonical deterministic greedy
trajectory `greedyPrecondSeq`. -/
theorem limsup_norm_sub_rpow_inv_greedyPrecondSeq_le
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedField 𝕜] [CompleteSpace 𝕜]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι 𝕜} (hH : weightedL1OpNorm u H < 1)
    (c : ι → 𝕜) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (x₀ : ι → 𝕜) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j)
    let xStar := (1 - H)⁻¹ *ᵥ c
    Filter.limsup (fun k : ℕ ↦ ‖greedyPrecondSeq H c β x₀ k - xStar‖ ^ ((k : ℝ)⁻¹)) atTop ≤
      1 - αGr := by
  intro γ π αGr xStar
  have hα_le : αGr ≤ 1 :=
    (weightedL1GreedyAlpha_le_opt hu hH hβ).trans
      (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun j ↦ (hu j).le) hH)
  exact limsup_norm_sub_rpow_inv_le_of_weightedL1_bound hu hH c (sub_nonneg.mpr hα_le)
    (weightedL1VecNorm_precondResidual_greedyPrecondSeq_le hu hH c hβ x₀)

/-- Uniform sampling `p i = (Fintype.card ι : ℝ)⁻¹` gives
`α = (1 - weightedL1OpNorm u H) / Fintype.card ι`. -/
theorem weightedL1RandAlpha_uniform_eq
    {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (H : Matrix ι ι E) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (Fintype.card ι : ℝ)⁻¹ / γ j) =
      (1 - weightedL1OpNorm u H) / Fintype.card ι := by
  intro γ
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : (fun j ↦ (Fintype.card ι : ℝ)⁻¹ / γ j) =
      fun j ↦ (1 - weightedL1ColSum u H j) / Fintype.card ι := funext fun j ↦ by
    dsimp only [γ]; rw [div_inv_eq_mul, inv_mul_eq_div]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (weightedL1ColSum u H)
  have hop_eq : weightedL1OpNorm u H = weightedL1ColSum u H j₀ := by
    rw [weightedL1OpNorm_eq_sup' hu H]; simp_rw [← weightedL1ColSum_def]; rw [hj₀]
  rw [hrew]
  exact le_antisymm
    ((Finset.inf'_le (fun j ↦ (1 - weightedL1ColSum u H j) / Fintype.card ι)
      (Finset.mem_univ j₀)).trans_eq (by rw [hop_eq]))
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ div_le_div_of_nonneg_right
      (sub_le_sub_left (weightedL1ColSum_le_weightedL1OpNorm u H j) 1) hcard_pos.le)

/-- Greedy relaxation with weights `β = u` yields the same rate factor
`(1 - weightedL1OpNorm u H) / Fintype.card ι` as uniform randomized relaxation. -/
theorem weightedL1GreedyAlpha_self_eq
    {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) (H : Matrix ι ι E) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / u j) / ∑ l, (u l / u l)
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j) =
      (1 - weightedL1OpNorm u H) / Fintype.card ι := by
  intro γ π
  have hπ : π = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := funext fun j ↦ by
    dsimp only [π]; simp [fun l : ι ↦ div_self (hu l).ne']
  rw [hπ]
  exact weightedL1RandAlpha_uniform_eq (fun i ↦ (hu i).le) H

/-- Standard unweighted greedy relaxation (`β = 1`) yields contraction factor
`(min_j (u j / γ j)) / ∑ l, u l`. -/
theorem weightedL1GreedyAlpha_one_eq
    {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) (H : Matrix ι ι E) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / 1) / ∑ l, (u l / 1)
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j / γ j) / ∑ l, u l := by
  intro γ π
  have hsum_pos : 0 < ∑ l : ι, u l := Finset.sum_pos (fun l _ ↦ hu l) Finset.univ_nonempty
  have hπ : (fun j ↦ π j / γ j) = fun j ↦ (u j / γ j) / ∑ l, u l := funext fun j ↦ by
    dsimp only [π]; simp [div_right_comm]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ u j / γ j)
  rw [hπ]
  exact le_antisymm
    ((Finset.inf'_le (fun j ↦ (u j / γ j) / ∑ l, u l) (Finset.mem_univ j₀)).trans_eq
      (by rw [hj₀]))
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ div_le_div_of_nonneg_right
      (Finset.inf'_le (fun k ↦ u k / γ k) (Finset.mem_univ j)) hsum_pos.le)

/-- Standard unweighted greedy relaxation (`β = 1`) never exceeds the optimal rate factor
`(∑ j, γ j)⁻¹`. -/
theorem weightedL1GreedyAlpha_one_le_opt
    {ι E : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    {u : ι → ℝ} (hu : ∀ j, 0 < u j) {H : Matrix ι ι E} (hH : weightedL1OpNorm u H < 1) :
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j / γ j) / ∑ l, u l ≤ (∑ j, γ j)⁻¹ := by
  intro γ
  rw [← weightedL1GreedyAlpha_one_eq hu H]
  exact weightedL1GreedyAlpha_le_opt hu hH (fun _ ↦ zero_lt_one)

/-- Depending on `u` and `H`, the standard greedy factor `(min_j u j / γ j) / ∑ l, u l` can be
strictly smaller or strictly larger than the uniform factor `(1 - ‖H‖_{1,u}) / n`. -/
theorem exists_weightedL1GreedyAlpha_one_lt_and_gt_uniform :
    (∃ (u : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j, 0 < u j) ∧ weightedL1OpNorm u H < 1 ∧
        let γ : Fin 2 → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j / γ j) / ∑ l, u l <
          (1 - weightedL1OpNorm u H) / (Fintype.card (Fin 2) : ℝ)) ∧
    (∃ (u : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j, 0 < u j) ∧ weightedL1OpNorm u H < 1 ∧
        let γ : Fin 2 → ℝ := fun j ↦ (1 - weightedL1ColSum u H j)⁻¹
        (1 - weightedL1OpNorm u H) / (Fintype.card (Fin 2) : ℝ) <
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j / γ j) / ∑ l, u l) := by
  let u : Fin 2 → ℝ := ![1, 10]
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, (9 / 10 : ℝ)]
  have hu : ∀ j, 0 < u j := fun j ↦ by fin_cases j <;> norm_num [u]
  have hcol0 : weightedL1ColSum u D 0 = 0 := by
    simp [weightedL1ColSum_def, D, u, Fin.sum_univ_two]
  have hcol1 : weightedL1ColSum u D 1 = 9 / 10 := by
    simp [weightedL1ColSum_def, D, u, Fin.sum_univ_two]; norm_num
  have hsum : ∑ l : Fin 2, u l = 11 := by simp [Fin.sum_univ_two, u]; norm_num
  refine ⟨⟨u, 0, hu, by simp, ?_⟩, ⟨u, D, hu, ?_, ?_⟩⟩
  · have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ u j / (1 - weightedL1ColSum u (0 : Matrix (Fin 2) (Fin 2) ℝ) j)⁻¹) ≤ 1 :=
      (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [weightedL1ColSum_zero, u])
    rw [hsum, weightedL1OpNorm_zero, Fintype.card_fin]; linarith
  · refine (weightedL1OpNorm_lt_iff u _).mpr ⟨zero_lt_one, fun j ↦ ?_⟩
    fin_cases j
    · simp [hcol0]
    · simpa [hcol1] using (by norm_num : (9 / 10 : ℝ) < 1)
  · have hop : weightedL1OpNorm u D = 9 / 10 := by
      refine le_antisymm ((weightedL1OpNorm_le_iff u _).mpr ⟨by norm_num, fun j ↦ ?_⟩)
        (hcol1 ▸ weightedL1ColSum_le_weightedL1OpNorm u D 1)
      fin_cases j <;> [ (dsimp; rw [hcol0]; norm_num); (dsimp; rw [hcol1]) ]
    have hinf : 1 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ u j / (1 - weightedL1ColSum u D j)⁻¹) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      fin_cases j <;> [ (dsimp; rw [hcol0]; norm_num [u]); (dsimp; rw [hcol1]; norm_num [u]) ]
    rw [hop, hsum, Fintype.card_fin]; linarith

end Remarks

end Papers.arxiv_2209_03757
