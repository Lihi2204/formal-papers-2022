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

public import Papers.arxiv_2209_03757.HMatrixRelaxation

/-!
# Right-Jacobi H-Matrix Gauss–Seidel and Gauss–Southwell Convergence in `‖·‖_{1,u}`

Formalization of the unrelaxed `‖·‖_{1,u}` convergence theory, parameter-equality remark, and
left Perron eigenvector corollaries from Section 4 (`lines 954–1001`) of Andreas Frommer and
Daniel B. Szyld, *On the Convergence of Randomized and Greedy Relaxation Schemes for Solving
Nonsingular Linear Systems of Equations* (`arXiv:2209.03757`).

## Main declarations

* `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_relaxStep_jacobi_le`,
  `Papers.arxiv_2209_03757.sum_mul_weightedL1VecNorm_vecResidual_relaxStep_jacobi_le`:
  single-step and expected one-step true-residual weighted `ℓ¹` inequalities.
* `Papers.arxiv_2209_03757.condExp_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`,
  `Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`,
  `integral_randRelaxIter_randChoiceMeasure_jacobi_weightedL1_vecResidual_right_le`,
  `Papers.arxiv_2209_03757.gsHConv2_rand_rate_bounds`: randomized Gauss–Seidel convergence and
  optimal rate bounds in `‖r^k‖_{1,u}`.
* `weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedResidualGreedy`,
  `weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le`:
  deterministic Gauss–Southwell convergence bounds in `‖r^k‖_{1,u}`.
* `Papers.arxiv_2209_03757.gsHConv_eq_gsHConv2_rate_params`: equality of weighted column sums,
  reciprocal slacks `γ`, optimal probabilities `pOpt`, optimal contraction factors `αOpt`, and
  weighted residual norms `‖r̂‖_{1,u} = ‖r‖_{1,w}` (`u i = ‖A i i‖ * w i`).
* `Papers.arxiv_2209_03757.gsHConv_opt_greedy_iff_gsHConv2_opt_greedy`: equivalence between the
  optimal preconditioned Gauss–Southwell greedy pick rule in `‖r̂‖_{1,u}` and the optimal
  original-residual greedy pick rule in `‖r‖_{1,w}` (`u i = ‖A i i‖ * w i`).
* `Papers.arxiv_2209_03757.erratum_gs_h_conv2_counterexample`: counterexamples for left-Jacobi
  and `1 / ‖A j j‖`-greedy variants in `‖·‖_{1,u}`.
* `Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_rightJacobiIter_perron`,
  `Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_jacobiIter_perron`,
  `Papers.arxiv_2209_03757.exists_leftPerron_jacobiIter_not_vecMul_comparisonMatrix_pos`:
  left Perron eigenvector corollaries for `|rightJacobiIter A|` and `|A.jacobiIter|` and a
  separation witness for `|A.jacobiIter|`.

## Source correspondence

Section 4 (`lines 954–1001`) of `randomized_greedy_rev.tex`
(`arXiv:2209.03757`):
* `\ref{GS_H_conv2:thm}`(i), `\eqref{opt_prob_u:eq}`, lines 958–968:
  `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_relaxStep_jacobi_le`,
  `Papers.arxiv_2209_03757.condExp_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`,
  `Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`,
  `Papers.arxiv_2209_03757.gsHConv2_rand_rate_bounds`.
* `\ref{GS_H_conv2:thm}`(ii), `\eqref{greedy_pick2:eq}`, lines 969–977:
  `weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedResidualGreedy`,
  `weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le`.
* Left Perron eigenvector remark, lines 994–998:
  `Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_rightJacobiIter_perron`,
  `Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_jacobiIter_perron`.
* Preconditioned vs. unpreconditioned bound equivalence remark, lines 954–956 and 1000–1001:
  `Papers.arxiv_2209_03757.gsHConv_eq_gsHConv2_rate_params`,
  `Papers.arxiv_2209_03757.gsHConv_opt_greedy_iff_gsHConv2_opt_greedy`.

## Formalization notes

* **Discrepancies in `\ref{GS_H_conv2:thm}` and lines 994–997 (`randomized_greedy_rev.tex:958–1001`,
  `arXiv:2209.03757`)**:
  (a) part (i) cites `\eqref{rhoj_def:eq}` (`D⁻¹ B`) instead of `rightJacobiIter A` (`B D⁻¹`);
  (b) `\eqref{greedy_pick2:eq}` includes a spurious `1 / |a_{jj}|` factor that fails on
  `diagonal ![1, 10]`, `u = ![1, 1]`, `x₀ = ![2, 1]` (`6 < 10`); both (a) and (b) are verified
  in `Papers.arxiv_2209_03757.erratum_gs_h_conv2_counterexample`;
  (c) on lines 994–997, a left Perron eigenvector `u` of `|D⁻¹ B|` satisfies `w ᵥ* ⟨A⟩ > 0` for
  `w_i = u_i / |a_{ii}|` (not `u ᵥ* ⟨A⟩ > 0` in general), whereas `u ᵥ* ⟨A⟩ > 0` holds for a left
  Perron eigenvector of `|B D⁻¹|`; verified in
  `Papers.arxiv_2209_03757.exists_leftPerron_jacobiIter_not_vecMul_comparisonMatrix_pos`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal Topology

/-! ### 4. Unrelaxed Gauss–Seidel and Gauss–Southwell in `‖·‖_{1,u}` (`lines 954–1001`) -/

section GSHConv2

section Bounds

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜] {A : Matrix ι ι 𝕜}

/-- True-residual single-step weighted `ℓ¹` inequality for unrelaxed coordinate relaxation:
`‖r(relaxStep H c i x)‖_{1,u} ≤ ‖r(x)‖_{1,u} - (1 - ρ̃_i) u_i |r_i(x)|`, where
`ρ̃_i = weightedL1ColSum u (rightJacobiIter A) i`. -/
theorem weightedL1VecNorm_vecResidual_relaxStep_jacobi_le (hd : ∀ i, A i i ≠ 0)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (b x : ι → 𝕜) (i : ι) :
    weightedL1VecNorm u
        (vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) i x)) ≤
      weightedL1VecNorm u (vecResidual A b x) -
        (1 - weightedL1ColSum u (rightJacobiIter A) i) * u i * ‖vecResidual A b x i‖ := by
  let r : ι → 𝕜 := vecResidual A b x
  let r' : ι → 𝕜 := vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) i x)
  have hcol_vec : A *ᵥ Pi.single i (1 : 𝕜) = fun l ↦ A l i := by ext l; simp [mulVec_single]
  have hv := vecResidual_relaxStep_relaxedJacobi hd (1 : 𝕜) b x i
  rw [relaxedJacobiIter_one, one_smul, one_mul] at hv
  have hstep : ∀ l, r' l = r l - (r i / A i i) * A l i := fun l ↦ by
    have hl := congrFun hv l; rwa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol_vec] at hl
  have hsum_ne : ∑ l ∈ Finset.univ.erase i, u l * ‖r' l‖ ≤
      ∑ l ∈ Finset.univ.erase i, u l * ‖r l‖ +
        (‖r i‖ / ‖A i i‖) * ∑ l ∈ Finset.univ.erase i, u l * ‖A l i‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc u l * ‖r' l‖ ≤ u l * (‖r l‖ + ‖(r i / A i i) * A l i‖) :=
          mul_le_mul_of_nonneg_left (by rw [hstep l]; exact norm_sub_le _ _) (hu l).le
      _ = u l * ‖r l‖ + (‖r i‖ / ‖A i i‖) * (u l * ‖A l i‖) := by rw [norm_mul, norm_div]; ring
  have hcol_eq : (‖r i‖ / ‖A i i‖) * ∑ l ∈ Finset.univ.erase i, u l * ‖A l i‖ =
      weightedL1ColSum u (rightJacobiIter A) i * u i * ‖r i‖ := by
    have hnorm : ‖A i i‖ ≠ 0 := norm_ne_zero_iff.mpr (hd i)
    rw [show ∑ l ∈ Finset.univ.erase i, u l * ‖A l i‖ =
        (u i * ‖A i i‖) * weightedL1ColSum u (rightJacobiIter A) i by
      rw [weightedL1ColSum_rightJacobiIter_eq (hd i) u,
        mul_inv_cancel_left₀ (mul_ne_zero (hu i).ne' hnorm)]]
    field_simp [hnorm]
  have hr_split : u i * ‖r i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖r l‖ = weightedL1VecNorm u r :=
    (Finset.add_sum_erase Finset.univ (fun l ↦ u l * ‖r l‖) (Finset.mem_univ i)).trans
      (weightedL1VecNorm_def u r).symm
  calc weightedL1VecNorm u r'
      = u i * ‖r' i‖ + ∑ l ∈ Finset.univ.erase i, u l * ‖r' l‖ := by
          rw [weightedL1VecNorm_def,
            ← Finset.add_sum_erase Finset.univ (fun l ↦ u l * ‖r' l‖) (Finset.mem_univ i)]
    _ ≤ ∑ l ∈ Finset.univ.erase i, u l * ‖r l‖ +
          weightedL1ColSum u (rightJacobiIter A) i * u i * ‖r i‖ := by
          rw [show r' i = 0 by rw [hstep i, div_mul_cancel₀ _ (hd i), sub_self],
            norm_zero, mul_zero, zero_add]
          exact hcol_eq ▸ hsum_ne
    _ = weightedL1VecNorm u r -
          (1 - weightedL1ColSum u (rightJacobiIter A) i) * u i * ‖r i‖ := by
          rw [← hr_split]; ring

/-- Parameter and norm equivalence between left-Jacobi (`‖r̂‖_{1,u}`, `u i = ‖A i i‖ * w i`) and
right-Jacobi (`‖r‖_{1,w}`) convergence bounds for an H-matrix `A`: the weighted column sums,
reciprocal slacks `γ`, optimal probabilities `pOpt`, optimal contraction factors `αOpt`, and
weighted residual norms coincide identically. -/
theorem gsHConv_eq_gsHConv2_rate_params (hA : A.IsHMatrix) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum w (rightJacobiIter A) j)⁻¹
    let αOpt : ℝ := (∑ l, γ l)⁻¹
    let αOptTilde : ℝ := (∑ l, γTilde l)⁻¹
    let pOpt : ι → ℝ := fun i ↦ γ i / ∑ l, γ l
    let pOptTilde : ι → ℝ := fun i ↦ γTilde i / ∑ l, γTilde l
    (∀ i, 0 < u i) ∧
      (∀ j, weightedL1ColSum u A.jacobiIter j = weightedL1ColSum w (rightJacobiIter A) j) ∧
      γ = γTilde ∧ αOpt = αOptTilde ∧ pOpt = pOptTilde ∧
      ∀ b x : ι → 𝕜,
        weightedL1VecNorm u (precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x) =
          weightedL1VecNorm w (vecResidual A b x) := by
  intro u γ γTilde αOpt αOptTilde pOpt pOptTilde
  have hcol : ∀ j, weightedL1ColSum u A.jacobiIter j =
      weightedL1ColSum w (rightJacobiIter A) j := fun j ↦
    (weightedL1ColSum_rightJacobiIter_eq_weightedL1ColSum_diag_norm_jacobiIter
      hA.diag_ne_zero w j).symm
  have hγ : γ = γTilde := funext fun j ↦ by dsimp only [γ, γTilde]; rw [hcol j]
  refine ⟨fun i ↦ mul_pos (hA.norm_diag_pos i) (hw i), hcol, hγ, ?_, ?_, fun b x ↦
    weightedL1VecNorm_precondResidual_jacobi_diagMul_eq hA.diag_ne_zero w b x⟩
  · dsimp only [αOpt, αOptTilde]; rw [hγ]
  · dsimp only [pOpt, pOptTilde]; rw [hγ]

/-- Equivalence between the optimal preconditioned Gauss–Southwell greedy pick rule in
`‖r̂‖_{1,u}` (`u i = ‖A i i‖ * w i`) and the optimal original-residual greedy pick rule in
`‖r‖_{1,w}` for an H-matrix `A`. -/
theorem gsHConv_opt_greedy_iff_gsHConv2_opt_greedy (hA : A.IsHMatrix) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (b : ι → 𝕜) (idx : ℕ → ι) (x : ℕ → ι → 𝕜) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let ρTilde : ι → ℝ := fun j ↦ weightedL1ColSum w (rightJacobiIter A) j
    IsWeightedPrecondGreedy A.jacobiIter (A.diagPart⁻¹ *ᵥ b) (fun j ↦ u j / γ j) idx x ↔
      IsWeightedResidualGreedy A b (fun j ↦ (1 - ρTilde j) * w j) idx x := by
  intro u γ ρTilde
  have hcol := (gsHConv_eq_gsHConv2_rate_params hA hw).2.1
  have hwt : (fun j ↦ (u j / γ j) / ‖A j j‖) = fun j ↦ (1 - ρTilde j) * w j := funext fun j ↦ by
    dsimp only [u, γ, ρTilde]
    rw [hcol j, div_inv_eq_mul, mul_div_right_comm,
      mul_div_cancel_left₀ _ (hA.norm_diag_pos j).ne', mul_comm]
  simpa only [hwt] using
    isWeightedPrecondGreedy_jacobi_iff_isWeightedResidualGreedy hA.diag_ne_zero b
      (fun j ↦ u j / γ j) idx x

variable [Nonempty ι]

/-- Pointwise weighted-`ℓ¹` one-step expected contraction for the true residual under unrelaxed
Jacobi coordinate relaxation. -/
theorem sum_mul_weightedL1VecNorm_vecResidual_relaxStep_jacobi_le (hd : ∀ i, A i i ≠ 0)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (b : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (x : ι → 𝕜) :
    let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γTilde j)
    ∑ i : ι, p i * weightedL1VecNorm u
        (vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) i x)) ≤
      (1 - α) * weightedL1VecNorm u (vecResidual A b x) := by
  intro γTilde α
  let r := vecResidual A b x
  have hsum : ∑ i : ι, p i * weightedL1VecNorm u
      (vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) i x)) ≤
      (∑ i : ι, p i) * weightedL1VecNorm u r - ∑ i : ι, (p i / γTilde i) * (u i * ‖r i‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left
      (weightedL1VecNorm_vecResidual_relaxStep_jacobi_le hd hu b x i) (hp0 i)).trans_eq <| by
      rw [mul_sub, ← show (γTilde i)⁻¹ = 1 - weightedL1ColSum u (rightJacobiIter A) i from
        inv_inv _, div_eq_mul_inv]; ring
  have hinf : α * weightedL1VecNorm u r ≤ ∑ i : ι, (p i / γTilde i) * (u i * ‖r i‖) := by
    rw [weightedL1VecNorm_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j ↦ p j / γTilde j) (Finset.mem_univ i))
      (mul_nonneg (hu i).le (norm_nonneg (r i)))
  rw [hp1, one_mul] at hsum; linarith

/-- Conditional expectation contraction for unrelaxed randomized Gauss–Seidel in `‖r^k‖_{1,u}`
when `u > 0` and `u ᵥ* ⟨A⟩ > 0`. -/
theorem condExp_randRelaxIter_jacobi_weightedL1_vecResidual_right_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} (hA : A.IsHMatrix) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (b x₀ : ι → 𝕜)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {ξ : ℕ → Ω → ι}
    (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) (k : ℕ) :
    let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γTilde j)
    P[fun s ↦ weightedL1VecNorm u
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ (k + 1) s)) |
        relaxPrefixFiltration ξ k] ≤ᵐ[P]
      fun s ↦ (1 - α) * weightedL1VecNorm u
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ k s)) :=
  (condExp_randRelaxIter_eq hp0 hp1 hξ hIndep hLaw A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ k
    (fun y ↦ weightedL1VecNorm u (vecResidual A b y))).mono fun _ hs ↦ hs.le.trans
      (sum_mul_weightedL1VecNorm_vecResidual_relaxStep_jacobi_le hA.diag_ne_zero hu b hp0 hp1 _)

/-- Unconditional expectation convergence bound for unrelaxed randomized Gauss–Seidel in
`‖r^k‖_{1,u}` under `u > 0` and `u ᵥ* ⟨A⟩ > 0`. -/
theorem integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} (hA : A.IsHMatrix) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) (b x₀ : ι → 𝕜) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n))
    (hIndep : iIndepFun ξ P) (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    (k : ℕ) :
    let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γTilde j)
    ∫ s, weightedL1VecNorm u
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ k s)) ∂P ≤
      (1 - α) ^ k * weightedL1VecNorm u (vecResidual A b x₀) :=
  have hop := hA.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos hu hu_pos
  integral_randRelaxIter_le_pow hp0 hp1 hξ hIndep hLaw A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀
    (fun y ↦ weightedL1VecNorm u (vecResidual A b y))
    (sub_nonneg.mpr <| (weightedL1RandAlpha_le_opt hop hp1).trans
      (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun i ↦ (hu i).le) hop))
    (sum_mul_weightedL1VecNorm_vecResidual_relaxStep_jacobi_le hA.diag_ne_zero hu b hp0 hp1) k

/-- Canonical `randChoiceMeasure` specialization of
`integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`. -/
theorem integral_randRelaxIter_randChoiceMeasure_jacobi_weightedL1_vecResidual_right_le
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hA : A.IsHMatrix) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) (b x₀ : ι → 𝕜)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ) :
    let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γTilde j)
    let ξ : ℕ → (ℕ → ι) → ι := fun n s ↦ s n
    ∫ s, weightedL1VecNorm u
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ k s))
        ∂(randChoiceMeasure p hp0 hp1) ≤
      (1 - α) ^ k * weightedL1VecNorm u (vecResidual A b x₀) :=
  integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le hA hu hu_pos b x₀ hp0 hp1
    measurable_pi_apply (iIndepFun_randChoiceMeasure p hp0 hp1)
    (map_eval_randChoiceMeasure p hp0 hp1) k

/-- Rate-parameter positivity, upper bound, and optimal probability attainment for unrelaxed
randomized Gauss–Seidel in `‖·‖_{1,u}` under `u > 0` and `u ᵥ* ⟨A⟩ > 0`. -/
theorem gsHConv2_rand_rate_bounds (hA : A.IsHMatrix) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) :
    let ρTilde : ι → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter A) j
    let γTilde : ι → ℝ := fun j ↦ (1 - ρTilde j)⁻¹
    let αOpt : ℝ := (∑ l, γTilde l)⁻¹
    let pOpt : ι → ℝ := fun i ↦ γTilde i / ∑ l, γTilde l
    (∀ j, ρTilde j < 1) ∧ weightedL1OpNorm u (rightJacobiIter A) < 1 ∧
    (∀ {p : ι → ℝ}, (∀ i, 0 < p i) →
      0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γTilde j)) ∧
    (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γTilde j) ≤ αOpt) ∧
    (∀ i, 0 < pOpt i) ∧ ∑ i, pOpt i = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pOpt j / γTilde j) = αOpt :=
  let hop := hA.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos hu hu_pos
  let ⟨hopt_pos, hopt_sum, hopt_eq⟩ := weightedL1RandAlpha_opt_eq hop
  ⟨(vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_rightJacobiIter_lt_one
      hA.diag_ne_zero hu).mp hu_pos, hop,
    fun hp ↦ weightedL1RandAlpha_pos hop hp, fun hp1 ↦ weightedL1RandAlpha_le_opt hop hp1,
    hopt_pos, hopt_sum, hopt_eq⟩

/-- Deterministic convergence bound for unrelaxed Gauss–Southwell in `‖r^k‖_{1,u}` for any
weighted original-residual greedy sequence (`IsWeightedResidualGreedy A b β idx x`). -/
theorem weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedResidualGreedy (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) (b : ι → 𝕜)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {idx : ℕ → ι} {x : ℕ → ι → 𝕜}
    (hseq : IsRelaxSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) idx x)
    (hgr : IsWeightedResidualGreedy A b β idx x) (k : ℕ) :
    let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γTilde j)
    weightedL1VecNorm u (vecResidual A b (x k)) ≤
      (1 - αGr) ^ k * weightedL1VecNorm u (vecResidual A b (x 0)) := by
  intro γTilde π αGr
  have hop := hA.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos hu hu_pos
  have h1α : 0 ≤ 1 - αGr := sub_nonneg.mpr <| (weightedL1GreedyAlpha_le_opt hu hop hβ).trans
    (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun j ↦ (hu j).le) hop)
  have hden : 0 < ∑ l : ι, u l / β l :=
    Finset.sum_pos (fun l _ ↦ div_pos (hu l) (hβ l)) Finset.univ_nonempty
  have hstep : ∀ m : ℕ, weightedL1VecNorm u (vecResidual A b (x (m + 1))) ≤
      (1 - αGr) * weightedL1VecNorm u (vecResidual A b (x m)) := fun m ↦ by
    let i := idx m; let r := vecResidual A b (x m)
    have hr_sum : weightedL1VecNorm u r ≤ (∑ j : ι, u j / β j) * (β i * ‖r i‖) := by
      rw [weightedL1VecNorm_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show u j * ‖r j‖ = (u j / β j) * (β j * ‖r j‖) by
        rw [← mul_assoc, div_mul_cancel₀ _ (hβ j).ne']]
      exact mul_le_mul_of_nonneg_left
        ((isWeightedResidualGreedy_def A b β idx x).mp hgr m j) (div_pos (hu j) (hβ j)).le
    have hlow : (π i / γTilde i) * weightedL1VecNorm u r ≤
        (1 - weightedL1ColSum u (rightJacobiIter A) i) * u i * ‖r i‖ := by
      have hmul := mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hden).mpr hr_sum)
        (div_pos (div_pos (hu i) (hβ i)) (inv_pos.mpr (one_sub_weightedL1ColSum_pos hop i))).le
      refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
      · dsimp only [π]; rw [div_eq_mul_inv (u i / β i)]; ring
      · rw [div_eq_mul_inv (u i / β i),
          show (γTilde i)⁻¹ = 1 - weightedL1ColSum u (rightJacobiIter A) i from inv_inv _]
        calc (u i / β i * (1 - weightedL1ColSum u (rightJacobiIter A) i)) * (β i * ‖r i‖)
            = (1 - weightedL1ColSum u (rightJacobiIter A) i) * (u i / β i * β i) * ‖r i‖ := by
                ring
          _ = _ := by rw [div_mul_cancel₀ _ (hβ i).ne']
    have hα_mul : αGr * weightedL1VecNorm u r ≤ (π i / γTilde i) * weightedL1VecNorm u r :=
      mul_le_mul_of_nonneg_right (Finset.inf'_le (fun j ↦ π j / γTilde j) (Finset.mem_univ i))
        (weightedL1VecNorm_nonneg (fun j ↦ (hu j).le) r)
    rw [(isRelaxSeq_def _ _ idx x).mp hseq m]
    calc weightedL1VecNorm u
          (vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) i (x m)))
        ≤ weightedL1VecNorm u r -
            (1 - weightedL1ColSum u (rightJacobiIter A) i) * u i * ‖r i‖ :=
            weightedL1VecNorm_vecResidual_relaxStep_jacobi_le hA.diag_ne_zero hu b (x m) i
      _ ≤ weightedL1VecNorm u r - αGr * weightedL1VecNorm u r :=
            sub_le_sub_left (hα_mul.trans hlow) _
      _ = (1 - αGr) * weightedL1VecNorm u r := by ring
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc]; exact (hstep k).trans (mul_le_mul_of_nonneg_left ih h1α)

/-- Repaired Gauss–Southwell convergence bound in `‖r^k‖_{1,u}` under the optimal greedy weights
`βOpt j = (1 - weightedL1ColSum u (rightJacobiIter A) j) * u j`:
`‖r^k‖_{1,u} ≤ (1 - αOpt)^k * ‖r^0‖_{1,u}`. -/
theorem weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) (b : ι → 𝕜)
    {idx : ℕ → ι} {x : ℕ → ι → 𝕜} (hseq : IsRelaxSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) idx x)
    (hgr : IsWeightedResidualGreedy A b
      (fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j) * u j) idx x) (k : ℕ) :
    let ρTilde : ι → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter A) j
    let γTilde : ι → ℝ := fun j ↦ (1 - ρTilde j)⁻¹
    let αOpt : ℝ := (∑ l, γTilde l)⁻¹
    weightedL1VecNorm u (vecResidual A b (x k)) ≤
      (1 - αOpt) ^ k * weightedL1VecNorm u (vecResidual A b (x 0)) := by
  intro ρTilde γTilde αOpt
  have hop := hA.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos hu hu_pos
  have hβ_eq : (fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j) * u j) =
      fun j ↦ u j / (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹ :=
    funext fun j ↦ by rw [div_inv_eq_mul, mul_comm]
  have hopt := (weightedL1GreedyAlpha_opt_eq hu hop).2
  rw [← hβ_eq] at hopt
  simpa only [hopt] using weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedResidualGreedy hA hu
    hu_pos b (fun j ↦ mul_pos (one_sub_weightedL1ColSum_pos hop j) (hu j)) hseq hgr k

/-- Canonical `greedyResidualSeq` instantiation of
`weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy`. -/
theorem weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j)
    (b x₀ : ι → 𝕜) (k : ℕ) :
    let ρTilde : ι → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter A) j
    let γTilde : ι → ℝ := fun j ↦ (1 - ρTilde j)⁻¹
    let αOpt : ℝ := (∑ l, γTilde l)⁻¹
    let βOpt : ι → ℝ := fun j ↦ (1 - ρTilde j) * u j
    weightedL1VecNorm u
        (vecResidual A b (greedyResidualSeq A A.jacobiIter b (A.diagPart⁻¹ *ᵥ b) βOpt x₀ k)) ≤
      (1 - αOpt) ^ k * weightedL1VecNorm u (vecResidual A b x₀) :=
  let ρTilde : ι → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter A) j
  let βOpt : ι → ℝ := fun j ↦ (1 - ρTilde j) * u j
  let hcan :=
    isWeightedResidualGreedy_greedyResidualSeq A A.jacobiIter b (A.diagPart⁻¹ *ᵥ b) βOpt x₀
  by simpa only [greedyResidualSeq_zero] using
    weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy
      hA hu hu_pos b hcan.1 hcan.2 k

end Bounds

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma finTwo_ex_isHMatrix : (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).IsHMatrix := by
  rw [isHMatrix_finTwo_iff]; norm_num

private lemma finTwo_ex_u41_cmp :
    ∀ j, 0 < ((![4, 1] : Fin 2 → ℝ) ᵥ*
      (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).comparisonMatrix) j :=
  fun j ↦ by fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma finTwo_ex_jacobiIter_colSum_u41 :
    weightedL1ColSum ![4, 1] (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).jacobiIter 0 = 3 / 40 ∧
      weightedL1ColSum ![4, 1] (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).jacobiIter 1 = 4 :=
  ⟨by rw [weightedL1ColSum_def, Fin.sum_univ_two, jacobiIter_apply_self,
        jacobiIter_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; simp; norm_num,
   by rw [weightedL1ColSum_def, Fin.sum_univ_two, jacobiIter_apply_self,
        jacobiIter_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]; simp⟩

/-- Counterexamples for the left-Jacobi and `1 / ‖A j j‖`-greedy variants in `‖·‖_{1,u}`:
(a) on `A = Matrix.of ![![1, 1], ![3, 10]]` with `u = ![4, 1]` (`u ᵥ* ⟨A⟩ > 0`), `ρ_1 = 4 > 1`
and `α = -3 / 2 < 0`; (b) on `A = diagonal ![1, 10]` with `u = ![1, 1]`, `b = 0`, `x₀ = ![2, 1]`,
the greedy pick rule with `1 / ‖A j j‖` yields `6 = (1 - α_opt) ‖r^0‖_{1,u} < ‖r^1‖_{1,u} = 10`.
-/
theorem erratum_gs_h_conv2_counterexample :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
     let u : Fin 2 → ℝ := ![4, 1]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ρ : Fin 2 → ℝ := fun j ↦ weightedL1ColSum u A.jacobiIter j
     let γ : Fin 2 → ℝ := fun j ↦ (1 - ρ j)⁻¹
     let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
     A.IsHMatrix ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
       ρ 1 = 4 ∧ 1 < ρ 1 ∧ α = -3 / 2 ∧ α < 0) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 10]
     let u : Fin 2 → ℝ := ![1, 1]
     let b : Fin 2 → ℝ := ![0, 0]
     let x₀ : Fin 2 → ℝ := ![2, 1]
     let ρTilde : Fin 2 → ℝ := fun j ↦ weightedL1ColSum u (rightJacobiIter A) j
     let γTilde : Fin 2 → ℝ := fun j ↦ (1 - ρTilde j)⁻¹
     let αOpt : ℝ := (∑ l, γTilde l)⁻¹
     let βSrc : Fin 2 → ℝ := fun j ↦ (1 - ρTilde j) * u j / ‖A j j‖
     let x : ℕ → Fin 2 → ℝ := greedyResidualSeq A A.jacobiIter b (A.diagPart⁻¹ *ᵥ b) βSrc x₀
     let idx : ℕ → Fin 2 := fun k ↦ greedyResidualStep A b βSrc (x k)
     A.IsHMatrix ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
       (∀ j, weightedL1ColSum u A.jacobiIter j = 0 ∧ ρTilde j = 0) ∧
       αOpt = 1 / 2 ∧
       IsRelaxSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) idx x ∧
       IsWeightedResidualGreedy A b (fun j ↦ (1 - 0) * u j / ‖A j j‖) idx x ∧
       (1 - αOpt) ^ 1 * weightedL1VecNorm u (vecResidual A b x₀) = 6 ∧
       weightedL1VecNorm u (vecResidual A b (x 1)) = 10 ∧
       (1 - αOpt) ^ 1 * weightedL1VecNorm u (vecResidual A b x₀) <
         weightedL1VecNorm u (vecResidual A b (x 1))) := by
  have hα : let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
      let u : Fin 2 → ℝ := ![4, 1]
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let γ : Fin 2 → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j) = -3 / 2 := by
    intro A u p γ
    obtain ⟨hρ0, hρ1⟩ := finTwo_ex_jacobiIter_colSum_u41
    have h0 : p 0 / γ 0 = 37 / 80 := by dsimp [p, γ, A, u]; rw [hρ0]; norm_num
    have h1 : p 1 / γ 1 = -3 / 2 := by dsimp [p, γ, A, u]; rw [hρ1]; norm_num
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq h1)
      (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
        rcases finTwo_eq j with rfl | rfl <;> [linarith [h0]; exact h1.symm.le])
  refine ⟨⟨finTwo_ex_isHMatrix, fun i ↦ by fin_cases i <;> norm_num,
    finTwo_ex_u41_cmp, finTwo_ex_jacobiIter_colSum_u41.2,
    by dsimp only; rw [finTwo_ex_jacobiIter_colSum_u41.2]; norm_num,
    hα, by dsimp only; rw [hα]; norm_num⟩, ?_⟩
  intro A u b x₀ ρTilde γTilde αOpt βSrc x idx
  have hA : A.IsHMatrix := (isHMatrix_diagonal_iff _).mpr fun i ↦ by fin_cases i <;> norm_num
  have hjac : A.jacobiIter = 0 := by ext i j; by_cases hij : i = j <;> simp [A, hij]
  have hrjac : rightJacobiIter A = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; exact rightJacobiIter_apply_diag (hA.diag_ne_zero _)
    · simp [A, hij]
  have hcol0 : ∀ j, weightedL1ColSum u A.jacobiIter j = 0 ∧ ρTilde j = 0 := fun j ↦ by
    dsimp only [ρTilde]; rw [hjac, hrjac, weightedL1ColSum_zero]; exact ⟨rfl, rfl⟩
  have hα_eq : αOpt = 1 / 2 := by
    dsimp only [αOpt, γTilde]
    simp [fun j ↦ show (1 - ρTilde j)⁻¹ = 1 by rw [(hcol0 j).2]; norm_num]
  have hcan := isWeightedResidualGreedy_greedyResidualSeq A A.jacobiIter b
    (A.diagPart⁻¹ *ᵥ b) βSrc x₀
  have hβ_eq : βSrc = fun j ↦ (1 - 0) * u j / ‖A j j‖ :=
    funext fun j ↦ by dsimp only [βSrc]; rw [(hcol0 j).2]
  have hres0 : vecResidual A b x₀ = ![-2, -10] := by
    ext i; fin_cases i <;> simp [A, b, x₀, mulVec_diagonal]
  have hidx0 : idx 0 = 0 := by
    have hpick := (isWeightedResidualGreedy_def _ _ _ _ _).mp hcan.2 0 0
    change βSrc 0 * ‖vecResidual A b x₀ 0‖ ≤ βSrc (idx 0) * ‖vecResidual A b x₀ (idx 0)‖ at hpick
    rw [show βSrc = ![1, 1 / 10] from by rw [hβ_eq]; ext j; fin_cases j <;> simp [u, A],
      hres0] at hpick
    rcases finTwo_eq (idx 0) with h0 | h1 <;> [exact h0; (rw [h1] at hpick; norm_num at hpick)]
  have hx1 : x 1 = ![0, 1] := by
    have hseq0 := (isRelaxSeq_def _ _ idx x).mp hcan.1 0
    dsimp only [x] at hseq0 ⊢
    rw [hseq0, greedyResidualSeq_zero, hidx0, hjac,
      show b = 0 from funext fun i ↦ by fin_cases i <;> rfl, mulVec_zero]
    ext i; fin_cases i <;> simp [relaxStep_apply_self, relaxStep_apply_ne, x₀]
  have hnorm0 : weightedL1VecNorm u (vecResidual A b x₀) = 12 := by
    rw [hres0, weightedL1VecNorm_def, Fin.sum_univ_two]; simp [u]; norm_num
  have hnorm1 : weightedL1VecNorm u (vecResidual A b (x 1)) = 10 := by
    rw [hx1, weightedL1VecNorm_def, Fin.sum_univ_two]; simp [A, b, u, mulVec_diagonal]
  exact ⟨hA, fun i ↦ by fin_cases i <;> norm_num [u],
    fun j ↦ by fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, A, u],
    hcol0, hα_eq, hcan.1, hβ_eq ▸ hcan.2, by rw [hα_eq, hnorm0]; norm_num, hnorm1,
    by rw [hα_eq, hnorm0, hnorm1]; norm_num⟩

private lemma const_colSum_opt_params {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ℝ}
    (hρ : ρ < 1) {f : ι → ℝ} (hf : ∀ j, f j = ρ) :
    let γ : ι → ℝ := fun j ↦ (1 - f j)⁻¹
    (∑ l, γ l)⁻¹ = (1 - ρ) / Fintype.card ι ∧
      ∀ i, γ i / ∑ l, γ l = (Fintype.card ι : ℝ)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hγ : ∀ j, (1 - f j)⁻¹ = (1 - ρ)⁻¹ := fun j ↦ by rw [hf j]
  refine ⟨?_, fun i ↦ ?_⟩ <;> dsimp only <;>
    simp_rw [hγ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  · field_simp [sub_ne_zero.mpr hρ.ne', hcard]

private lemma weightedL1ColSum_eq_of_vecMul_entrywiseAbs {ι K : Type*} [Fintype ι]
    [SeminormedAddCommGroup K] {M : Matrix ι ι K} {u : ι → ℝ} (hu : ∀ i, 0 < u i) {ρ : ℝ}
    (hu_eig : u ᵥ* M.entrywiseAbs = ρ • u) (j : ι) : weightedL1ColSum u M j = ρ := by
  have hj : (u ᵥ* M.entrywiseAbs) j = ρ * u j := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hu_eig j
  rw [vecMul_entrywiseAbs_eq_mul_weightedL1ColSum (hu j).ne'] at hj
  exact mul_left_cancel₀ (hu j).ne' (hj.trans (mul_comm ρ (u j)))

section PerronRemarks

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedField 𝕜] {A : Matrix ι ι 𝕜}

/-- If `u > 0` is a left Perron eigenvector of `|rightJacobiIter A|` with Perron root `ρ < 1`,
then `u ᵥ* ⟨A⟩ > 0`, every right-Jacobi weighted column sum equals `ρ`, and uniform sampling
attains the optimal rate `(1 - ρ) / card ι` in the `‖r^k‖_{1,u}` convergence theorem. -/
theorem vecMul_comparisonMatrix_of_vecMul_rightJacobiIter_perron (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {ρ : ℝ} (hρ : ρ < 1)
    (hu_eig : u ᵥ* (rightJacobiIter A).entrywiseAbs = ρ • u) :
    (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
      (∀ j, weightedL1ColSum u (rightJacobiIter A) j = ρ) ∧
      let γTilde : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u (rightJacobiIter A) j)⁻¹
      (∑ l, γTilde l)⁻¹ = (1 - ρ) / Fintype.card ι ∧
        ∀ i, γTilde i / ∑ l, γTilde l = (Fintype.card ι : ℝ)⁻¹ :=
  have hcol := weightedL1ColSum_eq_of_vecMul_entrywiseAbs hu hu_eig
  ⟨(vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_rightJacobiIter_lt_one
      hA.diag_ne_zero hu).mpr fun j ↦ (hcol j).symm ▸ hρ, hcol, const_colSum_opt_params hρ hcol⟩

/-- If `u > 0` is a left Perron eigenvector of `|A.jacobiIter|` with Perron root `ρ < 1`, then
`w i = u i / ‖A i i‖` satisfies `w ᵥ* ⟨A⟩ > 0`, every left-Jacobi weighted column sum equals `ρ`,
and uniform sampling attains the optimal rate `(1 - ρ) / card ι` in the `‖r^k‖_{1,w}` theorem. -/
theorem vecMul_comparisonMatrix_of_vecMul_jacobiIter_perron (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {ρ : ℝ} (hρ : ρ < 1)
    (hu_eig : u ᵥ* A.jacobiIter.entrywiseAbs = ρ • u) :
    let w : ι → ℝ := fun i ↦ u i / ‖A i i‖
    (∀ i, 0 < w i) ∧ (∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) ∧
      (∀ j, weightedL1ColSum u A.jacobiIter j = ρ) ∧
      let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
      (∑ l, γ l)⁻¹ = (1 - ρ) / Fintype.card ι ∧
        ∀ i, γ i / ∑ l, γ l = (Fintype.card ι : ℝ)⁻¹ :=
  let w : ι → ℝ := fun i ↦ u i / ‖A i i‖
  let hw : ∀ i, 0 < w i := fun i ↦ div_pos (hu i) (hA.norm_diag_pos i)
  let hcol := weightedL1ColSum_eq_of_vecMul_entrywiseAbs hu hu_eig
  let hu_diag : (fun i ↦ ‖A i i‖ * w i) = u := funext fun i ↦
    mul_div_cancel₀ _ (hA.norm_diag_pos i).ne'
  ⟨hw, (vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_diag_norm_jacobiIter_lt_one
      hA.diag_ne_zero hw).mpr fun j ↦ by rw [hu_diag, hcol j]; exact hρ,
    hcol, const_colSum_opt_params hρ hcol⟩

end PerronRemarks

/-- Witness separating left Perron eigenvectors of `|A.jacobiIter|` from `u ᵥ* ⟨A⟩ > 0`: for the
irreducible H-matrix `A = Matrix.of ![![1, 1], ![3, 10]]`, the left Perron eigenvector `u` of
`|A.jacobiIter|` satisfies `(u ᵥ* ⟨A⟩) 0 < 0` (whereas `w_i = u_i / ‖A i i‖` satisfies
`w ᵥ* ⟨A⟩ > 0`). -/
theorem exists_leftPerron_jacobiIter_not_vecMul_comparisonMatrix_pos :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
    ∃ u : Fin 2 → ℝ,
      A.IsHMatrix ∧ A.jacobiIter.entrywiseAbs.IsIrreducible ∧
      (∀ i, 0 < u i) ∧ u ᵥ* A.jacobiIter.entrywiseAbs = perronRoot A.jacobiIter.entrywiseAbs • u ∧
      (u ᵥ* A.comparisonMatrix) 0 < 0 := by
  intro A
  have hA : A.IsHMatrix := finTwo_ex_isHMatrix
  have hIrr : A.jacobiIter.entrywiseAbs.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos A.jacobiIter.entrywiseAbs_isEntrywiseNonneg]
    have h01 : 0 < A.jacobiIter.entrywiseAbs 0 1 := by
      rw [entrywiseAbs_jacobiIter_apply_ne A (by decide : (0 : Fin 2) ≠ 1)]; simp [A]
    have h10 : 0 < A.jacobiIter.entrywiseAbs 1 0 := by
      rw [entrywiseAbs_jacobiIter_apply_ne A (by decide : (1 : Fin 2) ≠ 0)]; simp [A]
    intro i j; rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · exact ⟨2, by norm_num, by
        rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
        linarith [mul_pos h01 h10, mul_self_nonneg (A.jacobiIter.entrywiseAbs 0 0)]⟩
    · exact ⟨1, by norm_num, by simpa using h01⟩
    · exact ⟨1, by norm_num, by simpa using h10⟩
    · exact ⟨2, by norm_num, by
        rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
        linarith [mul_pos h10 h01, mul_self_nonneg (A.jacobiIter.entrywiseAbs 1 1)]⟩
  obtain ⟨u, hu, hu_eig⟩ := exists_pos_vecMul_eq_perronRoot_of_isIrreducible hIrr
  have hρ_lt := hA.perronRoot_entrywiseAbs_jacobiIter_lt_one
  have hu1 : (u ᵥ* A.jacobiIter.entrywiseAbs) 1 = u 0 := by
    rw [vecMul, dotProduct, Fin.sum_univ_two, entrywiseAbs_jacobiIter_apply_ne A (by decide),
      entrywiseAbs_jacobiIter_apply_self]; simp [A]
  have hu_rel : u 0 = perronRoot A.jacobiIter.entrywiseAbs * u 1 := by
    simpa only [hu1, Pi.smul_apply, smul_eq_mul] using congrFun hu_eig 1
  have hcmp0 : (u ᵥ* A.comparisonMatrix) 0 = u 0 - 3 * u 1 := by
    rw [vecMul, dotProduct, Fin.sum_univ_two, comparisonMatrix_apply_self,
      comparisonMatrix_apply_ne A (by decide : (1 : Fin 2) ≠ 0)]; simp [A]; ring
  exact ⟨u, hA, hIrr, hu, hu_eig, by rw [hcmp0, hu_rel]; nlinarith [hu 1]⟩

end GSHConv2

end Papers.arxiv_2209_03757
