module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Engsig, Qingjie Yang,
   "Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
   Acceleration", arXiv:2212.02406 (v1), https://arxiv.org/abs/2212.02406. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02406.AlgebraicIdentities
public import Papers.arxiv_2212_02406.TracePreconditioning
public import Papers.arxiv_2212_02406.OptimalityAndComplexity
public import Papers.arxiv_2212_02406.Convergence
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nested Neumann Matrix Inversion: Non-Vacuity Witnesses and Errata Counterexamples

This module provides concrete `2 × 2` witnesses showing joint satisfiability of the paper's
standing hypotheses, together with compiling counterexamples and repaired formulas for the eight
discrepancies in `README.md#formalization-notes` under standard Lean axioms.

## Main declarations

- `W0`, `W0_posDef`, `W0_trace_inv_contraction`, `W0_isUnit`,
  `W0_rayleighPowerPrecond_contraction_and_tendsto`: non-scalar SPD `2 × 2` witness and Rayleigh
  power-quotient instantiation.
- `A0`, `A0_isUnit`, `A0_one_lt_l2CondNumber`, `A0_normal_posDef`,
  `A0_normal_trace_inv_contraction`: non-orthogonal nonsingular `2 × 2` linear-system witness.
- `Wsing`, `Wsing_posSemidef`, `Wsing_ne_zero`, `Wsing_trace`, `Wsing_no_contraction`,
  `Wsing_trace_inv_no_contraction`: Erratum 1 singular PSD counterexample.
- `Wpq`, `vpq`, `Wpq_posDef`, `vpq_ne_zero`, `powerQuotientPrecond_Wpq_one`,
  `l2_opNorm_one_sub_powerQuotient_one`, `powerQuotientPrecond_Wpq_two`,
  `l2_opNorm_one_sub_powerQuotient_two_ge`, `l2_opNorm_one_sub_rayleighPowerPrecond_Wpq_lt_one`:
  Erratum 2 `Θ₂(k)` squared-norm counterexample and Rayleigh repair.
- `Walg`, `Walg_posDef`, `l2_opNorm_one_sub_trace_mul_Walg`, `alg2BuggyLoop`,
  `alg2Buggy_Walg_one_sub_mul`, `alg2BuggyLoop_Walg`, `alg2Buggy_Walg_eq_half`,
  `alg2Buggy_Walg_ne_inv_mul`, `alg2SparseFactorizedNS_Walg`, `denseNN_cost_line118_ne_line552`:
  Erratum 3 Algorithms 1 & 2 and `eq:compcost` vs `eq:cost` `N^2` count.
- `Wcns`, `chebyshevNeumannSeries_Wcns_eq_17`, `chebyshevNeumannSeries_Wcns_ne_9`: Erratum 4 CNS.
- `Wtilde_err5`, `W2_err5`, `phi2_err5`, `P_err5`, `Wtilde_err5_posDef`,
  `l2_opNorm_one_sub_one_mul_Wtilde_err5`, `normpsd_counterexample_lhs`,
  `normpsd_counterexample_rhs`, `normpsd_counterexample`, `normpsd_default_init_counterexample`,
  `nestedNeumann_Wtilde_err5_sub_inv_norm`, `nestedNeumann_Wtilde_err5_rate_ratio`,
  `nestedNeumann_Wtilde_err5_rate_exceeds`: Erratum 5.
- `one_sub_log_exp_sub_one`, `one_sub_logb_two_exp_sub_one_lt_zero`,
  `one_sub_logb_two_exp_sub_one_ne_zero`,
  `nnOrderBudgetPlusOne_hasDerivAt_exp_sub_one_ne_zero`: Erratum 6 base-2 logarithm and spurious
  `+ 1` exponent in Proof 6.
- `cor6_cns_order_off_by_one`, `cor6_cns_order_off_by_one_witness`,
  `factorizationComplexity_coeff_odd`, `factorizationComplexity_coeff_not_int`,
  `cor1_sparseCost_coeff_odd`, `cor1_sparseCost_not_int`, `cor1_sparseCost_ne_sparseFactorized`,
  `sparseFactorized_add_coeff_ne_sq`, `proof8_arithmetic_sum_plus_two_ne_sparse`,
  `proof8_dense_lt_sparse`, `proof8_dense_lt_sparse_witness`: Erratum 7 Corollary 1 & 6 sparse
  cost formulas, combined CNS order, and Proof 8 discrepancies.
- `A_cor5`, `A_cor5_isUnit`, `A_cor5_l2CondNumber`, `nnRequiredNests_exponent_lt_two`,
  `cor5_nnRequiredNests_lt_six`, `cor5_nnRequiredNests_insufficient`: Erratum 8 Corollary 5
  condition-number iteration threshold counterexample.

## Source correspondence

- `nestedNeumann.tex` (`arXiv:2212.02406v1`):
  ,  (line 118) vs  (line 552),
   (lines 130–137), ,
   /  (lines 195–205),
   (line 222), Corollary 6 combined order (line 231),
  Algorithms 1 & 2, Proof 5, Proof 6
  (`(L + 1)^{K/(L+1)+1} - 1` and `1 - \log_2(L + 1)`), and Proof 8 (lines 614–617).
-/

public section

namespace Papers.arxiv_2212_02406

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
open Matrix

/-! ### Non-degenerate intended-domain witnesses (`Fin 2 × Fin 2`) -/

section NonDegenerateWitnesses

/-- Non-degenerate symmetric positive definite `2 × 2` test matrix `[[3, 1], [1, 3]]`. -/
def W0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![1, 3]]

/-- Definitional expansion of `W0`. -/
theorem W0_def : W0 = Matrix.of ![![(3 : ℝ), 1], ![1, 3]] := by rfl

private lemma W0_isHermitian : W0.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W0_def]

/-- `W0` is positive definite. -/
theorem W0_posDef : W0.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos W0_isHermitian fun x hx ↦ ?_
  have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h.1, h.2]
  have hval : star x ⬝ᵥ (W0 *ᵥ x) = 2 * (x 0) ^ 2 + 2 * (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [W0_def, dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hval]
  rcases hx' with h0 | h1
  · have : 0 < 2 * (x 0) ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero h0)
    linarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · have : 0 < 2 * (x 1) ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero h1)
    linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- Trace normalization of `W0` satisfies strict spectral-norm contraction `< 1`. -/
theorem W0_trace_inv_contraction :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - W0.trace⁻¹ • W0‖ < 1 :=
  l2_opNorm_one_sub_trace_inv_smul_lt_one W0_posDef

/-- `W0` is nonsingular (`IsUnit W0`). -/
theorem W0_isUnit : IsUnit W0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp only [W0_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- Non-scalar instantiation of the Rayleigh power-quotient preconditioner on
`W0 = !![3, 1; 1, 3]` with `v0 = ![1, 1]`: `‖W0‖ = 4`, `rayleighPowerPrecond W0 v0 k`
eventually satisfies `‖1 - θ • W0‖ < 1`, and `rayleighPowerPrecond W0 v0 → ‖W0‖⁻¹`. -/
theorem W0_rayleighPowerPrecond_contraction_and_tendsto :
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), 1])
    ‖W0‖ = 4 ∧
      (∀ᶠ k in Filter.atTop,
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (rayleighPowerPrecond W0 v0 k : ℝ) • W0‖ < 1) ∧
      Filter.Tendsto (rayleighPowerPrecond W0 v0) Filter.atTop (nhds ‖W0‖⁻¹) := by
  dsimp only
  set v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), 1])
  have hv0_lin : W0.toEuclideanLin v0 = (4 : ℝ) • v0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [W0_def, v0, toEuclideanLin, toLpLin_apply] <;>
      norm_num
  have hv0_clm : toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W0 v0 = (4 : ℝ) • v0 := by
    apply WithLp.ofLp_injective 2
    simpa [ofLp_toEuclideanCLM, toEuclideanLin, toLpLin_apply] using
      congrArg WithLp.ofLp hv0_lin
  have hv0_norm : ‖v0‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [v0, Fin.sum_univ_two]
    norm_num
  have hv0_pos : 0 < ‖v0‖ := by rw [hv0_norm]; positivity
  have hW0_ge : 4 ≤ ‖W0‖ := by
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) W0]
    have h1 := (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W0).le_opNorm v0
    rw [hv0_clm, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    exact le_of_mul_le_mul_right h1 hv0_pos
  have hW0_le : ‖W0‖ ≤ 4 := by
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) W0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hclm_eq : toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W0 x = W0.toEuclideanLin x := by
      apply WithLp.ofLp_injective 2
      simp [ofLp_toEuclideanCLM, toEuclideanLin, toLpLin_apply]
    rw [hclm_eq]
    have hsq_diff : ‖W0.toEuclideanLin x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
      have hx_norm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hWx_norm : ‖W0.toEuclideanLin x‖ ^ 2 =
          (3 * x 0 + x 1) ^ 2 + (x 0 + 3 * x 1) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
        simp only [W0_def, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs,
          sq_abs, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [mul_pow, hx_norm, hWx_norm]
      nlinarith [sq_nonneg (x 0 - x 1)]
    nlinarith [norm_nonneg (W0.toEuclideanLin x), norm_nonneg x]
  have hW0_norm : ‖W0‖ = 4 := le_antisymm hW0_le hW0_ge
  have hv0_ne : v0 ≠ 0 := norm_pos_iff.mp hv0_pos
  have hsum_ne : ∑ j : Fin 2, ‖⟪W0_posDef.isHermitian.eigenvectorBasis j, v0⟫_ℝ‖ ^ 2 ≠ 0 := by
    rw [W0_posDef.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right v0]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0_ne)
  have hex_coeff : ∃ j : Fin 2, ⟪W0_posDef.isHermitian.eigenvectorBasis j, v0⟫_ℝ ≠ 0 := by
    by_contra! hzero
    apply hsum_ne
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
  obtain ⟨j₀, hj₀⟩ := hex_coeff
  have hj₀_eig : W0_posDef.isHermitian.eigenvalues j₀ = ‖W0‖ := by
    let b := W0_posDef.isHermitian.eigenvectorBasis
    have hL : ⟪b j₀, W0.toEuclideanLin v0⟫_ℝ = 4 * ⟪b j₀, v0⟫_ℝ := by
      rw [hv0_lin, inner_smul_right]
    have hR : ⟪b j₀, W0.toEuclideanLin v0⟫_ℝ =
        W0_posDef.isHermitian.eigenvalues j₀ * ⟪b j₀, v0⟫_ℝ := by
      have hsymm : ⟪b j₀, W0.toEuclideanLin v0⟫_ℝ = ⟪W0.toEuclideanLin (b j₀), v0⟫_ℝ := by
        rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
          W0_posDef.isHermitian.eq]
      have hWb : W0.toEuclideanLin (b j₀) = W0_posDef.isHermitian.eigenvalues j₀ • b j₀ := by
        apply WithLp.ofLp_injective 2
        simpa [toEuclideanLin, toLpLin_apply, b] using
          W0_posDef.isHermitian.mulVec_eigenvectorBasis j₀
      rw [hsymm, hWb, inner_smul_left, RCLike.conj_to_real]
    have hmul : W0_posDef.isHermitian.eigenvalues j₀ * ⟪b j₀, v0⟫_ℝ = 4 * ⟪b j₀, v0⟫_ℝ :=
      hR.symm.trans hL
    exact (mul_right_cancel₀ hj₀ hmul).trans hW0_norm.symm
  have hdom : ∃ i : Fin 2, W0_posDef.isHermitian.eigenvalues i = ‖W0‖ ∧
      ⟪W0_posDef.isHermitian.eigenvectorBasis i, v0⟫_ℝ ≠ 0 := ⟨j₀, hj₀_eig, hj₀⟩
  exact ⟨hW0_norm,
    eventually_l2_opNorm_one_sub_rayleighPowerPrecond_lt_one W0_posDef hdom,
    tendsto_rayleighPowerPrecond W0_posDef hdom⟩

/-- Nonsingular upper-triangular `2 × 2` test matrix `[[1, 1], [0, 1]]` with `l2CondNumber > 1`. -/
def A0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]

/-- Definitional expansion of `A0`. -/
theorem A0_def : A0 = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := by rfl

/-- `A0` is nonsingular (`IsUnit A0`). -/
theorem A0_isUnit : IsUnit A0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp only [A0_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

private lemma norm_A0_ge_sqrt_two : Real.sqrt 2 ≤ ‖A0‖ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v, Fin.sum_univ_two]
  have hAv : ‖A0.toEuclideanLin v‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [A0_def, v, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Fin.sum_univ_two,
      mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs]
    norm_num
  rw [← hAv]; exact (l2_opNorm_mulVec A0 v).trans_eq (by rw [hv_norm, mul_one])

private lemma norm_A0_inv_ge_one : 1 ≤ ‖A0⁻¹‖ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v, Fin.sum_univ_two]
  have hA0v : A0 *ᵥ (WithLp.ofLp v) = WithLp.ofLp v := by
    ext i; fin_cases i <;> simp [A0_def, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : IsUnit A0.det := (Matrix.isUnit_iff_isUnit_det A0).mp A0_isUnit
  have hinv_v : A0⁻¹ *ᵥ (WithLp.ofLp v) = WithLp.ofLp v := by
    rw [← hA0v, mulVec_mulVec, Matrix.nonsing_inv_mul A0 hdet, one_mulVec, hA0v]
  have hnorm_inv_v : ‖A0⁻¹.toEuclideanLin v‖ = 1 := by
    rw [← hv_norm]; congr 1; apply WithLp.ofLp_injective 2
    simpa [toEuclideanLin, toLpLin_apply] using hinv_v
  rw [← hnorm_inv_v]; exact (l2_opNorm_mulVec A0⁻¹ v).trans_eq (by rw [hv_norm, mul_one])

/-- `A0` is genuinely non-orthogonal (`1 < A0.l2CondNumber`). -/
theorem A0_one_lt_l2CondNumber : 1 < A0.l2CondNumber := by
  rw [Matrix.l2CondNumber_def]
  have hnormA : 1 < ‖A0‖ :=
    lt_of_lt_of_le (by rw [Real.lt_sqrt (by norm_num)]; norm_num) norm_A0_ge_sqrt_two
  calc
    (1 : ℝ) = 1 * 1 := by norm_num
    _ < ‖A0‖ * 1 := mul_lt_mul_of_pos_right hnormA zero_lt_one
    _ ≤ ‖A0‖ * ‖A0⁻¹‖ := mul_le_mul_of_nonneg_left norm_A0_inv_ge_one (norm_nonneg A0)

/-- The normal-equation matrix `A0ᴴ * A0` is positive definite. -/
theorem A0_normal_posDef : (A0ᴴ * A0).PosDef :=
  posDef_conjTranspose_mul_self_of_isUnit A0_isUnit

/-- Trace normalization of `A0ᴴ * A0` satisfies strict spectral-norm contraction `< 1`. -/
theorem A0_normal_trace_inv_contraction :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (A0ᴴ * A0).trace⁻¹ • (A0ᴴ * A0)‖ < 1 :=
  l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one A0_isUnit

end NonDegenerateWitnesses

/-! ### Erratum 1: Singular PSD matrices (`eq:trace`) -/

section Erratum1

/-- Nonzero singular positive semidefinite `2 × 2` matrix `[[1, 0], [0, 0]]`. -/
def Wsing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]

/-- Definitional expansion of `Wsing`. -/
theorem Wsing_def : Wsing = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by rfl

private lemma Wsing_isHermitian : Wsing.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Wsing_def]

/-- `Wsing` is positive semidefinite. -/
theorem Wsing_posSemidef : Wsing.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Wsing_isHermitian fun x ↦ ?_
  simp only [Wsing_def, dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0)]

/-- `Wsing` is nonzero. -/
theorem Wsing_ne_zero : Wsing ≠ 0 := by
  intro h; have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp [Wsing_def] at h00

/-- `Wsing` has trace `1`. -/
theorem Wsing_trace : Wsing.trace = 1 := by simp [Wsing_def, Matrix.trace, Fin.sum_univ_two]

private lemma Wsing_not_posDef : ¬ Wsing.PosDef := by
  intro hpd
  have hv : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have h1 := congr_fun h 1; simp at h1
  have hpos := hpd.dotProduct_mulVec_pos hv
  simp [Wsing_def, dotProduct, mulVec, Fin.sum_univ_two] at hpos

/-- No matrix preconditioner `Θ` can satisfy `‖1 - Θ * Wsing‖ < 1`. -/
theorem Wsing_no_contraction (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    1 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - Θ * Wsing‖ :=
  one_le_l2_opNorm_one_sub_mul_of_posSemidef_not_posDef Wsing_posSemidef Wsing_not_posDef Θ

/-- Trace normalization `Wsing.trace⁻¹ • 1` fails to contract on `Wsing`. -/
theorem Wsing_trace_inv_no_contraction :
    1 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - Wsing.trace⁻¹ • Wsing‖ := by
  simpa [Matrix.smul_mul] using
    Wsing_no_contraction (Wsing.trace⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))

end Erratum1

/-! ### Erratum 2: Squared norms in `Θ₂(k)` (`eq:trace`) -/

section Erratum2

/-- Scalar positive definite `2 × 2` test matrix `(1 / 4) • 1`. -/
noncomputable def Wpq : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `Wpq`. -/
theorem Wpq_def : Wpq = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Standard unit test vector `e₀ = [1, 0]` in `EuclideanSpace ℝ (Fin 2)`. -/
def vpq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional expansion of `vpq`. -/
theorem vpq_def : vpq = WithLp.toLp 2 ![1, 0] := by rfl

/-- `Wpq` is positive definite. -/
theorem Wpq_posDef : Wpq.PosDef := by
  rw [Wpq_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)

/-- `vpq` is nonzero. -/
theorem vpq_ne_zero : vpq ≠ 0 := by
  intro h; have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp u 0) h
  simp [vpq_def] at h0

private lemma Wpq_pow_norm_vpq (k : ℕ) :
    ‖(Wpq ^ k).toEuclideanLin vpq‖ = (1 / 4 : ℝ) ^ k := by
  have hvec : (Wpq ^ k).toEuclideanLin vpq = ((1 / 4 : ℝ) ^ k) • vpq := by
    apply WithLp.ofLp_injective 2
    rw [Wpq_def, smul_pow, one_pow, toEuclideanLin, toLpLin_apply]
    simp [Matrix.smul_mulVec]
  have hvnorm : ‖vpq‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [vpq_def, Fin.sum_univ_two]
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), hvnorm, mul_one]

/-- At `k = 1`, `powerQuotientPrecond Wpq vpq 1 = 8`. -/
theorem powerQuotientPrecond_Wpq_one : powerQuotientPrecond Wpq vpq 1 = 8 := by
  rw [powerQuotientPrecond_def, Wpq_pow_norm_vpq 1, Wpq_pow_norm_vpq 2]; norm_num

/-- At `k = 1`, `powerQuotientPrecond Wpq vpq 1` gives `‖1 - θ • Wpq‖ = 1` (fails `< 1`). -/
theorem l2_opNorm_one_sub_powerQuotient_one :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (powerQuotientPrecond Wpq vpq 1 : ℝ) • Wpq‖ = 1 := by
  rw [powerQuotientPrecond_Wpq_one, Wpq_def, smul_smul]
  have hscal : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (8 * (1 / 4 : ℝ)) • 1 =
      diagonal (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hscal, l2_opNorm_diagonal, pi_norm_const]; norm_num

/-- At `k = 2`, `powerQuotientPrecond Wpq vpq 2 = 32 / 3`. -/
theorem powerQuotientPrecond_Wpq_two : powerQuotientPrecond Wpq vpq 2 = 32 / 3 := by
  rw [powerQuotientPrecond_def, Wpq_pow_norm_vpq 2, Wpq_pow_norm_vpq 3]; norm_num

/-- At `k = 2`, `powerQuotientPrecond Wpq vpq 2` gives `5 / 3 ≤ ‖1 - θ • Wpq‖` (fails `< 1`). -/
theorem l2_opNorm_one_sub_powerQuotient_two_ge :
    (5 / 3 : ℝ) ≤
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (powerQuotientPrecond Wpq vpq 2 : ℝ) • Wpq‖ := by
  rw [powerQuotientPrecond_Wpq_two, Wpq_def, smul_smul]
  have hscal : (1 : Matrix (Fin 2) (Fin 2) ℝ) - ((32 / 3 : ℝ) * (1 / 4 : ℝ)) • 1 =
      diagonal (fun _ : Fin 2 ↦ (-5 / 3 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hscal, l2_opNorm_diagonal, pi_norm_const]; norm_num

/-- In contrast, `rayleighPowerPrecond Wpq vpq k` satisfies `< 1` for all `k ≥ 1`. -/
theorem l2_opNorm_one_sub_rayleighPowerPrecond_Wpq_lt_one {k : ℕ} (hk : 1 ≤ k) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (rayleighPowerPrecond Wpq vpq k : ℝ) • Wpq‖ < 1 := by
  have hray : rayleighPowerPrecond Wpq vpq k = 4 * (k : ℝ) / ((k : ℝ) + 1) := by
    rw [rayleighPowerPrecond_def, Wpq_pow_norm_vpq k, Wpq_pow_norm_vpq (k + 1), pow_succ]
    have hpow : ((1 / 4 : ℝ) ^ k) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hWnorm : ‖Wpq‖ = 1 / 4 := by
    have hdiag : Wpq = diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
      rw [Wpq_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag, l2_opNorm_diagonal, pi_norm_const]; norm_num
  have hiff := l2_opNorm_one_sub_smul_lt_one_iff Wpq_posDef (rayleighPowerPrecond Wpq vpq k)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hiff
  rw [hiff, hray, hWnorm]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

end Erratum2

/-! ### Erratum 3: Algorithms 1 & 2 (`Trace(W)` vs `Trace(W)⁻¹`, `1 - Z * Wtilde`) -/

section Erratum3

/-- Scalar positive definite `2 × 2` matrix `2 • 1` showing `W.trace • W` diverges. -/
noncomputable def Walg : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `Walg`. -/
theorem Walg_def : Walg = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- `Walg` is positive definite. -/
theorem Walg_posDef : Walg.PosDef := by rw [Walg_def]; exact Matrix.PosDef.one.smul zero_lt_two

private lemma Walg_trace : Walg.trace = 4 := by simp [Walg_def, Matrix.trace]; norm_num

/-- Using uninverted `Walg.trace` gives `‖1 - Walg.trace • Walg‖ = 7` (fails `< 1`). -/
theorem l2_opNorm_one_sub_trace_mul_Walg :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg.trace • Walg‖ = 7 := by
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg.trace • Walg =
      diagonal (fun _ : Fin 2 ↦ (-7 : ℝ)) := by
    rw [Walg_trace, Walg_def, smul_smul]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hdiag, l2_opNorm_diagonal, pi_norm_const]; norm_num

/-- Literal pseudocode loop of Algorithm 2 using `P_id = 1 - Z * Wtilde` starting at `Z = B`. -/
noncomputable def alg2BuggyLoop {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (Wtilde B : Matrix n n 𝕜) : ℕ → Matrix n n 𝕜
  | 0 => B
  | j + 1 => alg2BuggyLoop Wtilde B j + (1 - B * Wtilde) ^ (2 ^ j) * alg2BuggyLoop Wtilde B j

/-- Initial state of `alg2BuggyLoop`. -/
@[simp, grind =] theorem alg2BuggyLoop_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (Wtilde B : Matrix n n 𝕜) : alg2BuggyLoop Wtilde B 0 = B := by rfl

/-- Step relation of `alg2BuggyLoop`. -/
@[simp, grind =] theorem alg2BuggyLoop_succ {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (Wtilde B : Matrix n n 𝕜) (j : ℕ) :
    alg2BuggyLoop Wtilde B (j + 1) =
      alg2BuggyLoop Wtilde B j + (1 - B * Wtilde) ^ (2 ^ j) * alg2BuggyLoop Wtilde B j := by rfl

/-- On `Walg = 2 • 1` and `B = 2 • 1`, `1 - B * (Walg.trace⁻¹ • Walg) = 0 ≠ 1 - Wtilde`. -/
theorem alg2Buggy_Walg_one_sub_mul :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg * (Walg.trace⁻¹ • Walg) = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg * (Walg.trace⁻¹ • Walg) ≠
        1 - Walg.trace⁻¹ • Walg := by
  have hprod : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg * (Walg.trace⁻¹ • Walg) = 0 := by
    rw [Walg_trace, Walg_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hprod, ?_⟩
  rw [hprod]; intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp [Walg_def] at h00; norm_num at h00

/-- Consequently, `alg2BuggyLoop (Walg.trace⁻¹ • Walg) Walg s` stalls at `Walg`. -/
theorem alg2BuggyLoop_Walg (s : ℕ) :
    alg2BuggyLoop (Walg.trace⁻¹ • Walg) Walg s = Walg := by
  have hpid := alg2Buggy_Walg_one_sub_mul.1
  induction s with
  | zero => exact alg2BuggyLoop_zero _ _
  | succ s ih =>
    rw [alg2BuggyLoop_succ, ih, hpid, zero_pow (pow_ne_zero s two_ne_zero), Matrix.zero_mul,
      add_zero]

/-- Scaled output `Walg.trace⁻¹ • alg2BuggyLoop ...` evaluates to `(1 / 2) • 1`. -/
theorem alg2Buggy_Walg_eq_half (s : ℕ) :
    Walg.trace⁻¹ • alg2BuggyLoop (Walg.trace⁻¹ • Walg) Walg s =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [alg2BuggyLoop_Walg, Walg_trace, Walg_def, smul_smul]; norm_num

/-- Scaled output `Walg.trace⁻¹ • alg2BuggyLoop ...` differs from `Walg⁻¹ * Walg = 1`. -/
theorem alg2Buggy_Walg_ne_inv_mul (s : ℕ) :
    Walg.trace⁻¹ • alg2BuggyLoop (Walg.trace⁻¹ • Walg) Walg s ≠ Walg⁻¹ * Walg := by
  have hdet : IsUnit Walg.det := by rw [Walg_def, Matrix.det_fin_two]; simp
  rw [alg2Buggy_Walg_eq_half, Matrix.nonsing_inv_mul Walg hdet]
  intro h; have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp at h00

/-- In contrast, `alg2SparseFactorizedNS Walg Walg s` equals `(1 - (1 / 2) ^ (2 ^ s)) • 1`. -/
theorem alg2SparseFactorizedNS_Walg (s : ℕ) :
    alg2SparseFactorizedNS Walg Walg s =
      (1 - (1 / 2 : ℝ) ^ (2 ^ s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hres : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg.trace⁻¹ • Walg =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Walg_trace, Walg_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hsum : (∑ m ∈ Finset.range (2 ^ s),
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Walg.trace⁻¹ • Walg) ^ m) =
      (∑ m ∈ Finset.range (2 ^ s), (1 / 2 : ℝ) ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hres, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_pow, one_pow]
  have hgeom : (∑ m ∈ Finset.range (2 ^ s), (1 / 2 : ℝ) ^ m) =
      2 * (1 - (1 / 2 : ℝ) ^ (2 ^ s)) := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (2 ^ s)]; ring
  rw [alg2SparseFactorizedNS_eq_neumannSeries_mul, neumannSeries_def,
    Nat.sub_add_cancel Nat.one_le_two_pow, Matrix.one_mul, Matrix.mul_one, hsum, hgeom,
    Walg_trace, Walg_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul]
  congr 1; ring

/-- Line 118 (`eq:compcost`) writes `(i + 1) * (L + 1) * N ^ 2` rather than line 552 (`eq:cost`)
`i * (L + 1) * N ^ 2`, so the two addition counts and total operation counts differ whenever
`1 ≤ N`. -/
theorem denseNN_cost_line118_ne_line552 {N i L : ℕ} (hN : 1 ≤ N) :
    (i + 1) * (L + 1) * N ^ 2 ≠ i * (L + 1) * N ^ 2 ∧
      i * (L + 1) * N ^ 3 + (i + 1) * (L + 1) * N ^ 2 ≠ denseNNOps N i L := by
  rw [denseNNOps_def]
  have hN2 : 0 < N ^ 2 := Nat.pow_pos hN
  have hdiff : 0 < (L + 1) * N ^ 2 := Nat.mul_pos (Nat.succ_pos L) hN2
  have hexp : (i + 1) * (L + 1) * N ^ 2 = i * (L + 1) * N ^ 2 + (L + 1) * N ^ 2 := by ring
  exact ⟨by omega, by omega⟩

end Erratum3

/-! ### Erratum 4: Corollary 4 CNS order `(T + 1) * 3 ^ (i + 1) - 1` vs `3 ^ ((i + 1) * T)` -/

section Erratum4

/-- Scalar `2 × 2` test matrix `(1 / 2) • 1` for Corollary 4 CNS order disproof. -/
noncomputable def Wcns : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `Wcns`. -/
theorem Wcns_def : Wcns = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

private lemma neumannSeries_Wcns_one_apply (L : ℕ) :
    neumannSeries Wcns 1 L =
      (∑ k ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hres : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ) * Wcns =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.one_mul, Wcns_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [neumannSeries_def, Matrix.mul_one, hres, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_pow, one_pow]

/-- At `i = 1`, `T = 1`, `chebyshevNeumannSeries Wcns 1 1 1` equals `neumannSeries Wcns 1 17`. -/
theorem chebyshevNeumannSeries_Wcns_eq_17 :
    chebyshevNeumannSeries Wcns 1 1 1 = neumannSeries Wcns 1 17 := by
  rw [chebyshevNeumannSeries_eq_neumannSeries]; norm_num

/-- At `i = 1`, `T = 1`, `chebyshevNeumannSeries Wcns 1 1 1` differs from the claimed order
`3 ^ ((1 + 1) * 1) = 9`. -/
theorem chebyshevNeumannSeries_Wcns_ne_9 :
    chebyshevNeumannSeries Wcns 1 1 1 ≠ neumannSeries Wcns 1 (3 ^ ((1 + 1) * 1)) := by
  rw [chebyshevNeumannSeries_Wcns_eq_17, show 3 ^ ((1 + 1) * 1) = 9 by norm_num,
    neumannSeries_Wcns_one_apply 17, neumannSeries_Wcns_one_apply 9]
  intro h; have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hsplit : Finset.range (17 + 1) = Finset.range (9 + 1) ∪ Finset.Ico (9 + 1) (17 + 1) := by
    ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (9 + 1)) (Finset.Ico (9 + 1) (17 + 1)) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hpos : 0 < ∑ k ∈ Finset.Ico (9 + 1) (17 + 1), (1 / 2 : ℝ) ^ k :=
    Finset.sum_pos (fun k _ ↦ by positivity) ⟨10, by simp [Finset.mem_Ico]⟩
  rw [hsplit, Finset.sum_union hdisj] at h00
  linarith

end Erratum4

/-! ### Erratum 5: Proof 5 inequalities (`eq:normpsd` and `μ ≤ 1 / ‖φ₀‖ ^ L`) -/

section Erratum5

/-- Counterexample matrix `Wtilde = (3 / 2) • 1` satisfying `‖1 - 1 * Wtilde‖ < 1`. -/
noncomputable def Wtilde_err5 : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `Wtilde_err5`. -/
theorem Wtilde_err5_def : Wtilde_err5 = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Scalar `2 × 2` test matrix `W₂ = (1 / 2) • 1` for `eq:normpsd` disproof. -/
noncomputable def W2_err5 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `W2_err5`. -/
theorem W2_err5_def : W2_err5 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Scalar `2 × 2` preconditioner `φ₂ = 3 • 1` for `eq:normpsd` disproof. -/
noncomputable def phi2_err5 : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `phi2_err5`. -/
theorem phi2_err5_def : phi2_err5 = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Residual matrix `P = 1 - φ₂ * W₂ = (-1 / 2) • 1`. -/
noncomputable def P_err5 : Matrix (Fin 2) (Fin 2) ℝ := 1 - phi2_err5 * W2_err5

/-- Definitional expansion of `P_err5`. -/
theorem P_err5_def : P_err5 = 1 - phi2_err5 * W2_err5 := by rfl

/-- `Wtilde_err5` is positive definite. -/
theorem Wtilde_err5_posDef : Wtilde_err5.PosDef := by
  rw [Wtilde_err5_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3 / 2)

/-- `Wtilde_err5` satisfies `‖1 - 1 * Wtilde_err5‖ = 1 / 2` (hence `< 1`). -/
theorem l2_opNorm_one_sub_one_mul_Wtilde_err5 :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5‖ = 1 / 2 := by
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5 =
      diagonal (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) := by
    rw [Matrix.one_mul, Wtilde_err5_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hdiag, l2_opNorm_diagonal, pi_norm_const]; norm_num

/-- Strict spectral-norm contraction `‖1 - 1 * Wtilde_err5‖ < 1`. -/
theorem l2_opNorm_one_sub_one_mul_Wtilde_err5_lt_one :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5‖ < 1 := by
  rw [l2_opNorm_one_sub_one_mul_Wtilde_err5]; norm_num

private lemma P_err5_eq : P_err5 = (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [P_err5_def, phi2_err5_def, W2_err5_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Left-hand side of `eq:normpsd` at `i = 2, L = 1, α = 2` equals `9 / 64`. -/
theorem normpsd_counterexample_lhs :
    ‖(∑ n ∈ Finset.Ico 2 4, P_err5 ^ n * phi2_err5) ^ 2‖ = 9 / 64 := by
  have h23 : Finset.Ico 2 4 = {2, 3} := by decide
  have hsum : ∑ n ∈ Finset.Ico 2 4, P_err5 ^ n * phi2_err5 =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [h23, Finset.sum_pair (by decide), P_err5_eq, phi2_err5_def]
    simp only [smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← add_smul]; congr 1; norm_num
  have hsq : ((3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 =
      diagonal (fun _ : Fin 2 ↦ (9 / 64 : ℝ)) := by
    rw [smul_pow, one_pow]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hsum, hsq, l2_opNorm_diagonal, pi_norm_const]; norm_num

/-- Right-hand side of `eq:normpsd` at `i = 2, L = 1, α = 2` equals `45 / 64`. -/
theorem normpsd_counterexample_rhs :
    ‖∑ n ∈ Finset.Ico 2 4, P_err5 ^ (2 * n) * phi2_err5 ^ 2‖ = 45 / 64 := by
  have h23 : Finset.Ico 2 4 = {2, 3} := by decide
  have hsum : ∑ n ∈ Finset.Ico 2 4, P_err5 ^ (2 * n) * phi2_err5 ^ 2 =
      diagonal (fun _ : Fin 2 ↦ (45 / 64 : ℝ)) := by
    rw [h23, Finset.sum_pair (by decide), P_err5_eq, phi2_err5_def]
    simp only [smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← add_smul]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hsum, l2_opNorm_diagonal, pi_norm_const]; norm_num

/-- Strict counterexample to `eq:normpsd`: `9 / 64 < 45 / 64`. -/
theorem normpsd_counterexample :
    ‖(∑ n ∈ Finset.Ico 2 4, P_err5 ^ n * phi2_err5) ^ 2‖ <
      ‖∑ n ∈ Finset.Ico 2 4, P_err5 ^ (2 * n) * phi2_err5 ^ 2‖ := by
  rw [normpsd_counterexample_lhs, normpsd_counterexample_rhs]; norm_num

private lemma Wtilde_err5_inv :
    Wtilde_err5⁻¹ = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Wtilde_err5_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num

/-- Error `nestedNeumann Wtilde_err5 1 1 i - Wtilde_err5⁻¹` has norm `(2 / 3) * (1 / 2) ^ (2 ^ i)`.
-/
theorem nestedNeumann_Wtilde_err5_sub_inv_norm (i : ℕ) :
    ‖nestedNeumann Wtilde_err5 1 1 i - Wtilde_err5⁻¹‖ = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ i) := by
  have hres : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ) * Wtilde_err5 =
      (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.one_mul, Wtilde_err5_def]; ext a b; fin_cases a <;> fin_cases b <;> norm_num
  have hmul : nestedNeumann Wtilde_err5 1 1 i * Wtilde_err5 =
      1 - (-1 / 2 : ℝ) ^ (2 ^ i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := one_sub_nestedNeumann_mul Wtilde_err5 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 i
    rw [show (1 + 1 : ℕ) = 2 by rfl, hres, smul_pow, one_pow] at h
    calc
      nestedNeumann Wtilde_err5 1 1 i * Wtilde_err5
        = 1 - (1 - nestedNeumann Wtilde_err5 1 1 i * Wtilde_err5) := by abel
      _ = 1 - (-1 / 2 : ℝ) ^ (2 ^ i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [h]
  have hW_mul_inv : Wtilde_err5 * Wtilde_err5⁻¹ = 1 := by
    rw [Wtilde_err5_inv, Wtilde_err5_def]; ext a b; fin_cases a <;> fin_cases b <;> norm_num
  have hdiff : nestedNeumann Wtilde_err5 1 1 i - Wtilde_err5⁻¹ =
      ((-2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (2 ^ i)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hcancel : (nestedNeumann Wtilde_err5 1 1 i * Wtilde_err5 - 1) * Wtilde_err5⁻¹ =
        nestedNeumann Wtilde_err5 1 1 i - Wtilde_err5⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hW_mul_inv, Matrix.mul_one, Matrix.one_mul]
    rw [← hcancel, hmul, Wtilde_err5_inv, sub_sub_cancel_left, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← neg_smul]
    congr 1; ring
  have hdiag : ((-2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (2 ^ i)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      diagonal (fun _ : Fin 2 ↦ (-2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (2 ^ i)) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hdiff, hdiag, l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs, abs_mul, abs_pow]
  norm_num

/-- Exact quadratic error quotient equals `3 / 2` for every `i : ℕ`, showing `μ = 3 / 2`. -/
theorem nestedNeumann_Wtilde_err5_rate_ratio (i : ℕ) :
    ‖nestedNeumann Wtilde_err5 1 1 (i + 1) - Wtilde_err5⁻¹‖ /
        ‖nestedNeumann Wtilde_err5 1 1 i - Wtilde_err5⁻¹‖ ^ 2 = 3 / 2 := by
  rw [nestedNeumann_Wtilde_err5_sub_inv_norm (i + 1), nestedNeumann_Wtilde_err5_sub_inv_norm i,
    pow_succ, mul_pow, ← pow_mul, mul_comm (2 ^ i) 2]
  have hpow : (1 / 2 : ℝ) ^ (2 * 2 ^ i) ≠ 0 := by positivity
  field_simp [hpow]

/-- The true asymptotic rate `μ = 3 / 2` strictly exceeds `1 / ‖φ₀‖ ^ L = 1 / ‖1‖ ^ 1 = 1`. -/
theorem nestedNeumann_Wtilde_err5_rate_exceeds :
    (1 : ℝ) / ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 1 < (3 / 2 : ℝ) := by
  have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  rw [hone, pow_one, div_one]; norm_num

/-- Even with the default initialization `φ₀ = 1` on `Wtilde_err5`
(`P = 1 - 1 * Wtilde_err5 = (-1 / 2) • 1`), `eq:normpsd` at `i = 2, L = 1, α = 2` fails strictly:
`LHS = 1 / 64 < 5 / 64 = RHS`. -/
theorem normpsd_default_init_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1 - 1 * Wtilde_err5
    ‖(∑ n ∈ Finset.Ico 2 4, P ^ n * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2‖ = 1 / 64 ∧
      ‖∑ n ∈ Finset.Ico 2 4, P ^ (2 * n) * (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2‖ = 5 / 64 ∧
      ‖(∑ n ∈ Finset.Ico 2 4, P ^ n * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2‖ <
        ‖∑ n ∈ Finset.Ico 2 4, P ^ (2 * n) * (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2‖ := by
  dsimp only
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5 =
      (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.one_mul, Wtilde_err5_def]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have h23 : Finset.Ico 2 4 = {2, 3} := by decide
  have hlhs_sum : ∑ n ∈ Finset.Ico 2 4,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5) ^ n * (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [h23, Finset.sum_pair (by decide), hP]
    simp only [smul_pow, one_pow, Matrix.mul_one]
    rw [← add_smul]
    congr 1
    norm_num
  have hlhs_sq : ((1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 =
      diagonal (fun _ : Fin 2 ↦ (1 / 64 : ℝ)) := by
    rw [smul_pow, one_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hlhs : ‖(∑ n ∈ Finset.Ico 2 4,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5) ^ n *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2‖ = 1 / 64 := by
    rw [hlhs_sum, hlhs_sq, l2_opNorm_diagonal, pi_norm_const]
    norm_num
  have hrhs_sum : ∑ n ∈ Finset.Ico 2 4,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5) ^ (2 * n) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      diagonal (fun _ : Fin 2 ↦ (5 / 64 : ℝ)) := by
    rw [h23, Finset.sum_pair (by decide), hP]
    simp only [smul_pow, one_pow, Matrix.mul_one]
    rw [← add_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hrhs : ‖∑ n ∈ Finset.Ico 2 4,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * Wtilde_err5) ^ (2 * n) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2‖ = 5 / 64 := by
    rw [hrhs_sum, l2_opNorm_diagonal, pi_norm_const]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Erratum5

/-! ### Erratum 6: Proof 6 logarithm base (`1 - log₂(L + 1)` vs `1 - ln(L + 1)`) and `+ 1` -/

section Erratum6

/-- The natural-logarithm derivative factor `1 - Real.log ((Real.exp 1 - 1) + 1)` vanishes at
`L = Real.exp 1 - 1`. -/
theorem one_sub_log_exp_sub_one : 1 - Real.log ((Real.exp 1 - 1) + 1) = 0 := by
  ring_nf; rw [Real.log_exp, sub_self]

/-- The paper's base-2 logarithm factor `1 - Real.logb 2 ((Real.exp 1 - 1) + 1)` is strictly
negative at `L = Real.exp 1 - 1`. -/
theorem one_sub_logb_two_exp_sub_one_lt_zero :
    1 - Real.logb 2 ((Real.exp 1 - 1) + 1) < 0 := by
  have harg : (Real.exp 1 - 1) + 1 = Real.exp 1 := by ring
  rw [harg, Real.logb, sub_neg]
  rw [one_lt_div (Real.log_pos one_lt_two)]
  exact Real.log_lt_log zero_lt_two (lt_trans (by norm_num) Real.exp_one_gt_d9)

/-- In particular, `1 - Real.logb 2 ((Real.exp 1 - 1) + 1) ≠ 0`. -/
theorem one_sub_logb_two_exp_sub_one_ne_zero :
    1 - Real.logb 2 ((Real.exp 1 - 1) + 1) ≠ 0 :=
  ne_of_lt one_sub_logb_two_exp_sub_one_lt_zero

/-- Including the spurious `+ 1` exponent in `(L + 1) ^ (K / (L + 1) + 1) - 1` yields a
nonvanishing derivative `(Real.exp 1) ^ (K / Real.exp 1) ≠ 0` at `L = Real.exp 1 - 1` for every
`K : ℝ`. -/
theorem nnOrderBudgetPlusOne_hasDerivAt_exp_sub_one_ne_zero (K : ℝ) :
    HasDerivAt (fun L : ℝ ↦ (L + 1) ^ (K / (L + 1) + 1) - 1)
        ((Real.exp 1) ^ (K / Real.exp 1)) (Real.exp 1 - 1) ∧
      (Real.exp 1) ^ (K / Real.exp 1) ≠ 0 := by
  have he : -1 < Real.exp 1 - 1 := by linarith [Real.exp_pos 1]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : HasDerivAt (nnOrderBudget K) 0 (Real.exp 1 - 1) := by
    have hd := hasDerivAt_nnOrderBudget (K := K) he
    have hzero : K * (Real.exp 1 - 1 + 1) ^ (K / (Real.exp 1 - 1 + 1) - 2) *
        (1 - Real.log (Real.exp 1 - 1 + 1)) = 0 := by
      rw [show Real.exp 1 - 1 + 1 = Real.exp 1 by ring, Real.log_exp, sub_self, mul_zero]
    rwa [hzero] at hd
  have h1' : HasDerivAt (fun L : ℝ ↦ nnOrderBudget K L + 1) 0 (Real.exp 1 - 1) :=
    h1.add_const 1
  have h2 : HasDerivAt (fun L : ℝ ↦ L + 1) 1 (Real.exp 1 - 1) :=
    (hasDerivAt_id (Real.exp 1 - 1)).add_const 1
  have hmul : HasDerivAt (fun L : ℝ ↦ (nnOrderBudget K L + 1) * (L + 1) - 1)
      (0 * (Real.exp 1 - 1 + 1) + (nnOrderBudget K (Real.exp 1 - 1) + 1) * 1)
      (Real.exp 1 - 1) :=
    (h1'.mul h2).sub_const 1
  have hval : 0 * (Real.exp 1 - 1 + 1) + (nnOrderBudget K (Real.exp 1 - 1) + 1) * 1 =
      (Real.exp 1) ^ (K / Real.exp 1) := by
    rw [zero_mul, zero_add, mul_one, nnOrderBudget_def, sub_add_cancel]
    ring_nf
  rw [hval] at hmul
  have hev : (fun L : ℝ ↦ (L + 1) ^ (K / (L + 1) + 1) - 1) =ᶠ[nhds (Real.exp 1 - 1)]
      fun L : ℝ ↦ (nnOrderBudget K L + 1) * (L + 1) - 1 := by
    filter_upwards [Ioi_mem_nhds he] with L (hL : -1 < L)
    have hL1 : 0 < L + 1 := by linarith
    rw [nnOrderBudget_def, sub_add_cancel, Real.rpow_add hL1, Real.rpow_one]
  refine ⟨hmul.congr_of_eventuallyEq hev, (Real.rpow_pos_of_pos he_pos _).ne'⟩

end Erratum6

/-! ### Erratum 7: Corollary 6 combined CNS order and `eq:factorizationcomplexity` -/

section Erratum7

/-- For all `1 ≤ i` and `1 ≤ s`, the claimed combined Chebyshev–Neumann order `3 ^ i * (2 ^ s - 1)`
is strictly smaller than the true truncation order `2 ^ s * 3 ^ i - 1`. -/
theorem cor6_cns_order_off_by_one {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s) :
    3 ^ i * (2 ^ s - 1) < 2 ^ s * 3 ^ i - 1 := by
  have h3 : 3 ≤ 3 ^ i := by
    calc
      3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : 2 ≤ 2 ^ s := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hmul : 3 ^ i * (2 ^ s - 1) = 2 ^ s * 3 ^ i - 3 ^ i := by
    rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (3 ^ i) (2 ^ s)]
  have hle : 3 ^ i ≤ 2 ^ s * 3 ^ i := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Concrete check at `i = 1, s = 1`: `3 ^ 1 * (2 ^ 1 - 1) = 3 < 5 = 2 ^ 1 * 3 ^ 1 - 1`, and the
corresponding truncated Neumann series on `Wcns` differ. -/
theorem cor6_cns_order_off_by_one_witness :
    3 ^ 1 * (2 ^ 1 - 1) = 3 ∧ 2 ^ 1 * 3 ^ 1 - 1 = 5 ∧
      neumannSeries Wcns (chebyshevIter Wcns 1 1) (2 ^ 1 - 1) ≠
        neumannSeries Wcns 1 (3 ^ 1 * (2 ^ 1 - 1)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [neumannSeries_chebyshevIter_two_pow_sub_one, show 2 ^ 1 * 3 ^ 1 - 1 = 5 by norm_num,
    show 3 ^ 1 * (2 ^ 1 - 1) = 3 by norm_num,
    neumannSeries_Wcns_one_apply 5, neumannSeries_Wcns_one_apply 3]
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Finset.sum_range_succ, Finset.sum_range_zero] at h00
  norm_num at h00

/-- For every integer `s ≥ 1`, the numerator `s ^ 2 + s - 1` appearing in the claimed sparse
factorized NS coefficient of `N^3` (`eq:factorizationcomplexity`) is odd. -/
theorem factorizationComplexity_coeff_odd {s : ℕ} (hs : 1 ≤ s) :
    (s ^ 2 + s - 1) % 2 = 1 := by
  have hge : 1 ≤ s ^ 2 + s := hs.trans (Nat.le_add_left s (s ^ 2))
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' s
  · have hsum : s ^ 2 + s = 2 * (2 * q ^ 2 + q) := by rw [hq]; ring
    omega
  · have hsum : s ^ 2 + s = 2 * (2 * q ^ 2 + 3 * q + 1) := by rw [hq]; ring
    omega

/-- Consequently, for every `s ≥ 1`, `((s : ℝ) ^ 2 + s - 1) / 2` cannot equal any integer `(m : ℝ)`.
-/
theorem factorizationComplexity_coeff_not_int {s : ℕ} (hs : 1 ≤ s) (m : ℤ) :
    ((s : ℝ) ^ 2 + (s : ℝ) - 1) / 2 ≠ (m : ℝ) := by
  intro hm
  have hmul : (s : ℝ) ^ 2 + (s : ℝ) - 1 = 2 * (m : ℝ) := by linarith
  have hge : 1 ≤ s ^ 2 + s := hs.trans (Nat.le_add_left s (s ^ 2))
  have hcast : ((s ^ 2 + s - 1 : ℕ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
    rw [Nat.cast_sub hge]
    push_cast
    exact hmul
  have hint : ((s ^ 2 + s - 1 : ℕ) : ℤ) = 2 * m := by exact_mod_cast hcast
  have hodd := factorizationComplexity_coeff_odd hs
  omega

/-- For every `i : ℕ`, the numerator `i * (i + 1) * (i + 2) + 1` in `eq:compcostfactorizedsparse`
at `L = 1` is odd. -/
theorem cor1_sparseCost_coeff_odd (i : ℕ) :
    (i * (i + 1) * (i + 2) + 1) % 2 = 1 := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' i
  · have hprod : i * (i + 1) * (i + 2) = 2 * (q * (2 * q + 1) * (2 * q + 2)) := by
      rw [hq]; ring
    omega
  · have hprod : i * (i + 1) * (i + 2) = 2 * ((2 * q + 1) * (q + 1) * (2 * q + 3)) := by
      rw [hq]; ring
    omega

/-- Consequently, at `L = 1`, the operation-count coefficient in `eq:compcostfactorizedsparse` is
never an integer for any `i : ℕ`. -/
theorem cor1_sparseCost_not_int (i : ℕ) (m : ℤ) :
    ((i : ℝ) * (i + 1) * (i + 2) + 1) / 2 + (2 * (i : ℝ) * (i + 1) + 1) ≠ (m : ℝ) := by
  intro hm
  have hmul : (i : ℝ) * (i + 1) * (i + 2) + 1 + 2 * (2 * (i : ℝ) * (i + 1) + 1) =
      2 * (m : ℝ) := by linarith
  have hcast : ((i * (i + 1) * (i + 2) + 1 + 2 * (2 * i * (i + 1) + 1) : ℕ) : ℝ) =
      ((2 * m : ℤ) : ℝ) := by
    push_cast
    exact hmul
  have hint : ((i * (i + 1) * (i + 2) + 1 + 2 * (2 * i * (i + 1) + 1) : ℕ) : ℤ) = 2 * m := by
    exact_mod_cast hcast
  have hodd := cor1_sparseCost_coeff_odd i
  omega

/-- At `L = 1` and `s = i + 1`, the coefficient in `eq:compcostfactorizedsparse` never equals
the true multiplication count `sparseFactorizedNSMatMuls (i + 1)`. -/
theorem cor1_sparseCost_ne_sparseFactorized (i : ℕ) :
    ((i : ℝ) * (i + 1) * (i + 2) + 1) / 2 + (2 * (i : ℝ) * (i + 1) + 1) ≠
      (sparseFactorizedNSMatMuls (i + 1) : ℝ) := by
  simpa using cor1_sparseCost_not_int i (sparseFactorizedNSMatMuls (i + 1) : ℤ)

/-- The true `N^2` matrix-addition count `s + 1` in sparse factorized Neumann series never
equals the `s ^ 2` coefficient written in `eq:factorizationcomplexity`. -/
theorem sparseFactorized_add_coeff_ne_sq (s : ℕ) : s + 1 ≠ s ^ 2 := by
  rcases le_or_gt s 1 with hs | hs
  · interval_cases s <;> decide
  · have hmul : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs
    have hsq : s ^ 2 = s * s := sq s
    omega

/-- Proof 8's arithmetic progression `∑ k ∈ Finset.Icc 1 s, k` plus two extra multiplications
equals `sparseFactorizedNSMatMuls s + 1`, so it always differs by `1` for `1 ≤ s`. -/
theorem proof8_arithmetic_sum_plus_two_ne_sparse {s : ℕ} (hs : 1 ≤ s) :
    (∑ k ∈ Finset.Icc 1 s, k) + 2 ≠ sparseFactorizedNSMatMuls s := by
  have hset : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum : ∑ k ∈ Finset.Icc 1 s, k = (∑ k ∈ Finset.range s, k) + s := by
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 s := by simp
    have hrange : ∑ k ∈ Finset.range (s + 1), k = ∑ k ∈ Finset.Icc 1 s, k := by
      rw [hset, Finset.sum_insert h0, zero_add]
    rw [← hrange, Finset.sum_range_succ]
  rw [hsum, sparseFactorizedNSMatMuls_eq_sum s hs]
  omega

/-- Rather than matching stored dense factorized cost (`eq:compcostfinal`, printed at the end of
Proof 8), memory-free sparse factorized Neumann series (`sparseFactorizedNSOps`) is strictly
more expensive than `denseFactorizedNSOps` whenever `1 ≤ N` and `4 ≤ s`. -/
theorem proof8_dense_lt_sparse {N s : ℕ} (hN : 1 ≤ N) (hs : 4 ≤ s) :
    denseFactorizedNSOps N s < sparseFactorizedNSOps N s := by
  rw [denseFactorizedNSOps_def, sparseFactorizedNSOps_def, sparseFactorizedNSMatMuls_def,
    ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hmul : 2 * s ≤ s * (s - 1) := by
    rw [mul_comm s (s - 1)]
    exact Nat.mul_le_mul_right s (by omega : 2 ≤ s - 1)
  have hmats : 2 * s < 1 + s + s * (s - 1) / 2 := by omega
  have hN3 : 0 < N ^ 3 := Nat.pow_pos hN
  have hlt : 2 * s * N ^ 3 < (1 + s + s * (s - 1) / 2) * N ^ 3 :=
    Nat.mul_lt_mul_of_pos_right hmats hN3
  omega

/-- Concrete check at `N = 1, s = 4`:
`denseFactorizedNSOps 1 4 = 13 < 16 = sparseFactorizedNSOps 1 4`. -/
theorem proof8_dense_lt_sparse_witness :
    denseFactorizedNSOps 1 4 = 13 ∧ sparseFactorizedNSOps 1 4 = 16 ∧
      denseFactorizedNSOps 1 4 < sparseFactorizedNSOps 1 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [denseFactorizedNSOps_def, sparseFactorizedNSOps_def,
    sparseFactorizedNSMatMuls_def]

end Erratum7

/-! ### Erratum 8: Corollary 5 condition-number iteration threshold (`eq:iasfunctionofL`) -/

section Erratum8

/-- Diagonal `2 × 2` test matrix `diag(20, 1)` with `l2CondNumber = 20` refuting Corollary 5's
iteration threshold `eq:iasfunctionofL`. -/
def A_cor5 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(20 : ℝ), 1]

/-- Definitional expansion of `A_cor5`. -/
theorem A_cor5_def : A_cor5 = Matrix.diagonal ![(20 : ℝ), 1] := by rfl

/-- `A_cor5` is nonsingular (`IsUnit A_cor5`). -/
theorem A_cor5_isUnit : IsUnit A_cor5 := by
  rw [Matrix.isUnit_iff_isUnit_det, A_cor5_def, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

private lemma A_cor5_inv : A_cor5⁻¹ = Matrix.diagonal ![(1 / 20 : ℝ), 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [A_cor5_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `A_cor5` has Euclidean condition number `l2CondNumber = 20`. -/
theorem A_cor5_l2CondNumber : A_cor5.l2CondNumber = 20 := by
  rw [Matrix.l2CondNumber_def, A_cor5_inv, A_cor5_def, l2_opNorm_diagonal, l2_opNorm_diagonal]
  have h1 : ‖![(20 : ℝ), 1]‖ = 20 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![(20 : ℝ), 1]) 0
  have h2 : ‖![(1 / 20 : ℝ), 1]‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![(1 / 20 : ℝ), 1]) 1
  rw [h1, h2, mul_one]

/-- The condition-number exponent in `eq:iasfunctionofL` is `2 * log 2 < 2`. -/
theorem nnRequiredNests_exponent_lt_two : 2 / Real.logb 2 (Real.exp 1) < 2 := by
  have hexp : 2 / Real.logb 2 (Real.exp 1) = 2 * Real.log 2 := by
    rw [Real.logb, Real.log_exp, one_div, div_inv_eq_mul]
  have hlog2 : Real.log 2 < 1 := by
    calc
      Real.log 2 < Real.log (Real.exp 1) :=
        Real.log_lt_log zero_lt_two (lt_trans (by norm_num) Real.exp_one_gt_d9)
      _ = 1 := Real.log_exp 1
  rw [hexp]
  linarith

/-- Corollary 5's `nnRequiredNests 1 A_cor5.l2CondNumber` is strictly less than `6`. -/
theorem cor5_nnRequiredNests_lt_six : nnRequiredNests 1 A_cor5.l2CondNumber < 6 := by
  rw [A_cor5_l2CondNumber, nnRequiredNests_one (by norm_num : (0 : ℝ) < 20)]
  have hexp3 : (20 : ℝ) < Real.exp 3 := by
    have hpow : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
    have hlt : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    have he3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    exact hpow.trans (hlt.trans_eq he3)
  have hlog20 : Real.log 20 < 3 := by
    calc
      Real.log 20 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) hexp3
      _ = 3 := Real.log_exp 3
  linarith

/-- At `L = 1, i = 6 > nnRequiredNests 1 A_cor5.l2CondNumber`, the residual error
`‖nnLinearSystemApprox A_cor5 1 1 6 - A_cor5⁻¹ * 1‖` is still at least `273 / 401 > 1 / 2`. -/
theorem cor5_nnRequiredNests_insufficient :
    nnRequiredNests 1 A_cor5.l2CondNumber < 6 ∧
      (273 / 401 : ℝ) ≤ ‖nnLinearSystemApprox A_cor5 1 1 6 - A_cor5⁻¹ * 1‖ ∧
      (1 / 2 : ℝ) < ‖nnLinearSystemApprox A_cor5 1 1 6 - A_cor5⁻¹ * 1‖ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := A_cor5ᴴ * A_cor5
  let θ : ℝ := W.trace⁻¹
  have hnorm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * (θ • W)‖ < 1 := by
    rw [Matrix.one_mul]
    exact l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one A_cor5_isUnit
  have hθW : IsUnit (θ • W) := (isUnit_of_l2_opNorm_one_sub_mul_lt_one hnorm).2.2
  have hinv : (θ • W)⁻¹ * (θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = W⁻¹ := by
    have h1 : (θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * W = θ • W := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [← h1]
    exact mul_inv_of_isUnit_mul (h1 ▸ hθW)
  have hsol : (θ • W)⁻¹ * (θ • (A_cor5ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      A_cor5⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    calc
      (θ • W)⁻¹ * (θ • (A_cor5ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        = (θ • W)⁻¹ * ((θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (A_cor5ᴴ * 1)) := by
            rw [Matrix.smul_mul, Matrix.one_mul]
      _ = ((θ • W)⁻¹ * (θ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) * (A_cor5ᴴ * 1) := by
            rw [Matrix.mul_assoc]
      _ = (W⁻¹ * A_cor5ᴴ) * 1 := by rw [hinv, Matrix.mul_assoc]
      _ = A_cor5⁻¹ * 1 := by rw [inv_conjTranspose_mul_self_mul_conjTranspose A_cor5_isUnit]
  have hdiff : A_cor5⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) - nnLinearSystemApprox A_cor5 1 1 6 =
      (1 - θ • W) ^ 128 * (A_cor5⁻¹ * 1) := by
    rw [nnLinearSystemApprox_def]
    dsimp only [W, θ]
    rw [← hsol, ← Matrix.sub_mul, inv_sub_nestedNeumann hθW, Matrix.one_mul, Matrix.mul_assoc,
      hsol, show (1 + 1 : ℕ) ^ (6 + 1) = 128 by norm_num]
  have hθW_diag : 1 - θ • W = Matrix.diagonal ![(1 / 401 : ℝ), 400 / 401] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, θ, A_cor5_def] <;> norm_num
  have hpow_diag : (1 - θ • W) ^ 128 * (A_cor5⁻¹ * 1) =
      Matrix.diagonal ![(1 / 401 : ℝ) ^ 128 * (1 / 20), (400 / 401 : ℝ) ^ 128] := by
    rw [hθW_diag, Matrix.diagonal_pow, Matrix.mul_one, A_cor5_inv, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  have hnorm_ge : (400 / 401 : ℝ) ^ 128 ≤ ‖nnLinearSystemApprox A_cor5 1 1 6 - A_cor5⁻¹ * 1‖ := by
    rw [← norm_neg, neg_sub, hdiff, hpow_diag, l2_opNorm_diagonal]
    have hle := norm_le_pi_norm ![(1 / 401 : ℝ) ^ 128 * (1 / 20), (400 / 401 : ℝ) ^ 128] 1
    simpa [Real.norm_eq_abs] using hle
  have hbern : (273 / 401 : ℝ) ≤ (400 / 401 : ℝ) ^ 128 := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -1 / 401) 128
    have hlhs : 1 + (128 : ℝ) * (-1 / 401) = 273 / 401 := by norm_num
    have hrhs : (1 + (-1 / 401 : ℝ)) ^ 128 = (400 / 401 : ℝ) ^ 128 := by norm_num
    simpa [hlhs, hrhs] using h1
  have hlow : (273 / 401 : ℝ) ≤ ‖nnLinearSystemApprox A_cor5 1 1 6 - A_cor5⁻¹ * 1‖ :=
    hbern.trans hnorm_ge
  exact ⟨cor5_nnRequiredNests_lt_six, hlow, by linarith⟩

end Erratum8

end Papers.arxiv_2212_02406
