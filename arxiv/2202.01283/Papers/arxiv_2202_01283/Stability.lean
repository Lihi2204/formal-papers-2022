module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Papers.arxiv_2202_01283.Defs

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Arcsine.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Conditioning and High-Probability Stability of the Random Jacobi Gram Matrix

Formalizes Section 3 (Theorem 1, Remark 2, and statement discrepancy witnesses) of BenSaber,
Dabo-Niang, and Karoui (`arXiv:2202.01283v1`) under standard Lean axioms:
1. **Rank-one Gram summands (`rankOneGram`)**: PSD decomposition of `gramMatrix (designMatrix ...)`,
   Christoffel Euclidean norm bound on `unitCube d`, and isotropic Beta expectation.
2. **Loewner conditioning & Chernoff rate**: `(1 - δ) • 1 ≤ G ≤ (1 + δ) • 1` implies `G.PosDef`
   and `G.l2CondNumber ≤ (1 + δ) / (1 - δ)`, plus `δ ^ 2 / 3 ≤ Matrix.chernoffUpperRate δ`.
3. **Repaired Gram stability & sample-size threshold**: high-probability positive-definiteness and
   condition-number bound under i.i.d. `betaProdMeasure d α` sampling (`α ≥ -1 / 2`).
4. **Discrepancy witnesses**: counterexamples to `\eqref{Ineq2.1}` (`α = 1, k = 2, x = 1`) and to
   `0 < B_α ≤ 1` in  (`α = -1 / 2, N = 1, δ = 1 / 2, d = 40`).

## Main declarations
* `rankOneGram`, `gramMatrix_designMatrix_eq_sum`, `rankOneGram_posSemidef`,
  `rankOneGram_opNorm_le`, `posDef_and_l2CondNumber_le_of_loewner`,
  `sq_div_three_le_chernoffUpperRate`.
* `gramMatrix_posDef_and_l2CondNumber_le_prob`, `sample_size_stability_threshold`,
  `gramMatrix_posDef_and_l2CondNumber_le_prob_of_sample_size`.
* `not_ineq2_1_at_alpha_one_deg_two`, `not_theorem1_with_B_le_one`.

## Source correspondence (`Multivariate_Regression_Final_02-02-2022.tex`, `arXiv:2202.01283v1`)
* `\eqref{matrixG2}`, `\eqref{Eq3.2}`, `\eqref{Eqq3.7}`: `rankOneGram`,
  `gramMatrix_designMatrix_eq_sum`, `rankOneGram_posSemidef`, `rankOneGram_opNorm_le`,
  `sq_div_three_le_chernoffUpperRate`.
* Theorem 1 (, `\eqref{kkappa2G}`, `\eqref{kappa2G}`) and Remark 2
  (`\eqref{Eqq1.5}`, `\eqref{Eq1.5}`): `posDef_and_l2CondNumber_le_of_loewner`,
  `gramMatrix_posDef_and_l2CondNumber_le_prob`, `sample_size_stability_threshold`,
  `gramMatrix_posDef_and_l2CondNumber_le_prob_of_sample_size`.
* Discrepancy witnesses (`\eqref{Ineq2.1}`, , see
  `Papers/arxiv_2202_01283/README.md` `## Formalization Notes`):
  `not_ineq2_1_at_alpha_one_deg_two`, `not_theorem1_with_B_le_one`.
-/

public section
noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2202_01283

/-! ### 1. Rank-One Gram Summands, Christoffel Norm Bound, and Loewner Conditioning -/

/-- Rank-one symmetric Gram summand `(γ_{α, d} / n) Φ_{m₁}^α(x) Φ_{m₂}^α(x)` at `x ∈ ℝ^d`. -/
def rankOneGram {d : ℕ} (α : ℝ) (N n : ℕ) (x : Fin d → ℝ) :
    Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
  Matrix.of fun m₁ m₂ ↦ (gammaConst d α / (n : ℝ)) *
    tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x

theorem rankOneGram_def {d : ℕ} (α : ℝ) (N n : ℕ) (x : Fin d → ℝ) :
    rankOneGram α N n x = Matrix.of fun m₁ m₂ ↦ (gammaConst d α / (n : ℝ)) *
      tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
        tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x := by rfl

/-- Entrywise formula for `rankOneGram α N n x`. -/
@[simp] theorem rankOneGram_apply {d : ℕ} (α : ℝ) (N n : ℕ) (x : Fin d → ℝ)
    (m₁ m₂ : Fin d → Fin (N + 1)) :
    rankOneGram α N n x m₁ m₂ = (gammaConst d α / (n : ℝ)) *
      tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
        tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x := by rfl

/-- For `α > -1`, `gramMatrix (designMatrix α N X)` is the sum of `rankOneGram α N n (X i)`. -/
theorem gramMatrix_designMatrix_eq_sum {d n : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    (X : Fin n → Fin d → ℝ) :
    ProbabilityTheory.gramMatrix (designMatrix α N X) =
      ∑ i : Fin n, rankOneGram α N n (X i) := by
  have hsq := Real.mul_self_sqrt (div_nonneg (gammaConst_pos d hα).le (Nat.cast_nonneg n))
  ext m₁ m₂; rw [ProbabilityTheory.gramMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [designMatrix_apply, rankOneGram_apply]
  linear_combination tensorJacobiBasis d α (fun j ↦ (m₁ j).val) (X i) *
    tensorJacobiBasis d α (fun j ↦ (m₂ j).val) (X i) * hsq

/-- Symmetry of the rank-one Gram summand `rankOneGram α N n x`. -/
lemma rankOneGram_isSymm {d : ℕ} (α : ℝ) (N n : ℕ) (x : Fin d → ℝ) :
    (rankOneGram α N n x).IsSymm := by
  ext m₁ m₂; simp only [Matrix.transpose_apply, rankOneGram_apply]; ring

/-- Quadratic form of the rank-one Gram summand `rankOneGram α N n x`. -/
lemma dotProduct_rankOneGram_mulVec {d : ℕ} (α : ℝ) (N n : ℕ) (x : Fin d → ℝ)
    (v : (Fin d → Fin (N + 1)) → ℝ) :
    v ⬝ᵥ (rankOneGram α N n x *ᵥ v) = (gammaConst d α / (n : ℝ)) *
      (∑ m : Fin d → Fin (N + 1), tensorJacobiBasis d α (fun j ↦ (m j).val) x * v m) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rankOneGram_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring

/-- Every rank-one Gram summand `rankOneGram α N n x` is positive semidefinite for `α > -1`. -/
theorem rankOneGram_posSemidef {d : ℕ} {α : ℝ} (hα : -1 < α) (N n : ℕ) (x : Fin d → ℝ) :
    (rankOneGram α N n x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (rankOneGram_isSymm α N n x)) fun v ↦ ?_
  rw [star_trivial, dotProduct_rankOneGram_mulVec]
  exact mul_nonneg (div_nonneg (gammaConst_pos d hα).le (Nat.cast_nonneg n)) (sq_nonneg _)

private lemma posSemidef_l2_opNorm_le_of_dotProduct_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {M : Matrix κ κ ℝ} (hM : M.PosSemidef) {C : ℝ}
    (hC : ∀ v : κ → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ C * (v ⬝ᵥ v)) : ‖M‖ ≤ C := by
  have hH := hM.isHermitian
  rw [hM.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : κ → ℝ := WithLp.ofLp (hH.eigenvectorBasis i)
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hinner := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hH.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, hH.eigenvectorBasis.norm_eq_one i] at hinner
    simpa only [u, one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial,
      dotProduct_comm] using hinner
  have heig : M *ᵥ u = hH.eigenvalues i • u := by
    simpa only [u, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  have hquad : u ⬝ᵥ (M *ᵥ u) = hH.maxEigenvalue := by
    rw [heig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, hi]
  linarith [hC u, hu_norm ▸ hC u]

private lemma fin_prod_le {d : ℕ} {f g : Fin d → ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) : (∏ j : Fin d, f j) ≤ ∏ j : Fin d, g j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact mul_le_mul (ih (fun j ↦ hf0 _) (fun j ↦ hfg _)) (hfg _) (hf0 _)
      (Finset.prod_nonneg fun j _ ↦ (hf0 _).trans (hfg _))

private lemma gammaConst_mul_sum_tensorJacobiBasis_sq_eq {d : ℕ} (α : ℝ) (N : ℕ) (x : Fin d → ℝ) :
    gammaConst d α *
        ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 =
      ∏ j : Fin d, (ProbabilityTheory.beta (α + 1) (α + 1) *
        ∑ k ∈ Finset.range (N + 1), (normShiftedJacobi α k (x j)) ^ 2) := by
  have hsum : (∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2) =
      ∏ j : Fin d, ∑ k : Fin (N + 1), (normShiftedJacobi α k.val (x j)) ^ 2 := by
    simp_rw [tensorJacobiBasis_def, ← Finset.prod_pow]
    exact (Fintype.prod_sum fun j (k : Fin (N + 1)) ↦ (normShiftedJacobi α k.val (x j)) ^ 2).symm
  rw [hsum, gammaConst_def, show (ProbabilityTheory.beta (α + 1) (α + 1)) ^ d =
    ∏ _j : Fin d, ProbabilityTheory.beta (α + 1) (α + 1) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (normShiftedJacobi α k (x j)) ^ 2) (N + 1)]

/-- Euclidean operator-norm bound for `rankOneGram α N n x` on `unitCube d` (`α ≥ -1 / 2`). -/
theorem rankOneGram_opNorm_le {d : ℕ} {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ) {n : ℕ} (hn : 0 < n)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ‖rankOneGram α N n x‖ ≤
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d / (n : ℝ) := by
  have hα_gt : -1 < α := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbeta_nn : 0 ≤ ProbabilityTheory.beta (α + 1) (α + 1) :=
    (ProbabilityTheory.beta_pos (by linarith) (by linarith)).le
  have hcoord (j : Fin d) : ProbabilityTheory.beta (α + 1) (α + 1) *
      ∑ k ∈ Finset.range (N + 1), (normShiftedJacobi α k (x j)) ^ 2 ≤
      christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2) := by
    rw [show (∑ k ∈ Finset.range (N + 1), (normShiftedJacobi α k (x j)) ^ 2) =
        ∑ k ∈ Finset.range (N + 1), ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval (x j)) ^ 2 /
          shiftedJacobiNormSq (α + 1) (α + 1) k from Finset.sum_congr rfl fun k _ ↦ by
        rw [normShiftedJacobi_def, div_pow,
          Real.sq_sqrt (shiftedJacobiNormSq_pos (by linarith) (by linarith) k).le],
      christoffelConstant_def]
    exact Polynomial.beta_mul_sum_shiftedJacobi_sq_le hα N (mem_unitCube_iff.mp hx j)
  have hchr : gammaConst d α *
      ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 ≤
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d := by
    rw [gammaConst_mul_sum_tensorJacobiBasis_sq_eq α N x]
    exact (fin_prod_le (fun _ ↦ mul_nonneg hbeta_nn
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hcoord).trans_eq (by simp)
  refine posSemidef_l2_opNorm_le_of_dotProduct_le (rankOneGram_posSemidef hα_gt N n x) fun v ↦ ?_
  rw [dotProduct_rankOneGram_mulVec]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun m : Fin d → Fin (N + 1) ↦ tensorJacobiBasis d α (fun j ↦ (m j).val) x) v
  have hv_sq : (∑ m : Fin d → Fin (N + 1), (v m) ^ 2) = v ⬝ᵥ v := by simp only [dotProduct, sq]
  have h1 := mul_le_mul_of_nonneg_left (hv_sq ▸ hcs)
    (div_nonneg (gammaConst_pos d hα_gt).le hn_pos.le)
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hchr hn_pos.le)
    (hv_sq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [show (gammaConst d α / (n : ℝ)) *
      ((∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2) *
        (v ⬝ᵥ v)) = ((gammaConst d α * ∑ m : Fin d → Fin (N + 1),
      (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2) / (n : ℝ)) * (v ⬝ᵥ v) by ring]

/-- Loewner sandwich `(1 - δ) • 1 ≤ G ≤ (1 + δ) • 1` (`0 < δ < 1`) implies `G.PosDef` and
`G.l2CondNumber ≤ (1 + δ) / (1 - δ)`. -/
theorem posDef_and_l2CondNumber_le_of_loewner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hG : G.IsSymm) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlo : (1 - δ) • (1 : Matrix κ κ ℝ) ≤ G) (hhi : G ≤ (1 + δ) • (1 : Matrix κ κ ℝ)) :
    G.PosDef ∧ G.l2CondNumber ≤ (1 + δ) / (1 - δ) := by
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  by_cases hne : Nonempty κ
  · have : Nonempty κ := hne
    obtain ⟨i_min, hi_min⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨i_max, hi_max⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hmin_ge : 1 - δ ≤ hH.minEigenvalue :=
      ((hG.le_lambdaMin_iff_smul_one_le (1 - δ)).mpr hlo).trans
        (hi_min ▸ hH.lambdaMin_le_eigenvalues i_min)
    have hmax_le : hH.maxEigenvalue ≤ 1 + δ :=
      (hi_max ▸ hH.le_lambdaMax_eigenvalues i_max).trans
        ((hG.lambdaMax_le_iff_le_smul_one (1 + δ)).mpr hhi)
    have hpd : G.PosDef := hH.posDef_iff_minEigenvalue_pos.mpr (h1d_pos.trans_le hmin_ge)
    rw [Matrix.l2CondNumber_def, hpd.l2_opNorm_mul_l2_opNorm_inv]
    exact ⟨hpd, div_le_div₀ (by linarith) hmax_le h1d_pos hmin_ge⟩
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    refine ⟨⟨hH, fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩, ?_⟩
    rw [Subsingleton.elim G 0, Matrix.l2CondNumber_zero]
    exact div_nonneg (by linarith) h1d_pos.le

/-- Quadratic lower bound `δ ^ 2 / 3 ≤ Matrix.chernoffUpperRate δ` for every `δ ∈ [0, 1]`. -/
theorem sq_div_three_le_chernoffUpperRate {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ Matrix.chernoffUpperRate δ := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  exact (div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)).trans
    (ProbabilityTheory.bernstein_rate_le_bennettRate hδ0)

/-! ### 2. High-Probability Stability of the Random Jacobi Gram Matrix -/

private lemma measurable_rankOneGram {d : ℕ} (α : ℝ) (N n : ℕ) :
    Measurable (rankOneGram α N n : (Fin d → ℝ) →
      Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) := by
  rw [show rankOneGram α N n = fun x ↦ Matrix.of fun m₁ m₂ ↦
      (gammaConst d α / (n : ℝ)) * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
        tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x from funext (rankOneGram_def α N n)]
  fun_prop

private lemma integral_rankOneGram_one_eq_one {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Fin d → ℝ}
    (hY_meas : Measurable Y) (hY_law : μ.map Y = betaProdMeasure d α)
    (hZ_int : Integrable (fun ω ↦ rankOneGram α N 1 (Y ω)) μ) :
    ∫ ω, rankOneGram α N 1 (Y ω) ∂μ = 1 := by
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα
  ext m₁ m₂
  let L : Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M m₁ m₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmeas_entry : Measurable (fun x : Fin d → ℝ ↦ rankOneGram α N 1 x m₁ m₂) := by
    simp only [rankOneGram_apply]; fun_prop
  rw [show (∫ ω, rankOneGram α N 1 (Y ω) ∂μ) m₁ m₂ =
      ∫ ω, rankOneGram α N 1 (Y ω) m₁ m₂ ∂μ from (L.integral_comp_comm hZ_int).symm,
    ← integral_map hY_meas.aemeasurable hmeas_entry.aestronglyMeasurable, hY_law,
    show (fun x : Fin d → ℝ ↦ rankOneGram α N 1 x m₁ m₂) = fun x ↦ gammaConst d α *
      (tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
        tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x) by
      ext x; simp only [rankOneGram_apply, Nat.cast_one, div_one, mul_assoc],
    integral_const_mul, integral_betaProdMeasure_tensorJacobiBasis_mul hα]
  by_cases hm : m₁ = m₂
  · subst hm; simp [Matrix.one_apply_eq, mul_inv_cancel₀ (gammaConst_pos d hα).ne']
  · have hval : (fun j : Fin d ↦ (m₁ j).val) ≠ fun j : Fin d ↦ (m₂ j).val :=
      fun h ↦ hm (funext fun j ↦ Fin.ext (congrFun h j))
    simp [hm, hval, Matrix.one_apply_ne]

/-- **Repaired high-probability positive-definiteness and spectral conditioning of the random
Jacobi Gram matrix** (`α ≥ -1 / 2`, `0 < δ < 1`) under i.i.d. `betaProdMeasure d α` sampling. -/
theorem gramMatrix_posDef_and_l2CondNumber_le_prob {d n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : -1 / 2 ≤ α) (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Fin d → ℝ} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = betaProdMeasure d α) :
    1 - 2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ ^ 2 /
        (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
      μ.real {ω | (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).PosDef ∧
        (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).l2CondNumber ≤
          (1 + δ) / (1 - δ)} := by
  have hα_gt : -1 < α := by linarith
  set K : ℝ := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d
  have hK_pos : 0 < K :=
    pow_pos (mul_pos (christoffelConstant_pos α) (Real.rpow_pos_of_pos (by positivity) _)) d
  let Z : Fin n → Ω → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
    fun i ω ↦ rankOneGram α N 1 (X i ω)
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ ↦ rankOneGram α N 1) (fun _ ↦ measurable_rankOneGram α N 1)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ :=
    fun i ↦ ((measurable_rankOneGram α N 1).comp (hX_meas i)).aemeasurable
  have hZ_psd : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).PosSemidef :=
    fun i ↦ Filter.Eventually.of_forall fun ω ↦ rankOneGram_posSemidef hα_gt N 1 (X i ω)
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ K := fun i ↦ by
    filter_upwards [(ae_map_iff (hX_meas i).aemeasurable (measurableSet_unitCube d)).mp
      (hX_law i ▸ ae_mem_unitCube_betaProdMeasure d hα_gt)] with ω hω
    simpa only [Z, Nat.cast_one, div_one] using rankOneGram_opNorm_le hα N Nat.one_pos hω
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 1 := fun i ↦
    integral_rankOneGram_one_eq_one hα_gt N (hX_meas i) (hX_law i)
      (Integrable.of_bound (hZ_meas i).aestronglyMeasurable K (hZ_bdd i))
  have hchern := Matrix.matrix_chernoff_loewner_avg hn hZ_ind hZ_meas hZ_psd hK_pos hZ_bdd
    hZ_mean hδ0 hδ1
  have havg_eq (ω : Ω) : (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω =
      ProbabilityTheory.gramMatrix (designMatrix α N (X · ω)) := by
    rw [gramMatrix_designMatrix_eq_sum hα_gt N (X · ω)]; ext m₁ m₂
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Z,
      rankOneGram_apply, Nat.cast_one, div_one]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : {ω | (1 - δ) • (1 : Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) ≤
          (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω ∧ (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω ≤
          (1 + δ) • (1 : Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ)} ⊆
      {ω | (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).PosDef ∧
        (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).l2CondNumber ≤
          (1 + δ) / (1 - δ)} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, havg_eq ω] at hω
    exact posDef_and_l2CondNumber_le_of_loewner
      (ProbabilityTheory.gramMatrix_isSymm (designMatrix α N (X · ω))) hδ0 hδ1 hω.1 hω.2
  have hexp_le : Real.exp (- (n : ℝ) * Matrix.chernoffUpperRate δ / K) ≤
      Real.exp (- (n : ℝ) * δ ^ 2 / (3 * K)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left (sq_div_three_le_chernoffUpperRate hδ0.le hδ1.le)
      (div_nonneg (Nat.cast_nonneg n) hK_pos.le : 0 ≤ (n : ℝ) / K)
    linarith [show - (n : ℝ) * Matrix.chernoffUpperRate δ / K =
        -((n : ℝ) / K * Matrix.chernoffUpperRate δ) by ring,
      show - (n : ℝ) * δ ^ 2 / (3 * K) = -((n : ℝ) / K * (δ ^ 2 / 3)) by ring]
  have hlhs_le : 1 - 2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ ^ 2 / (3 * K)) ≤
      1 - 2 * (Fintype.card (Fin d → Fin (N + 1)) : ℝ) *
        Real.exp (- (n : ℝ) * Matrix.chernoffUpperRate δ / K) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_left hexp_le
      (by positivity : 0 ≤ 2 * (((N + 1) ^ d : ℕ) : ℝ))]
  exact hlhs_le.trans (hchern.trans (measureReal_mono hsub))

/-! ### 3. Logarithmic Sample-Size Stability Threshold -/

/-- **Sample-size tail threshold**: above the logarithmic sample-size bound, the exponential tail
bound in Theorem 1 is at most `ε`. -/
theorem sample_size_stability_threshold {d N n : ℕ} (α : ℝ) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_ge : (3 / δ ^ 2) * Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / ε) *
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤ (n : ℝ)) :
    2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ ^ 2 /
      (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤ ε := by
  set D : ℝ := (((N + 1) ^ d : ℕ) : ℝ)
  set K : ℝ := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d
  have hD_pos : 0 < D := Nat.cast_pos.mpr (pow_pos (Nat.succ_pos N) d)
  have hK_pos : 0 < K :=
    pow_pos (mul_pos (christoffelConstant_pos α) (Real.rpow_pos_of_pos (by positivity) _)) d
  have hlog_le : Real.log (2 * D / ε) ≤ (n : ℝ) * δ ^ 2 / (3 * K) := by
    have hmul := mul_le_mul_of_nonneg_right hn_ge (by positivity : 0 ≤ δ ^ 2 / (3 * K))
    have hcancel : (3 / δ ^ 2) * Real.log (2 * D / ε) * K * (δ ^ 2 / (3 * K)) =
        Real.log (2 * D / ε) := by field_simp [hδ0.ne', hK_pos.ne']
    rwa [hcancel, mul_div_assoc'] at hmul
  have hexp_le : Real.exp (- (n : ℝ) * δ ^ 2 / (3 * K)) ≤ ε / (2 * D) := by
    calc Real.exp (- (n : ℝ) * δ ^ 2 / (3 * K))
        ≤ Real.exp (-Real.log (2 * D / ε)) :=
          Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith)
      _ = ε / (2 * D) := by rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hε0), inv_div]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
    (mul_div_cancel₀ ε (by positivity))

/-- **High-probability stability above the sample-size threshold** (`δ ∈ (0, 1)`, `ε ∈ (0, 1]`). -/
theorem gramMatrix_posDef_and_l2CondNumber_le_prob_of_sample_size {d n : ℕ} {α : ℝ}
    (hα : -1 / 2 ≤ α) (N : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn_ge : (3 / δ ^ 2) * Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / ε) *
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤ (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Fin d → ℝ} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = betaProdMeasure d α) :
    1 - ε ≤ μ.real {ω | (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).PosDef ∧
      (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).l2CondNumber ≤
        (1 + δ) / (1 - δ)} := by
  have hD_ge : (1 : ℝ) ≤ (((N + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow d (N + 1) (Nat.succ_pos N)
  have hlog_pos : 0 < Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / ε) :=
    Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hK_pos : 0 < (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d :=
    pow_pos (mul_pos (christoffelConstant_pos α) (Real.rpow_pos_of_pos (by positivity) _)) d
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn_ge)
  linarith [gramMatrix_posDef_and_l2CondNumber_le_prob hn_pos hα N hδ0 hδ1 hX_ind hX_meas hX_law,
    sample_size_stability_threshold α hδ0 hε0 hn_ge]

/-! ### 4. Counterexamples Documenting Source Statement Discrepancies -/

/-- **Counterexample to the unrescaled shifted Jacobi supremum bound at `α = 1, k = 2, x = 1`**:
`etaConstant 1 * 2 ^ 1 * √(2 + 1 + 1 / 2) < |normShiftedJacobi 1 2 1|` (`2√7 e^{5/12} < √84`). -/
theorem not_ineq2_1_at_alpha_one_deg_two :
    etaConstant 1 * (2 : ℝ) ^ (1 : ℝ) * Real.sqrt (2 + 1 + 1 / 2) < |normShiftedJacobi 1 2 1| := by
  have heval : (shiftedJacobiPoly ℝ (1 + 1) (1 + 1) 2).eval 1 = 3 := by
    rw [shiftedJacobiPoly_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
      show (1 + 1 : ℝ) - 1 = 1 by ring, show (2 : ℝ) * 1 - 1 = 1 by ring,
      Polynomial.eval_one_jacobiPoly, show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num,
      Ring.choose_natCast]
    exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  have hnormSq : shiftedJacobiNormSq (1 + 1) (1 + 1) 2 = 3 / 28 := by
    rw [shiftedJacobiNormSq_def]
    have hch : Ring.choose ((1 + 1 : ℝ) + (1 + 1) + 2 * (2 : ℕ) - 2) 2 = 15 := by
      rw [show (1 + 1 : ℝ) + (1 + 1) + 2 * (2 : ℕ) - 2 = ((6 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast]
      exact_mod_cast (by decide : Nat.choose 6 2 = 15)
    have hG4 : Real.Gamma ((2 : ℕ) + (1 + 1 : ℝ)) = 6 := by
      rw [show ((2 : ℕ) : ℝ) + (1 + 1 : ℝ) = (3 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 3]; norm_num
    have hG8 : Real.Gamma ((1 + 1 : ℝ) + (1 + 1) + 2 * (2 : ℕ)) = 5040 := by
      rw [show (1 + 1 : ℝ) + (1 + 1) + 2 * (2 : ℕ) = (7 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 7]; norm_num
    rw [hch, hG4, hG8]; norm_num
  have hrhs_sq : |normShiftedJacobi 1 2 1| ^ 2 = 84 := by
    rw [sq_abs, normShiftedJacobi_def, heval, hnormSq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set L : ℝ := etaConstant 1 * (2 : ℝ) ^ (1 : ℝ) * Real.sqrt (2 + 1 + 1 / 2)
  have hL_nn : 0 ≤ L := mul_nonneg (mul_nonneg (etaConstant_pos (by norm_num)).le (by positivity))
    (Real.sqrt_nonneg _)
  have hL_sq : L ^ 2 = 28 * Real.exp (5 / 6) := by
    dsimp [L]; rw [etaConstant_def, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1), Real.rpow_one,
      show (1 : ℝ) / 6 + 1 ^ 2 / 4 = 5 / 12 by norm_num,
      show (2 : ℝ) + 1 + 1 / 2 = 7 / 2 by norm_num,
      show (Real.sqrt 2 * Real.exp (5 / 12) * 2 * Real.sqrt (7 / 2)) ^ 2 =
        4 * (Real.sqrt 2 ^ 2 * Real.sqrt (7 / 2) ^ 2) * (Real.exp (5 / 12)) ^ 2 by ring,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), sq (Real.exp (5 / 12)),
      ← Real.exp_add]; norm_num
  have hexp_lt : Real.exp (5 / 6) < 3 := by
    linarith [Real.exp_lt_exp.mpr (by norm_num : (5 / 6 : ℝ) < 1), Real.exp_one_lt_d9]
  nlinarith [abs_nonneg (normShiftedJacobi 1 2 1), hL_sq, hrhs_sq]

private lemma beta_mul_normShiftedJacobi_neg_half_zero_sq (t : ℝ) :
    ProbabilityTheory.beta (-1 / 2 + 1) (-1 / 2 + 1) * (normShiftedJacobi (-1 / 2) 0 t) ^ 2 =
      1 := by
  have hns_pos := shiftedJacobiNormSq_pos (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) 0
  have hns_eq : shiftedJacobiNormSq (1 / 2) (1 / 2) 0 = ProbabilityTheory.beta (1 / 2) (1 / 2) := by
    simp [shiftedJacobiNormSq_def, ProbabilityTheory.beta]
  rw [normShiftedJacobi_def, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, shiftedJacobiPoly_zero,
    eval_one, div_pow, one_pow, Real.sq_sqrt hns_pos.le, hns_eq,
    mul_one_div_cancel (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).ne']

private lemma beta_mul_normShiftedJacobi_neg_half_one_sq (t : ℝ) :
    ProbabilityTheory.beta (-1 / 2 + 1) (-1 / 2 + 1) * (normShiftedJacobi (-1 / 2) 1 t) ^ 2 =
      2 * (2 * t - 1) ^ 2 := by
  have hns_pos := shiftedJacobiNormSq_pos (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) 1
  rw [normShiftedJacobi_def, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, div_pow,
    Real.sq_sqrt hns_pos.le]
  have hpoly : (shiftedJacobiPoly ℝ (1 / 2) (1 / 2) 1).eval t = t - 1 / 2 := by
    rw [shiftedJacobiPoly_eq_sum_pow_X, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_one, Ring.choose_zero_right, mul_one, eval_add, eval_mul,
      eval_C, eval_X, pow_zero, Nat.sub_self, Ring.choose_one_right]; norm_num; ring
  have hns_eq :
      shiftedJacobiNormSq (1 / 2) (1 / 2) 1 = ProbabilityTheory.beta (1 / 2) (1 / 2) / 8 := by
    rw [shiftedJacobiNormSq_def, ProbabilityTheory.beta]
    have hG32 : Real.Gamma ((1 : ℕ) + (1 / 2 : ℝ)) = (1 / 2) * Real.Gamma (1 / 2) := by
      rw [show ((1 : ℕ) : ℝ) + (1 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num)]
    have hG3 : Real.Gamma ((1 / 2 : ℝ) + 1 / 2 + 2 * (1 : ℕ)) = 2 := by
      rw [show (1 / 2 : ℝ) + 1 / 2 + 2 * (1 : ℕ) = (2 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial 2]; norm_num
    have hG1 : Real.Gamma ((1 / 2 : ℝ) + 1 / 2) = 1 := by
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one]
    have hch : Ring.choose ((1 / 2 : ℝ) + 1 / 2 + 2 * (1 : ℕ) - 2) 1 = 1 := by
      rw [show (1 / 2 : ℝ) + 1 / 2 + 2 * (1 : ℕ) - 2 = 1 by norm_num, Ring.choose_one_right]
    rw [hch, hG32, hG3, hG1]; ring
  have hb_ne : ProbabilityTheory.beta (1 / 2) (1 / 2) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).ne'
  rw [hpoly, hns_eq]; field_simp [hb_ne]; ring

private lemma one_eighth_le_betaMeasure_half_Icc :
    (1 / 8 : ℝ) ≤ (betaMeasure (1 / 2) (1 / 2)).real (Set.Icc (19 / 20 : ℝ) 1) := by
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_le : Real.sin (Real.pi / 16) ≤ Real.sqrt (1 / 20) := by
    have h1 : Real.pi / 16 < 1 / 5 := by linarith [Real.pi_lt_d2]
    have h2 : (1 / 5 : ℝ) ≤ Real.sqrt (1 / 20) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact (Real.sin_le (by positivity)).trans (h1.trans_le h2).le
  have harcsin : Real.pi / 16 ≤ Real.arcsin (Real.sqrt (1 / 20)) := by
    rw [← Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ Real.pi / 16) (by linarith)]
    exact Real.arcsin_le_arcsin hsin_le
  have hcdf_ge : (1 / 8 : ℝ) ≤ (betaMeasure (1 / 2) (1 / 2)).real (Set.Iic (1 / 20)) := by
    rw [TauCeti.Probability.measureReal_Iic_betaMeasure (by norm_num) (by norm_num),
      ← TauCeti.Probability.cdf_betaMeasure_eq (by norm_num) (by norm_num),
      ← TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
      TauCeti.Probability.cdf_arcsineMeasure_eq]
    exact (show (1 / 8 : ℝ) = 2 / Real.pi * (Real.pi / 16) by field_simp [hpi.ne']; ring).trans_le
      (mul_le_mul_of_nonneg_left harcsin (by positivity))
  have hIic_le : (betaMeasure (1 / 2) (1 / 2)).real (Set.Iic (1 / 20)) ≤
      (betaMeasure (1 / 2) (1 / 2)).real (Set.Icc (0 : ℝ) (1 / 20)) := by
    have hsub : Set.Iic (1 / 20 : ℝ) ⊆ Set.Icc (0 : ℝ) (1 / 20) ∪ (Set.Icc (0 : ℝ) 1)ᶜ :=
      fun x hx ↦ if hx0 : 0 ≤ x then Or.inl ⟨hx0, hx⟩ else Or.inr fun hmem ↦ hx0 hmem.1
    have h0 : betaMeasure (1 / 2) (1 / 2) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2))
    have hnull : (betaMeasure (1 / 2) (1 / 2)).real (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.real, h0, ENNReal.toReal_zero]
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hrefl : (betaMeasure (1 / 2) (1 / 2)).real (Set.Icc (0 : ℝ) (1 / 20)) =
      (betaMeasure (1 / 2) (1 / 2)).real (Set.Icc (19 / 20 : ℝ) 1) := by
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Icc (0 : ℝ) (1 / 20) = Set.Icc (19 / 20 : ℝ) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    have hmeas_eq : betaMeasure (1 / 2) (1 / 2) (Set.Icc (0 : ℝ) (1 / 20)) =
        betaMeasure (1 / 2) (1 / 2) (Set.Icc (19 / 20 : ℝ) 1) := by
      conv_lhs => rw [← TauCeti.Probability.betaMeasure_map_one_sub (1 / 2) (1 / 2)]
      rw [Measure.map_apply (by fun_prop) measurableSet_Icc, hpre]
    rw [Measure.real, Measure.real, hmeas_eq]
  exact hcdf_ge.trans (hIic_le.trans_eq hrefl)

private lemma l2CondNumber_gt_three_of_sample_near_one {d n : ℕ} (i₀ : Fin n)
    (X : Fin n → Fin d → ℝ) (hX0 : ∀ j : Fin d, X i₀ j ∈ Set.Icc (19 / 20 : ℝ) 1)
    (hratio : (3 : ℝ) < ((131 / 50 : ℝ) ^ d) / (n : ℝ))
    (hpd : (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X)).PosDef) :
    3 < (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X)).l2CondNumber := by
  have hα_gt : (-1 : ℝ) < -1 / 2 := by norm_num
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₀
  have hH := hpd.isHermitian
  let e₀ : (Fin d → Fin 2) → ℝ := Pi.single 0 1
  have hG00 : e₀ ⬝ᵥ (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X) *ᵥ e₀) = 1 := by
    rw [show e₀ ⬝ᵥ (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X) *ᵥ e₀) =
        ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X) 0 0 by simp [e₀],
      gramMatrix_designMatrix_eq_sum hα_gt 1 X, Matrix.sum_apply]
    have hterm_zero (i : Fin n) : rankOneGram (-1 / 2) 1 n (X i) 0 0 = 1 / (n : ℝ) := by
      rw [rankOneGram_apply]
      have hbasis0 : gammaConst d (-1 / 2) *
          (tensorJacobiBasis d (-1 / 2) (fun j ↦ ((0 : Fin d → Fin 2) j).val) (X i) *
            tensorJacobiBasis d (-1 / 2) (fun j ↦ ((0 : Fin d → Fin 2) j).val) (X i)) = 1 := by
        rw [gammaConst_def, tensorJacobiBasis_def,
          show (ProbabilityTheory.beta (-1 / 2 + 1) (-1 / 2 + 1)) ^ d =
            ∏ _j : Fin d, ProbabilityTheory.beta (-1 / 2 + 1) (-1 / 2 + 1) by simp,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ ↦ by
          simpa only [sq, Pi.zero_apply, Fin.val_zero] using
            beta_mul_normShiftedJacobi_neg_half_zero_sq (X i j)
      linear_combination (1 / (n : ℝ)) * hbasis0
    simp_rw [hterm_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hmin_le_one : hH.minEigenvalue ≤ 1 := by
    have hq := hH.minEigenvalue_mul_dotProduct_le e₀
    rwa [show e₀ ⬝ᵥ e₀ = 1 by simp [e₀], mul_one, hG00] at hq
  let v : (Fin d → Fin 2) → ℝ :=
    fun m ↦ tensorJacobiBasis d (-1 / 2) (fun j ↦ (m j).val) (X i₀)
  have hchr_ge : (131 / 50 : ℝ) ^ d ≤ gammaConst d (-1 / 2) * (v ⬝ᵥ v) := by
    rw [show v ⬝ᵥ v = ∑ m : Fin d → Fin 2, (v m) ^ 2 by simp only [dotProduct, sq]]; dsimp only [v]
    rw [gammaConst_mul_sum_tensorJacobiBasis_sq_eq (-1 / 2) 1 (X i₀),
      show (131 / 50 : ℝ) ^ d = ∏ _j : Fin d, (131 / 50 : ℝ) by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    refine fin_prod_le (fun _ ↦ by norm_num) fun j ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one, mul_add,
      beta_mul_normShiftedJacobi_neg_half_zero_sq, beta_mul_normShiftedJacobi_neg_half_one_sq]
    nlinarith [(show (9 / 10 : ℝ) ≤ 2 * X i₀ j - 1 by linarith [(hX0 j).1])]
  have hvv_pos : 0 < v ⬝ᵥ v := (mul_pos_iff_of_pos_left (gammaConst_pos d hα_gt)).mp
    (lt_of_lt_of_le (by positivity) hchr_ge)
  have hrayleigh : (((131 / 50 : ℝ) ^ d) / (n : ℝ)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X) *ᵥ v) := by
    have h0_le : v ⬝ᵥ (rankOneGram (-1 / 2) 1 n (X i₀) *ᵥ v) ≤
        v ⬝ᵥ (ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) 1 X) *ᵥ v) := by
      rw [gramMatrix_designMatrix_eq_sum hα_gt 1 X, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.single_le_sum (f := fun i : Fin n ↦ v ⬝ᵥ (rankOneGram (-1 / 2) 1 n (X i) *ᵥ v))
        (fun i _ ↦ ?_) (Finset.mem_univ i₀)
      rw [dotProduct_rankOneGram_mulVec]
      exact mul_nonneg (div_nonneg (gammaConst_pos d hα_gt).le (Nat.cast_nonneg n)) (sq_nonneg _)
    have h0_eq : v ⬝ᵥ (rankOneGram (-1 / 2) 1 n (X i₀) *ᵥ v) =
        ((gammaConst d (-1 / 2) * (v ⬝ᵥ v)) / (n : ℝ)) * (v ⬝ᵥ v) := by
      rw [dotProduct_rankOneGram_mulVec]
      change (gammaConst d (-1 / 2) / (n : ℝ)) * (v ⬝ᵥ v) ^ 2 = _; ring
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hchr_ge (Nat.cast_nonneg n)) hvv_pos.le
      |>.trans_eq h0_eq.symm).trans h0_le
  have hmax_gt_3 : 3 < hH.maxEigenvalue :=
    lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_right hratio hvv_pos).trans_le
      (hrayleigh.trans (hH.dotProduct_le_maxEigenvalue_mul v))) hvv_pos.le
  rw [Matrix.l2CondNumber_def, hpd.l2_opNorm_mul_l2_opNorm_inv]
  exact (show (3 : ℝ) < hH.maxEigenvalue / 1 by linarith).trans_le
    (div_le_div_of_nonneg_left (by linarith) hpd.minEigenvalue_pos hmin_le_one)

/-- **Counterexample to the stability bound with `0 < B ≤ 1` at `α = -1 / 2`**:
at `d = 40, n = 3 * 10 ^ 15, α = -1 / 2, N = 1, δ = 1 / 2`, the product Beta measure satisfies all
i.i.d. hypotheses, yet for every `0 < B ≤ 1` the claimed probability bound fails strictly. -/
theorem not_theorem1_with_B_le_one :
    let d : ℕ := 40; let n : ℕ := 3 * 10 ^ 15
    let α : ℝ := -1 / 2; let N : ℕ := 1; let δ : ℝ := 1 / 2
    let μ : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ betaProdMeasure d α
    let X : Fin n → (Fin n → Fin d → ℝ) → Fin d → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i : Fin n, Measurable (X i)) ∧
      (∀ i : Fin n, μ.map (X i) = betaProdMeasure d α) ∧
      ∀ B : ℝ, 0 < B → B ≤ 1 →
        ¬ (1 - 2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ ^ 2 /
              (3 * (B * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
          μ.real {ω | (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).PosDef ∧
            (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).l2CondNumber ≤
              (1 + δ) / (1 - δ)}) := by
  intro d n α N δ μ X
  have : IsProbabilityMeasure (betaMeasure (α + 1) (α + 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num [α]) (by norm_num [α])
  have : IsProbabilityMeasure (betaProdMeasure d α) :=
    isProbabilityMeasure_betaProdMeasure d (by norm_num [α])
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  refine ⟨‹IsProbabilityMeasure μ›, ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin n ↦ betaProdMeasure d α)
      (X := fun _ (z : Fin d → ℝ) ↦ z) fun _ ↦ measurable_id.aemeasurable,
    fun i ↦ measurable_pi_apply i,
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure d α) i).map_eq,
    fun B hB0 hB1 hclaim ↦ ?_⟩
  let i₀ : Fin n := ⟨0, by positivity⟩
  let E : Set (Fin n → Fin d → ℝ) := {ω | ∀ j : Fin d, ω i₀ j ∈ Set.Icc (19 / 20 : ℝ) 1}
  let S : Set (Fin n → Fin d → ℝ) :=
    {ω | (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).PosDef ∧
      (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).l2CondNumber ≤ (1 + δ) / (1 - δ)}
  have hE_eq : E = Function.eval i₀ ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (19 / 20 : ℝ) 1) := by
    ext ω; simp only [E, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, Function.eval]
  have hE_meas : MeasurableSet E :=
    hE_eq ▸ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (measurable_pi_apply i₀)
  have hdisj : S ⊆ Eᶜ := fun ω hωS hωE ↦ by
    have hgt := l2CondNumber_gt_three_of_sample_near_one i₀ (X · ω) hωE
      (by norm_num [d, n] : (3 : ℝ) < ((131 / 50 : ℝ) ^ d) / (n : ℝ)) hωS.1
    exact hωS.2.not_gt ((show (1 + δ) / (1 - δ) = 3 by norm_num [δ]).symm ▸ hgt)
  have hE_prob_ge : (1 / 8 : ℝ) ^ d ≤ μ.real E := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure d α) i₀
    have hμE : μ E = (betaMeasure (1 / 2) (1 / 2) (Set.Icc (19 / 20 : ℝ) 1)) ^ d := by
      rw [hE_eq, show μ = Measure.pi fun _ : Fin n ↦ betaProdMeasure d α from rfl,
        hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
        betaProdMeasure_def, MeasureTheory.Measure.pi_pi]
      simp [α, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    rw [show μ.real E = ((betaMeasure (1 / 2) (1 / 2)).real (Set.Icc (19 / 20 : ℝ) 1)) ^ d by
      simp only [Measure.real, hμE, ENNReal.toReal_pow]]
    exact pow_le_pow_left₀ (by norm_num) one_eighth_le_betaMeasure_half_Icc d
  have hS_prob_le : μ.real S ≤ 1 - (1 / 8 : ℝ) ^ d := by
    have hcompl : μ.real Eᶜ = 1 - μ.real E := by rw [measureReal_compl hE_meas, probReal_univ]
    linarith [measureReal_mono (μ := μ) hdisj]
  have hexp_B : Real.exp (- (n : ℝ) * δ ^ 2 / (3 * (B * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
      Real.exp (- (n : ℝ) * δ ^ 2 / (3 * (2 : ℝ) ^ d)) := by
    rw [show ((N : ℝ) + 1) ^ (2 * α + 2) = 2 by norm_num [N, α]]; refine Real.exp_le_exp.mpr ?_
    have hB2_pos : 0 < (B * 2) ^ d := pow_pos (by positivity) d
    have hB2_le : (B * 2) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    have hdiv_ge : (n : ℝ) * δ ^ 2 / (3 * (2 : ℝ) ^ d) ≤ (n : ℝ) * δ ^ 2 / (3 * (B * 2) ^ d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [neg_mul, neg_div, neg_div]; linarith
  have htail_lt : 2 * (((N + 1) ^ d : ℕ) : ℝ) *
      Real.exp (- (n : ℝ) * δ ^ 2 / (3 * (2 : ℝ) ^ d)) < (1 / 8 : ℝ) ^ d := by
    have hexp_arg : - (n : ℝ) * δ ^ 2 / (3 * (2 : ℝ) ^ d) < -200 := by norm_num [n, δ, d]
    have hexp_200 : Real.exp (-200) < (1 / 2 : ℝ) ^ 200 := by
      rw [show (-200 : ℝ) = (200 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_neg,
        ← one_div]
      exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt (by norm_num)
        (by linarith [Real.exp_one_gt_d9])) (by positivity) (by norm_num)
    exact (mul_lt_mul_of_pos_left ((Real.exp_lt_exp.mpr hexp_arg).trans hexp_200)
      (by positivity)).trans (by norm_num [N, d])
  have htail_B_lt := (mul_le_mul_of_nonneg_left hexp_B (by positivity)).trans_lt htail_lt
  change 1 - 2 * (((N + 1) ^ d : ℕ) : ℝ) *
      Real.exp (- (n : ℝ) * δ ^ 2 / (3 * (B * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
    μ.real S at hclaim
  linarith

end Papers.arxiv_2202_01283
