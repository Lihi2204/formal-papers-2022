module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.TechnicalLemmas
public import Papers.arxiv_2203_01744.Operators
public import Papers.arxiv_2203_01744.OperatorInverses
public import Papers.arxiv_2203_01744.ProcessEngine
public import Papers.arxiv_2203_01744.StochasticProcess
public import Papers.arxiv_2203_01744.MinibatchProcess
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Bias and Variance Bounds for Accelerated SGD

This module proves the bias-operator contraction inequalities, discrete Volterra bias bounds,
last-iterate uniform-kurtosis bias bounds, variance covariance bounds, and cumulative variance
bounds for both single-sample and mini-batch AcSGD under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.01744».isMin_popRisk_iff_expectVec_noiseEta_eq_zero`: equivalence between
  global minimization of population risk $\mathcal{R}$ and first-order optimality
  $\mathbb{E}[\eta a_0] = 0$.
- `Papers.«arxiv-2203.01744».nesterovPotential_H_sum_general`,
  `Papers.«arxiv-2203.01744».nesterovPotential_H_inverse_general`: unrestricted Nesterov
  potential bounds valid for all $0 < \alpha, \beta$ with $(\alpha + 2\beta)\mathbf{H} \preccurlyeq
  I$ (without $\alpha \le \beta$, covering large mini-batches).
- `Papers.«arxiv-2203.01744».bias_cov_sum_sub_invOneSubOpTil_opM_le`,
  `Papers.«arxiv-2203.01744».minibatch_bias_cov_sum_sub_invOneSubOpTil_opMMinibatch_le`:
  Lemma 19 (`\label{lem:bias-opT-opTil}`).
- `Papers.«arxiv-2203.01744».sum_frobInner_upsilonMat_bias_cov_le`,
  `Papers.«arxiv-2203.01744».frobInner_upsilonMat_biasSumTheta_le`,
  `Papers.«arxiv-2203.01744».frobInner_upsilonMat_biasSumThetaMinibatch_le`: Lemma 20
  (`\label{lem:bias_sum_covariance}`), Lemma 6 ("Potential for Bias"), and Jensen bounds.
- `Papers.«arxiv-2203.01744».volterraKernel`,
  `Papers.«arxiv-2203.01744».final_iterate_volterra_bias`,
  `Papers.«arxiv-2203.01744».frobInner_upsilonMat_biasTheta_le`: Lemma 21
  (`\label{lem:final:iterate:app}`, cf. Lemma 8) and Lemma 22 (`\label{lem:last-iterate=main}`).
- `Papers.«arxiv-2203.01744».var_cov_le_invOneSubOpT`,
  `Papers.«arxiv-2203.01744».var_cov_le_xiInvBound`,
  `Papers.«arxiv-2203.01744».frobInner_upsilonMat_varTheta_le`,
  `Papers.«arxiv-2203.01744».minibatch_var_cov_le_invOneSubOpTMinibatch`,
  `Papers.«arxiv-2203.01744».minibatch_var_cov_le_xiInvBound`,
  `Papers.«arxiv-2203.01744».frobInner_upsilonMat_varSumTheta_le`,
  `Papers.«arxiv-2203.01744».frobInner_upsilonMat_varSumThetaMinibatch_le`: Lemma 25
  (`\label{lem:covariance-t}`, Lemma 7 `\label{lem:var-t-main}`) and Lemma 26
  (`\label{lem:var-main}`).

## Source correspondence

- Section 6 (`acceleration.tex:881-916`): Lemma 6 ("Potential for Bias"), Variance Lemma 7
  (`\label{lem:var-t-main}`), Final Iterate Risk Lemma 8 (`\label{lem:final:iterate:main:paper}`).
- Appendix C.2–C.3 (`asgd.tex:511-715`): Lemmas 19, 20, 21, 22, and Jensen bound.
- Appendix C.4–C.5 (`asgd.tex:716-1078`): Lemmas 25, 26, and generalized Nesterov potentials.

- Note on Lemma 21 (`asgd.tex:626`; cf. Lemma 8 `acceleration.tex:909`): uses the intended index
  `k` from the proof (`asgd.tex:647, 651`, matching `∑ k < t, g_H(t - 1 - k) * f(θ_{b,k})`).
- Uses repaired Lemma 28 (`nesterovPotential_H_inverse_general`) and repaired Lemma 15
  (requiring $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

private lemma frobInner_conj_eq {n : Type*} [Fintype n] (A P B : Matrix n n ℝ) :
    frobInner A (P * B * Pᵀ) = frobInner (Pᵀ * A * P) B := by
  simp only [frobInner_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc Aᵀ (P * B) Pᵀ, Matrix.trace_mul_comm (Aᵀ * (P * B)) Pᵀ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ Aᵀ P]

private lemma expectMat_finsetSum {n ι Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    (s : Finset ι) (F : ι → Ω' → Matrix n n ℝ) (hF : ∀ k ∈ s, MatIntegrable P (F k)) :
    expectMat P (fun ω ↦ ∑ k ∈ s, F k ω) = ∑ k ∈ s, expectMat P (F k) :=
  Matrix.ext fun i j ↦ by
    simpa only [expectMat_apply, Matrix.sum_apply] using integral_finsetSum s fun k hk ↦ hF k hk i j

private lemma matIntegrable_finsetSum {n ι Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    (s : Finset ι) {F : ι → Ω' → Matrix n n ℝ} (hF : ∀ k ∈ s, MatIntegrable P (F k)) :
    MatIntegrable P (fun ω ↦ ∑ k ∈ s, F k ω) := fun i j ↦ by
  simpa only [Matrix.sum_apply] using integrable_finsetSum s fun k hk ↦ hF k hk i j

private lemma matrix_hasSum_iff {n : Type*} {F : ℕ → Matrix n n ℝ} {S : Matrix n n ℝ} :
    HasSum F S ↔ ∀ i j, HasSum (fun t ↦ F t i j) (S i j) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds.trans (by
    simp only [Matrix.sum_apply, HasSum]))

private lemma matrix_summable_iff {n : Type*} {F : ℕ → Matrix n n ℝ} :
    Summable F ↔ ∀ i j, Summable (fun t ↦ F t i j) :=
  ⟨fun h i j ↦ (matrix_hasSum_iff.mp h.hasSum i j).summable,
    fun h ↦ ⟨Matrix.of fun i j ↦ ∑' t, F t i j, matrix_hasSum_iff.mpr fun i j ↦ (h i j).hasSum⟩⟩

private lemma matrix_tsum_apply {n : Type*} {F : ℕ → Matrix n n ℝ} (hF : Summable F) (i j : n) :
    (∑' t, F t) i j = ∑' t, F t i j := ((matrix_hasSum_iff.mp hF.hasSum) i j).tsum_eq.symm

private lemma quadForm_linear_continuous {n : Type*} [Fintype n] (x : n → ℝ) :
    Continuous (fun M : Matrix n n ℝ ↦ star x ⬝ᵥ M *ᵥ x) :=
  LinearMap.continuous_of_finiteDimensional (⟨⟨fun M ↦ star x ⬝ᵥ M *ᵥ x,
    fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]⟩,
    fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]⟩ : Matrix n n ℝ →ₗ[ℝ] ℝ)

private lemma posSemidef_tsum {n : Type*} [Finite n] {F : ℕ → Matrix n n ℝ}
    (hF : Summable F) (hPsd : ∀ t, (F t).PosSemidef) : (∑' t, F t).PosSemidef := by
  let _ := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by
      rw [Matrix.transpose_apply, matrix_tsum_apply hF, matrix_tsum_apply hF]
      exact tsum_congr fun t ↦
        congr_fun (congr_fun (isHermitian_iff_isSymm.mp (hPsd t).isHermitian) i) j)) fun x ↦
    ge_of_tendsto'
      ((quadForm_linear_continuous x).continuousAt.tendsto.comp hF.hasSum.tendsto_sum_nat)
      fun N ↦ (by
        induction N with
        | zero => simp [PosSemidef.zero]
        | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (hPsd k) :
        (∑ t ∈ Finset.range N, F t).PosSemidef).dotProduct_mulVec_nonneg x

private lemma sum_range_loewnerLE_tsum {n : Type*} [Finite n] {F : ℕ → Matrix n n ℝ}
    (hF : Summable F) (hPsd : ∀ t, (F t).PosSemidef) (N : ℕ) :
    LoewnerLE (∑ t ∈ Finset.range N, F t) (∑' t, F t) := by
  rw [loewnerLE_iff, (hF.sum_add_tsum_nat_add N).symm, add_sub_cancel_left]
  exact posSemidef_tsum (matrix_summable_iff.mpr fun i j ↦
    ((matrix_summable_iff.mp hF) i j).comp_injective (add_left_injective N)) fun t ↦ hPsd (t + N)

/-! ### Optimality Equivalence and First-Order Condition -/

section Optimality
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}

private lemma integrable_noiseEta_parts (xStar : Vec d)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hBA : VecIntegrable μ (fun ω ↦ b₀ ω • a₀ ω)) (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) :
    VecIntegrable μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) ∧
      Integrable (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) μ := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [show (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i) =
        fun ω ↦ (b₀ ω • a₀ ω) i - ∑ j : Fin d, xStar j * (a₀ ω j * a₀ ω i) by
      ext ω; simp [noiseEta_def, sub_mul, inner_eq_sum, Finset.sum_mul, mul_assoc]]
    exact (hBA i).sub (integrable_finsetSum _ fun j _ ↦ (hCov j i).const_mul (xStar j))
  · rw [show (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) =
        fun ω ↦ (b₀ ω) ^ 2 - 2 * (∑ j : Fin d, xStar j * (b₀ ω • a₀ ω) j) +
          ⟪xStar, a₀ ω⟫ ^ 2 by
      ext ω
      have hSum : ⟪xStar, a₀ ω⟫ * b₀ ω = ∑ j : Fin d, xStar j * (b₀ ω • a₀ ω) j := by
        rw [inner_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
      simp only [noiseEta_def]; linarith [hSum]]
    exact (hBSq.sub ((integrable_finsetSum _ fun j _ ↦
      (hBA j).const_mul (xStar j)).const_mul 2)).add
      (integrable_inner_sq_of_matIntegrable_outer hCov xStar)

private lemma popRisk_sub_popRisk_eq_general (x xStar : Vec d)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hBA : VecIntegrable μ (fun ω ↦ b₀ ω • a₀ ω)) (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) :
    popRisk μ a₀ b₀ x - popRisk μ a₀ b₀ xStar =
      (1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (x - xStar) -
        ⟪x - xStar, expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω)⟫ := by
  obtain ⟨hEtaA, hEtaSq⟩ := integrable_noiseEta_parts xStar hCov hBA hBSq
  have hDiff : ∀ ω, (⟪x, a₀ ω⟫ - b₀ ω) ^ 2 - (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2 =
      ⟪x - xStar, a₀ ω⟫ ^ 2 - 2 * ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫ := by
    intro ω
    have h1 := inner_sub_eq_inner_sub_sub_noiseEta x xStar (a₀ ω) (b₀ ω)
    have h2 : ⟪xStar, a₀ ω⟫ - b₀ ω = -noiseEta xStar (a₀ ω) (b₀ ω) := by simp [noiseEta_def]
    rw [h1, h2, real_inner_smul_right]; ring
  have hCrossInt : Integrable (fun ω ↦ ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) μ := by
    rw [show (fun ω ↦ ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) =
        fun ω ↦ ∑ i : Fin d, (x - xStar) i * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i from
      funext fun ω ↦ inner_eq_sum (x - xStar) _]
    exact integrable_finsetSum _ fun i _ ↦ (hEtaA i).const_mul ((x - xStar) i)
  have hQuadInt := integrable_inner_sq_of_matIntegrable_outer hCov (x - xStar)
  have hStarInt : Integrable (fun ω ↦ (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2) μ := by
    simpa only [show ∀ ω, (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2 = (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 from
      fun ω ↦ by simp [noiseEta_def]; ring] using hEtaSq
  have hXInt : Integrable (fun ω ↦ (⟪x, a₀ ω⟫ - b₀ ω) ^ 2) μ := by
    rw [show (fun ω ↦ (⟪x, a₀ ω⟫ - b₀ ω) ^ 2) = fun ω ↦ (⟪x - xStar, a₀ ω⟫ ^ 2 -
          2 * ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) + (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2 from
      funext fun ω ↦ by linarith [hDiff ω]]
    exact (hQuadInt.sub (hCrossInt.const_mul 2)).add hStarInt
  have hCrossVal : ∫ ω, ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫ ∂μ =
      ⟪x - xStar, expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω)⟫ := by
    rw [show (fun ω ↦ ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) =
        fun ω ↦ ∑ i : Fin d, (x - xStar) i * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i from
      funext fun ω ↦ inner_eq_sum (x - xStar) _,
      integral_finsetSum _ fun i _ ↦ (hEtaA i).const_mul ((x - xStar) i), inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, expectVec_apply]
  rw [popRisk_def, popRisk_def, ← mul_sub, ← integral_sub hXInt hStarInt]
  simp_rw [hDiff]
  rw [integral_sub hQuadInt (hCrossInt.const_mul 2), integral_const_mul, hCrossVal,
    ← quadForm_covMatrix μ a₀ hCov (x - xStar)]; ring

/-- Equivalence between $x_*$ being a global minimizer of $\mathcal{R}$ and the first-order
optimality condition $\mathbb{E}[\eta a_0] = 0$. -/
theorem isMin_popRisk_iff_expectVec_noiseEta_eq_zero (xStar : Vec d)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hBA : VecIntegrable μ (fun ω ↦ b₀ ω • a₀ ω)) (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) :
    (∀ x, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x) ↔
      expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 := by
  obtain ⟨hEtaA, hEtaSq⟩ := integrable_noiseEta_parts xStar hCov hBA hBSq
  refine ⟨fun hMin ↦ ?_, fun hOpt x ↦ popRisk_le_popRisk μ a₀ b₀ x xStar hOpt hCov hEtaA hEtaSq⟩
  by_contra hNe
  set g := expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω)
  have hgPos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hNe)
  have hQnn : 0 ≤ quadForm (covMatrix μ a₀) g :=
    quadForm_nonneg_of_posSemidef (posSemidef_covMatrix μ a₀ hCov) g
  set t : ℝ := ‖g‖ ^ 2 / (quadForm (covMatrix μ a₀) g + 1)
  have htPos : 0 < t := div_pos hgPos (by linarith)
  have hDiff := popRisk_sub_popRisk_eq_general (xStar + t • g) xStar hCov hBA hBSq
  rw [add_sub_cancel_left, quadForm_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    at hDiff
  have hLe : 0 ≤ (1 / 2 : ℝ) * (t ^ 2 * quadForm (covMatrix μ a₀) g) - t * ‖g‖ ^ 2 := by
    linarith [hMin (xStar + t • g)]
  have hMul : t * quadForm (covMatrix μ a₀) g < ‖g‖ ^ 2 := by
    calc t * quadForm (covMatrix μ a₀) g
        = ‖g‖ ^ 2 * (quadForm (covMatrix μ a₀) g / (quadForm (covMatrix μ a₀) g + 1)) := by
          dsimp only [t]; ring
      _ < ‖g‖ ^ 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hgPos
      _ = ‖g‖ ^ 2 := mul_one _
  nlinarith [mul_pos htPos hgPos]

/-- Derives $\mathbb{E}[\eta a_0] = 0$ from global minimization of $\mathcal{R}$ and sample moment
integrability. -/
theorem expectVec_noiseEta_eq_zero_of_isMin {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure μ] {a : Ω' → Vec d} {b : Ω' → ℝ} {xStar : Vec d}
    (hId : IdentDistrib (fun ω ↦ (a ω, b ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hMin : ∀ x, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) :
    expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0 :=
  (isMin_popRisk_iff_expectVec_noiseEta_eq_zero xStar hCov
    (vecIntegrable_b_smul_a hId hCov hNoiseInt) hBSq).mp hMin
end Optimality

/-! ### Generalized Nesterov Potentials Without `α ≤ β` -/

section GeneralPotentials

private def quadLyap (a b u w : ℝ) : ℝ := 2 * a * u ^ 2 - 2 * a * u * w + (2 - b) * w ^ 2

private lemma quadLyap_step (a b u w : ℝ) :
    quadLyap a b u w - quadLyap a b ((1 - a - b) * u + w) (-a * u + w) =
      a * b * (4 - a - 2 * b) * u ^ 2 := by
  dsimp only [quadLyap]; ring

private lemma quadLyap_gammaMat_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b ≤ 1)
    (v₀ : Fin 2 → ℝ) (t : ℕ) :
    quadLyap a b ((gammaMat a b ^ t).mulVec v₀ 0 + (gammaMat a b ^ t).mulVec v₀ 1)
        ((gammaMat a b ^ t).mulVec v₀ 1) ≤
      quadLyap a b (v₀ 0 + v₀ 1) (v₀ 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hV : (gammaMat a b ^ (t + 1)).mulVec v₀ =
        (gammaMat a b).mulVec ((gammaMat a b ^ t).mulVec v₀) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    set v := (gammaMat a b ^ t).mulVec v₀
    have hU : (gammaMat a b).mulVec v 0 + (gammaMat a b).mulVec v 1 =
        (1 - a - b) * (v 0 + v 1) + v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hW : (gammaMat a b).mulVec v 1 = -a * (v 0 + v 1) + v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hStep := quadLyap_step a b (v 0 + v 1) (v 1)
    have hNonneg : 0 ≤ a * b * (4 - a - 2 * b) * (v 0 + v 1) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg ha hb) (by linarith)) (sq_nonneg _)
    rw [hV, hU, hW]; linarith

private lemma quadLyap_ge_pair_sq {a b u w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b ≤ 1) :
    a * (u ^ 2 + ((1 - a - b) * u + w) ^ 2) ≤ quadLyap a b u w := by
  have hDiff : quadLyap a b u w - a * (u ^ 2 + ((1 - a - b) * u + w) ^ 2) =
      (2 - a - b) * ((w - a * u) ^ 2 + a * b * u ^ 2) := by
    dsimp only [quadLyap]; ring
  have h1 : 0 ≤ 2 - a - b := by linarith
  have h2 : 0 ≤ (w - a * u) ^ 2 + a * b * u ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  linarith [mul_nonneg h1 h2]

private lemma sum_sq_add_gammaMat_pow_mulVec_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + 2 * b ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1),
        ((gammaMat a b ^ t).mulVec ![0, 1] 0 + (gammaMat a b ^ t).mulVec ![0, 1] 1) ^ 2 ≤
      min ((T + 1 : ℝ) / a) (4 * (T + 1 : ℝ) * (T + 2 : ℝ) / b) := by
  let u : ℕ → ℝ := fun t ↦ (gammaMat a b ^ t).mulVec ![0, 1] 0 + (gammaMat a b ^ t).mulVec ![0, 1] 1
  let w : ℕ → ℝ := fun t ↦ (gammaMat a b ^ t).mulVec ![0, 1] 1
  have hSucc : ∀ t : ℕ, u (t + 1) = (1 - a - b) * u t + w t := fun t ↦ by
    dsimp only [u, w]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hPair : ∀ t : ℕ, a * (u t ^ 2 + u (t + 1) ^ 2) ≤ 2 := fun t ↦ by
    have hQ := quadLyap_gammaMat_pow_le ha.le hb.le hab ![0, 1] t
    have h0 : quadLyap a b (![0, 1] 0 + ![0, 1] 1) (![0, 1] 1) = 2 - b := by
      simp [quadLyap]
    have hGe := quadLyap_ge_pair_sq (u := u t) (w := w t) ha.le hb.le hab
    rw [← hSucc t] at hGe
    dsimp only [u, w] at hGe h0 ⊢; linarith
  have hSumA : ∀ N : ℕ, a * ∑ t ∈ Finset.range (N + 1), u t ^ 2 ≤ (N + 1 : ℝ) := fun N ↦ by
    induction N using Nat.twoStepInduction with
    | zero =>
      simp only [zero_add, Finset.sum_range_one]
      have hU0 : u 0 = 1 := by simp [u]
      rw [hU0, one_pow, mul_one]; linarith
    | one =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
      exact hPair 0
    | more k ih _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, add_assoc]
      have hP := hPair (k + 1)
      push_cast at ih ⊢; linarith
  have hTri : ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) = (T + 1 : ℝ) * (T + 2 : ℝ) / 2 := by
    have hGen : ∀ N : ℕ,
        ∑ t ∈ Finset.range (N + 1), (t + 1 : ℝ) = (N + 1 : ℝ) * (N + 2 : ℝ) / 2 := fun N ↦ by
      induction N with
      | zero => norm_num
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    exact hGen T
  refine le_min ((le_div_iff₀' ha).mpr (hSumA T)) ?_
  by_cases hAB : a ≤ b
  · calc ∑ t ∈ Finset.range (T + 1), u t ^ 2
        ≤ ∑ t ∈ Finset.range (T + 1), min (1 / a) (8 * (t + 1 : ℝ) / b) :=
          Finset.sum_le_sum fun t _ ↦ sq_add_gammaMat_pow_mulVec_le_min ha hAB (by linarith) t
      _ ≤ ∑ t ∈ Finset.range (T + 1), 8 * (t + 1 : ℝ) / b :=
          Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = (8 / b) * ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = 4 * (T + 1 : ℝ) * (T + 2 : ℝ) / b := by rw [hTri]; ring
  · push Not at hAB
    have hStepB : ∀ t : ℕ, u t ^ 2 ≤ 8 * (t + 1 : ℝ) / b := fun t ↦ by
      have hUt : a * u t ^ 2 ≤ 2 := by nlinarith [hPair t, mul_nonneg ha.le (sq_nonneg (u (t + 1)))]
      calc u t ^ 2 ≤ 2 / a := (le_div_iff₀' ha).mpr hUt
        _ ≤ 2 / b := div_le_div_of_nonneg_left (by norm_num) hb hAB.le
        _ ≤ 8 * (t + 1 : ℝ) / b :=
            div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) t]) hb.le
    calc ∑ t ∈ Finset.range (T + 1), u t ^ 2
        ≤ ∑ t ∈ Finset.range (T + 1), 8 * (t + 1 : ℝ) / b :=
          Finset.sum_le_sum fun t _ ↦ hStepB t
      _ = (8 / b) * ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = 4 * (T + 1 : ℝ) * (T + 2 : ℝ) / b := by rw [hTri]; ring

private lemma frobInner2_invA2Mat_gammaMat_pow_le_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + 2 * b ≤ 1) (t : ℕ) :
    frobInner2 (invA2Mat a) (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) ≤ 2 := by
  by_cases hAB : a ≤ b
  · have hFr : a / (1 - b) ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos (by nlinarith))).mpr (by nlinarith [sq_nonneg b])
    linarith [frobInner2_invA2Mat_gammaMat_pow_le ha hAB (by linarith) t]
  · push Not at hAB
    have hb3 : 3 * b ≤ 1 := by linarith
    have hQ0 : quadLyap a b (b + a) a ≤ 3 * a ^ 2 := by
      have hEq : quadLyap a b (b + a) a = a ^ 2 * (2 + b) + 2 * a * b ^ 2 := by
        dsimp only [quadLyap]; ring
      nlinarith [mul_nonneg hb.le (show 0 ≤ a - b by linarith)]
    set w := (gammaMat a b ^ t).mulVec ![b, a] 1
    set u := (gammaMat a b ^ t).mulVec ![b, a] 0 + w
    have hQ := quadLyap_gammaMat_pow_le ha.le hb.le hab ![b, a] t
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hQ
    have hLow : (3 / 2 : ℝ) * w ^ 2 ≤ quadLyap a b u w := by
      have hId : quadLyap a b u w - (3 / 2 : ℝ) * w ^ 2 =
          2 * a * (u - w / 2) ^ 2 + ((1 - (a + 2 * b)) / 2) * w ^ 2 := by
        dsimp only [quadLyap]; ring
      have hR : 0 ≤ 2 * a * (u - w / 2) ^ 2 + ((1 - (a + 2 * b)) / 2) * w ^ 2 :=
        add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (by linarith) (sq_nonneg _))
      linarith
    have hW : w ^ 2 ≤ 2 * a ^ 2 := by linarith
    rw [frobInner2_invA2Mat, show (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) 1 1 =
        w ^ 2 by
      simp only [w, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, alephMat_apply_zero_zero, alephMat_apply_zero_one,
        alephMat_apply_one_zero, alephMat_apply_one_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring]
    calc (1 / a ^ 2) * w ^ 2 ≤ (1 / a ^ 2) * (2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 2 := by field_simp [ha.ne']

/-- Generalized cumulative Nesterov bias potential valid for all
$0 < \alpha, \beta$ satisfying $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ (without requiring
$\alpha \le \beta$). -/
theorem nesterovPotential_H_sum_general {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (x₀ xStar : Vec d) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat H)
        ((opTil H α β)^[t] (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)))) ≤
      min ((T + 1 : ℝ) / α) (4 * (T + 1 : ℝ) * (T + 2 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let z := x₀ - xStar
  have hOuter : outerBlock (toBlockVec 0 z) (toBlockVec 0 z) = kron2 (invA2Mat 1) (outer z z) := by
    ext (i | i) (j | j) <;> simp [kron2_def, outerBlock_apply, outer_apply, toBlockVec_def]
  have hTerm : ∀ (t : ℕ) (i : Fin d),
      frobInner (kron2 (((gammaMat (α * lam i) (β * lam i) ^ t)ᵀ * (lam i • onesMat2) *
          gammaMat (α * lam i) (β * lam i) ^ t)) (outer (e i) (e i)))
        (kron2 (invA2Mat 1) (outer z z)) =
      lam i * ((gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 0 +
        (gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 1) ^ 2 * ⟪e i, z⟫ ^ 2 := by
    intro t i
    have hF : frobInner2 ((gammaMat (α * lam i) (β * lam i) ^ t)ᵀ * (lam i • onesMat2) *
          gammaMat (α * lam i) (β * lam i) ^ t) (invA2Mat 1) =
        lam i * ((gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 0 +
          (gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 1) ^ 2 := by
      rw [frobInner2_def, ← trace_transpose, Matrix.transpose_mul, transpose_transpose,
        ← frobInner2_def, frobInner2_invA2Mat]
      simp only [one_pow, div_one, one_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, onesMat2_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [frobInner_kron2, hF, frobInner_outer_self, quadForm_outer_self, real_inner_comm]
  have hEach : ∀ t : ℕ, frobInner (upsilonMat H) ((opTil H α β)^[t]
        (outerBlock (toBlockVec 0 z) (toBlockVec 0 z))) =
      ∑ i : Fin d, lam i * ((gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 0 +
        (gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 1) ^ 2 * ⟪e i, z⟫ ^ 2 := by
    intro t
    have hConj : (meanA α β H ^ t)ᵀ * upsilonMat H * meanA α β H ^ t =
        ∑ i : Fin d, kron2 ((gammaMat (α * lam i) (β * lam i) ^ t)ᵀ * (lam i • onesMat2) *
          gammaMat (α * lam i) (β * lam i) ^ t) (outer (e i) (e i)) := by
      rw [meanA_pow_eq_sum_kron2 α β hH.isHermitian t, upsilonMat_eq_sum_kron2 hH.isHermitian,
        transpose_sum]
      simp_rw [kron2_transpose, outer_transpose]
      rw [sum_kron2_mul_sum_kron2, sum_kron2_mul_sum_kron2]
    rw [opTil_iterate_eq, frobInner_conj_eq, hConj, hOuter, frobInner_sum_left]
    exact Finset.sum_congr rfl fun i _ ↦ hTerm t i
  rw [Finset.sum_congr rfl fun t _ ↦ hEach t, Finset.sum_comm]
  calc ∑ i : Fin d, ∑ t ∈ Finset.range (T + 1),
        lam i * ((gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 0 +
          (gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 1) ^ 2 * ⟪e i, z⟫ ^ 2
      = ∑ i : Fin d, (lam i * ∑ t ∈ Finset.range (T + 1),
          ((gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 0 +
            (gammaMat (α * lam i) (β * lam i) ^ t).mulVec ![0, 1] 1) ^ 2) * ⟪e i, z⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, Finset.mul_sum]
    _ ≤ ∑ i : Fin d, min ((T + 1 : ℝ) / α) (4 * (T + 1 : ℝ) * (T + 2 : ℝ) / β) * ⟪e i, z⟫ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
          have hLP : 0 < lam i := posDef_eigenvalues_pos hH i
          have hS : (α + 2 * β) * lam i ≤ 1 := by
            have hNn := quadForm_nonneg_of_posSemidef ((loewnerLE_iff _ _).mp hL) (e i)
            have hMv : matVec H (e i) = lam i • e i := by
              ext j
              simpa [matVec_apply] using congr_fun (hH.isHermitian.mulVec_eigenvectorBasis i) j
            rw [quadForm_def, matVec_sub_left, matVec_one, matVec_smul_left, hMv, inner_sub_right,
              real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              show ‖e i‖ = 1 by simp [e]] at hNn
            linarith
          have hB := mul_le_mul_of_nonneg_left (sum_sq_add_gammaMat_pow_mulVec_le
            (mul_pos hα hLP) (mul_pos hβ hLP) (by linarith) T) hLP.le
          rw [mul_min_of_nonneg _ _ hLP.le,
            show lam i * ((T + 1 : ℝ) / (α * lam i)) = (T + 1 : ℝ) / α by
              field_simp [hLP.ne'],
            show lam i * (4 * (T + 1 : ℝ) * (T + 2 : ℝ) / (β * lam i)) =
              4 * (T + 1 : ℝ) * (T + 2 : ℝ) / β by field_simp [hLP.ne']] at hB
          exact hB) (sq_nonneg _)
    _ = min ((T + 1 : ℝ) / α) (4 * (T + 1 : ℝ) * (T + 2 : ℝ) / β) * ‖z‖ ^ 2 := by
        rw [← Finset.mul_sum, e.sum_sq_inner_right z]

/-- Generalized Nesterov inverse potential bound valid for all
$0 < \alpha, \beta$ satisfying $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ (without requiring
$\alpha \le \beta$). -/
theorem nesterovPotential_H_inverse_general {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (t : ℕ) :
    frobInner (invAlpha2HInv α H) ((opTil H α β)^[t] (xiMat α β H)) ≤ 2 * (d : ℝ) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let G := fun i ↦ gammaMat (α * lam i) (β * lam i) ^ t
  have hOp : (opTil H α β)^[t] (xiMat α β H) =
      ∑ i : Fin d, kron2 (G i * (lam i • alephMat α β) * (G i)ᵀ) (outer (e i) (e i)) := by
    rw [opTil_iterate_eq, meanA_pow_eq_sum_kron2 α β hH.isHermitian t,
      xiMat_eq_sum_kron2 α β hH.isHermitian, transpose_sum]
    simp_rw [kron2_transpose, outer_transpose]
    rw [sum_kron2_mul_sum_kron2, sum_kron2_mul_sum_kron2]
  rw [hOp, invAlpha2HInv_eq_sum_kron2 α hH, frobInner_sum_kron2]
  calc ∑ i : Fin d, frobInner2 ((lam i)⁻¹ • invA2Mat α) (G i * (lam i • alephMat α β) * (G i)ᵀ)
      ≤ ∑ _ : Fin d, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hLP : 0 < lam i := posDef_eigenvalues_pos hH i
        have hS : (α + 2 * β) * lam i ≤ 1 := by
          have hNn := quadForm_nonneg_of_posSemidef ((loewnerLE_iff _ _).mp hL) (e i)
          have hMv : matVec H (e i) = lam i • e i := by
            ext j; simpa [matVec_apply] using congr_fun (hH.isHermitian.mulVec_eigenvectorBasis i) j
          rw [quadForm_def, matVec_sub_left, matVec_one, matVec_smul_left, hMv, inner_sub_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            show ‖e i‖ = 1 by simp [e]] at hNn
          linarith
        have hEqF :
            frobInner2 ((lam i)⁻¹ • invA2Mat α) (G i * (lam i • alephMat α β) * (G i)ᵀ) =
              frobInner2 (invA2Mat (α * lam i))
                (G i * alephMat (α * lam i) (β * lam i) * (G i)ᵀ) := by
          have hAl : alephMat (α * lam i) (β * lam i) = (lam i) ^ 2 • alephMat α β := by
            ext r c; fin_cases r <;> fin_cases c <;> simp [alephMat_def] <;> ring
          rw [frobInner2_invA2Mat, frobInner2_def, hAl]
          simp only [trace, diag_apply, Fin.sum_univ_two, Fin.isValue, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, invA2Mat_apply_zero_zero,
            invA2Mat_apply_zero_one, invA2Mat_apply_one_zero, invA2Mat_apply_one_one]
          field_simp [hLP.ne']; ring
        rw [hEqF]
        exact frobInner2_invA2Mat_gammaMat_pow_le_two (mul_pos hα hLP) (mul_pos hβ hLP)
          (by linarith) t
    _ = 2 * (d : ℝ) := by simp [mul_comm]
end GeneralPotentials

/-! ### Bias Operator Contractions (Lemmas 19 & 20) -/

section BiasLemmas

private lemma eigen_lt_one_of_step {H : Mat d} (hH : H.PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hL : LoewnerLE ((α + 2 * β) • H) 1) (i : Fin d) :
    α * hH.isHermitian.eigenvalues i < 1 ∧ β * hH.isHermitian.eigenvalues i < 1 := by
  have hLP := posDef_eigenvalues_pos hH i
  have hNn := quadForm_nonneg_of_posSemidef ((loewnerLE_iff _ _).mp hL)
    (hH.isHermitian.eigenvectorBasis i)
  have hMv : matVec H (hH.isHermitian.eigenvectorBasis i) =
      hH.isHermitian.eigenvalues i • hH.isHermitian.eigenvectorBasis i := by
    ext j; simpa [matVec_apply] using congr_fun (hH.isHermitian.mulVec_eigenvectorBasis i) j
  rw [quadForm_def, matVec_sub_left, matVec_one, matVec_smul_left, hMv, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖hH.isHermitian.eigenvectorBasis i‖ = 1 by simp] at hNn
  exact ⟨by nlinarith, by nlinarith⟩

private lemma loewnerLE_step_of_fourthMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a₀ : Ω → Vec d} {R α β : ℝ} (hH : (covMatrix μ a₀).PosDef)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hFourthM : HasFourthMoment μ a₀ R) (hα : 0 < α) (hβ : 0 < β)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ 1) : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1 := by
  have hHL := loewnerLE_covMatrix_of_hasFourthMoment hCov hFourth hFourthM hH
  refine ((mul_smul (α + 2 * β) (R ^ 2) (1 : Mat d)).symm ▸
    hHL.smul_of_nonneg (by linarith)).trans ?_
  rw [loewnerLE_iff]; nth_rw 1 [← one_smul ℝ (1 : Mat d)]; rw [← sub_smul]
  exact PosSemidef.one.smul (by linarith)

private lemma sum_loewnerLE_univ_range {n : Type*} (N : ℕ) (A B : ℕ → Matrix n n ℝ)
    (h : ∀ k ∈ Finset.range N, LoewnerLE (A k) (B k)) :
    LoewnerLE (∑ k ∈ Finset.range N, A k) (∑ k ∈ Finset.range N, B k) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact LoewnerLE.rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih fun k hk ↦ h k (Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_succ N)))).add
      (h N (Finset.mem_range_succ_iff.mpr le_rfl))

/-- Abstract bias-covariance Duhamel inequality: for any PSD covariance sequence satisfying the
Duhamel recursion $C_t = \widetilde{\mathcal{T}}^t C_0 +
\sum_{k < t} \widetilde{\mathcal{T}}^{t-1-k} \mathcal{M}' C_k$,
$(I - (I - \widetilde{\mathcal{T}})^{-1} \circ \mathcal{M}')
\sum_{t=0}^T C_t \preccurlyeq \sum_{t=0}^T \widetilde{\mathcal{T}}^t C_0$. -/
theorem opTil_bias_cov_sum_le {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1)
    (opM' : BlockMat d → BlockMat d) (hM0 : opM' 0 = 0)
    (hMAdd : ∀ A B, opM' (A + B) = opM' A + opM' B)
    (hMPsd : ∀ {A : BlockMat d}, A.PosSemidef → (opM' A).PosSemidef)
    (C : ℕ → BlockMat d) (hCPsd : ∀ t, (C t).PosSemidef)
    (hDuhamel : ∀ t, C t = (opTil H α β)^[t] (C 0) +
      ∑ k ∈ Finset.range t, (opTil H α β)^[t - 1 - k] (opM' (C k))) (T : ℕ) :
    LoewnerLE ((∑ t ∈ Finset.range (T + 1), C t) -
        invOneSubOpTil H α β (opM' (∑ t ∈ Finset.range (T + 1), C t)))
      (∑ t ∈ Finset.range (T + 1), (opTil H α β)^[t] (C 0)) := by
  have hAB := eigen_lt_one_of_step hH hα hβ hL
  have hMSum : ∀ (N : ℕ) (f : ℕ → BlockMat d),
      opM' (∑ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, opM' (f k) := fun N f ↦ by
    induction N with | zero => simp [hM0] | succ N ih => simp [Finset.sum_range_succ, hMAdd, ih]
  have hDouble : ∑ t ∈ Finset.range (T + 1),
        ∑ k ∈ Finset.range t, (opTil H α β)^[t - 1 - k] (opM' (C k)) =
      ∑ k ∈ Finset.range T, ∑ j ∈ Finset.range (T - k), (opTil H α β)^[j] (opM' (C k)) := by
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero, id_eq]
      symm
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Finset.sum_range_one,
        Function.iterate_zero, id_eq]
      rw [show ∑ k ∈ Finset.range n,
            ∑ j ∈ Finset.range (n + 1 - k), (opTil H α β)^[j] (opM' (C k)) =
          (∑ k ∈ Finset.range n,
            ∑ j ∈ Finset.range (n - k), (opTil H α β)^[j] (opM' (C k))) +
          ∑ k ∈ Finset.range n, (opTil H α β)^[n - k] (opM' (C k)) by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkLt := Finset.mem_range.mp hk
        rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ]]
      abel
  have hSumEq : ∑ t ∈ Finset.range (T + 1), C t =
      (∑ t ∈ Finset.range (T + 1), (opTil H α β)^[t] (C 0)) +
        ∑ k ∈ Finset.range T, ∑ j ∈ Finset.range (T - k), (opTil H α β)^[j] (opM' (C k)) := by
    rw [Finset.sum_congr rfl fun t _ ↦ hDuhamel t, Finset.sum_add_distrib, hDouble]
  have hTail : LoewnerLE
      (∑ k ∈ Finset.range T, ∑ j ∈ Finset.range (T - k), (opTil H α β)^[j] (opM' (C k)))
      (invOneSubOpTil H α β (opM' (∑ t ∈ Finset.range (T + 1), C t))) := by
    rw [hMSum, invOneSubOpTil_sum hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2),
      Finset.sum_range_succ]
    have hLeT := sum_loewnerLE_univ_range T _ _ fun k _ ↦
      sum_range_opTil_iterate_le_invOneSubOpTil hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2)
        (hMPsd (hCPsd k)) (T - k)
    have hLast : LoewnerLE 0 (invOneSubOpTil H α β (opM' (C T))) :=
      LoewnerLE.of_posSemidef (invOneSubOpTil_posSemidef hH hα hβ (fun i ↦ (hAB i).1)
        (fun i ↦ (hAB i).2) (hMPsd (hCPsd T)))
    simpa only [add_zero] using hLeT.add hLast
  rw [loewnerLE_iff] at hTail ⊢
  have hDiff : (∑ t ∈ Finset.range (T + 1), (opTil H α β)^[t] (C 0)) -
      ((∑ t ∈ Finset.range (T + 1), C t) -
        invOneSubOpTil H α β (opM' (∑ t ∈ Finset.range (T + 1), C t))) =
      invOneSubOpTil H α β (opM' (∑ t ∈ Finset.range (T + 1), C t)) -
        ∑ k ∈ Finset.range T, ∑ j ∈ Finset.range (T - k), (opTil H α β)^[j] (opM' (C k)) := by
    rw [hSumEq]; abel
  rwa [hDiff]

/-- Abstract contraction step: deducing $\sum_{t=0}^T \langle \Upsilon, C_t \rangle \le
3 \sum_{t=0}^T \langle \Upsilon, \widetilde{\mathcal{T}}^t C_0 \rangle$ from the Duhamel
inequality and the $2/3$ adjoint contraction on $\Upsilon$. -/
private lemma bias_sum_frobInner_le_of_contraction {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1)
    (opM' opM'Adj : BlockMat d → BlockMat d) (hM0 : opM' 0 = 0)
    (hMAdd : ∀ A B, opM' (A + B) = opM' A + opM' B)
    (hMPsd : ∀ {A : BlockMat d}, A.PosSemidef → (opM' A).PosSemidef)
    (hMAdj : ∀ A B, frobInner A (opM' B) = frobInner (opM'Adj A) B)
    (hContr : LoewnerLE (opM'Adj (invOneSubOpTilAdj H α β (upsilonMat H)))
      ((2 / 3 : ℝ) • upsilonMat H))
    (C : ℕ → BlockMat d) (hCPsd : ∀ t, (C t).PosSemidef)
    (hDuhamel : ∀ t, C t = (opTil H α β)^[t] (C 0) +
      ∑ k ∈ Finset.range t, (opTil H α β)^[t - 1 - k] (opM' (C k))) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat H) (C t) ≤
      3 * ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat H) ((opTil H α β)^[t] (C 0)) := by
  have hAB := eigen_lt_one_of_step hH hα hβ hL
  set S : BlockMat d := ∑ t ∈ Finset.range (T + 1), C t
  have hSPsd : S.PosSemidef := by
    change (∑ t ∈ Finset.range (T + 1), C t).PosSemidef
    exact Finset.sum_induction _ (fun M : BlockMat d ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero fun t _ ↦ hCPsd t
  have h13 := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef)
    (opTil_bias_cov_sum_le hH hα hβ hL opM' hM0 hMAdd hMPsd C hCPsd hDuhamel T)
  have hAdj : frobInner (upsilonMat H) (S - invOneSubOpTil H α β (opM' S)) =
      frobInner (upsilonMat H - opM'Adj (invOneSubOpTilAdj H α β (upsilonMat H))) S := by
    rw [frobInner_sub_right, frobInner_sub_left,
      frobInner_invOneSubOpTil hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2),
      hMAdj (invOneSubOpTilAdj H α β (upsilonMat H)) S]
  have hLower : (1 / 3 : ℝ) * frobInner (upsilonMat H) S ≤
      frobInner (upsilonMat H - opM'Adj (invOneSubOpTilAdj H α β (upsilonMat H))) S := by
    have hGap : LoewnerLE ((1 / 3 : ℝ) • upsilonMat H)
        (upsilonMat H - opM'Adj (invOneSubOpTilAdj H α β (upsilonMat H))) := by
      rw [loewnerLE_iff] at hContr ⊢
      have hEq : (upsilonMat H - opM'Adj (invOneSubOpTilAdj H α β (upsilonMat H))) -
          (1 / 3 : ℝ) • upsilonMat H =
          (2 / 3 : ℝ) • upsilonMat H - opM'Adj (invOneSubOpTilAdj H α β (upsilonMat H)) := by
        nth_rw 1 [← one_smul ℝ (upsilonMat H)]; rw [sub_right_comm, ← sub_smul]; norm_num
      rwa [hEq]
    simpa [frobInner_smul_left] using LoewnerLE.frobInner_mono_left hGap hSPsd
  have hSumF : frobInner (upsilonMat H) S =
      ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat H) (C t) := frobInner_sum_right _ _ _
  have hSumR : frobInner (upsilonMat H) (∑ t ∈ Finset.range (T + 1), (opTil H α β)^[t] (C 0)) =
      ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat H) ((opTil H α β)^[t] (C 0)) :=
    frobInner_sum_right _ _ _
  rw [hAdj, hSumR] at h13; rw [hSumF] at hLower; linarith

section SingleBiasLemmas
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω' → Vec d} {a₀ : Ω → Vec d}
  (hIndep : iIndepFun a P) (hIdent : ∀ k, IdentDistrib (a k) a₀ P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
include hIndep hIdent hH hCov hFourth

/-- Single-sample bias-covariance Duhamel inequality. -/
theorem bias_cov_sum_sub_invOneSubOpTil_opM_le {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (x₀ xStar : Vec d) (T : ℕ) :
    let C : ℕ → BlockMat d := fun t ↦ expectMat P (fun ω ↦
      outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
        (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))
    LoewnerLE ((∑ t ∈ Finset.range (T + 1), C t) -
        invOneSubOpTil (covMatrix μ a₀) α β (opM μ a₀ α β (∑ t ∈ Finset.range (T + 1), C t)))
      (∑ t ∈ Finset.range (T + 1), (opTil (covMatrix μ a₀) α β)^[t]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)))) := by
  intro C
  have hC0 : C 0 = outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)) := by
    simp [C, expectMat_const]
  simpa only [hC0] using
    opTil_bias_cov_sum_le hH hα hβ hL (opM μ a₀ α β) (opM_zero μ a₀ α β)
      (opM_add μ α β hCov hFourth) (opM_posSemidef μ α β hCov hFourth) C
      (fun t ↦ posSemidef_expectMat_outerBlock_biasTheta hIndep hIdent hCov hFourth α β x₀ xStar t)
      (fun t ↦ by
        dsimp only [C]
        rw [bias_cov_duhamel_eq hIndep hIdent hCov hFourth α β x₀ xStar t, ← hC0])
      T

/-- Single-sample cumulative bias potential bound:
$\sum_{t=0}^T \langle \Upsilon(\mathbf{H}), \mathbb{E}[\theta_{b,t} \otimes \theta_{b,t}]
\rangle \le \min\left\{\frac{3(T+1)}{\alpha}, \frac{12(T+1)(T+2)}{\beta}\right\}
\|x_0 - x_*\|^2$. -/
theorem sum_frobInner_upsilonMat_bias_cov_le {R κTil α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (x₀ xStar : Vec d) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))) ≤
      min (3 * (T + 1 : ℝ) / α) (12 * (T + 1 : ℝ) * (T + 2 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  have hL := loewnerLE_step_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR
  let C : ℕ → BlockMat d := fun t ↦ expectMat P (fun ω ↦
    outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))
  have hC0 : C 0 = outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)) := by
    simp [C, expectMat_const]
  have hB1 := bias_sum_frobInner_le_of_contraction hH hα hβ hL (opM μ a₀ α β) (opMAdj μ a₀ α β)
    (opM_zero μ a₀ α β) (opM_add μ α β hCov hFourth) (opM_posSemidef μ α β hCov hFourth)
    (frobInner_opM μ α β hCov hFourth)
    (opMAdj_invOneSubOpTilAdj_upsilonMat_le μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK)
    C (fun t ↦ posSemidef_expectMat_outerBlock_biasTheta hIndep hIdent hCov hFourth α β x₀ xStar t)
    (fun t ↦ by
      dsimp only [C]
      rw [bias_cov_duhamel_eq hIndep hIdent hCov hFourth α β x₀ xStar t, ← hC0]) T
  rw [hC0] at hB1
  have hPot := mul_le_mul_of_nonneg_left
    (nesterovPotential_H_sum_general hH hα hβ hL x₀ xStar T) (by norm_num : (0 : ℝ) ≤ 3)
  refine hB1.trans (hPot.trans_eq ?_)
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by norm_num)]
  congr 1; ring_nf

/-- Cumulative bias Jensen bound:
$\langle \Upsilon(\mathbf{H}), \mathbb{E}[\bar{\theta}_{b,T} \otimes \bar{\theta}_{b,T}] \rangle
\le \min\left\{\frac{3(T+1)^2}{\alpha}, \frac{12(T+1)^2(T+2)}{\beta}\right\} \|x_0 - x_*\|^2$.
-/
theorem frobInner_upsilonMat_biasSumTheta_le {R κTil α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (x₀ xStar : Vec d) (T : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)
          (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T))) ≤
      min (3 * (T + 1 : ℝ) ^ 2 / α)
        (12 * (T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  have hI : MatIntegrable P (fun ω ↦ outerBlock (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)
      (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)) :=
    matIntegrable_outerBlock_biasSumTheta hIndep hIdent hCov hFourth α β x₀ xStar T
  have hPt : LoewnerLE (expectMat P (fun ω ↦ outerBlock
        (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)
        (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)))
      ((T + 1 : ℝ) • ∑ t ∈ Finset.range (T + 1), expectMat P (fun ω ↦
        outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))) := by
    have hSumInt : MatIntegrable P (fun ω ↦ (T + 1 : ℝ) • ∑ t ∈ Finset.range (T + 1),
        outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)) :=
      (matIntegrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
        matIntegrable_outerBlock_biasTheta hIndep hIdent hCov hFourth α β x₀ xStar t).smul _
    rw [← expectMat_finsetSum P (Finset.range (T + 1)) _ (fun t _ ↦
        matIntegrable_outerBlock_biasTheta hIndep hIdent hCov hFourth α β x₀ xStar t),
      ← expectMat_smul]
    refine expectMat_loewnerLE P (fun ω ↦ ?_) hI hSumInt
    rw [biasSumTheta_def]
    simpa [Finset.card_range, Nat.cast_add, Nat.cast_one] using
      outerBlock_sum_le_card_mul_sum (Finset.range (T + 1))
        (fun t ↦ biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
  have hF := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef) hPt
  rw [frobInner_smul_right, frobInner_sum_right] at hF
  have hSum := mul_le_mul_of_nonneg_left (sum_frobInner_upsilonMat_bias_cov_le hIndep hIdent hH hCov
    hFourth hFourthM hStat hα hβ hStepR hStepK x₀ xStar T) (by positivity : (0 : ℝ) ≤ (T + 1 : ℝ))
  refine hF.trans (hSum.trans_eq ?_)
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
  congr 1; ring_nf
end SingleBiasLemmas

private lemma mb0_indep {d m : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ}
    (hIndep : iIndepFun (fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω)) P) :
    iIndepFun (a 0) P :=
  (hIndep.precomp (g := fun k : Fin m ↦ (0, k)) fun _ _ h ↦ Prod.mk.inj h |>.2).comp
    (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

private lemma mb0_ident {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω'} {μ : Measure Ω} {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ}
    {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}
    (hIdent : ∀ t k, IdentDistrib (fun ω ↦ (a t k ω, b t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (k : Fin m) : IdentDistrib (a 0 k) a₀ P μ :=
  (hIdent 0 k).comp measurable_fst

section MinibatchBiasLemmas
variable {m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hm : 0 < m)
  {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}
  {xStar : Vec d}
  (hIndep : iIndepFun (fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω)) P)
  (hIdent : ∀ t k, IdentDistrib (fun ω ↦ (a t k ω, b t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
include hm hIndep hIdent hH hCov hFourth hNoiseInt hOpt

/-- Mini-batch bias-covariance Duhamel inequality. -/
theorem minibatch_bias_cov_sum_sub_invOneSubOpTil_opMMinibatch_le {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (x₀ : Vec d) (T : ℕ) :
    let C : ℕ → BlockMat d := fun t ↦ expectMat P (fun ω ↦
      outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
        (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))
    LoewnerLE ((∑ t ∈ Finset.range (T + 1), C t) -
        invOneSubOpTil (covMatrix μ a₀) α β
          (opMMinibatch P (a 0) (covMatrix μ a₀) α β (∑ t ∈ Finset.range (T + 1), C t)))
      (∑ t ∈ Finset.range (T + 1), (opTil (covMatrix μ a₀) α β)^[t]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)))) := by
  intro C
  have hScale : ∀ A, opMMinibatch P (a 0) (covMatrix μ a₀) α β A =
      (1 / (m : ℝ)) • opM μ a₀ α β A :=
    opMMinibatch_eq_smul_opM P μ hm (a 0) a₀ α β (mb0_indep hIndep) (mb0_ident hIdent)
      hCov hFourth
  have hC0 : C 0 = outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)) := by
    simp [C, expectMat_const]
  simpa only [hC0] using
    opTil_bias_cov_sum_le hH hα hβ hL (opMMinibatch P (a 0) (covMatrix μ a₀) α β)
      (by rw [hScale, opM_zero, smul_zero])
      (fun A B ↦ by rw [hScale, hScale, hScale, opM_add μ α β hCov hFourth, smul_add])
      (fun hA ↦ by rw [hScale]; exact (opM_posSemidef μ α β hCov hFourth hA).smul (by positivity))
      C (fun t ↦ posSemidef_expectMat_outerBlock_biasThetaMinibatch hm hIndep hIdent hCov hFourth
          hNoiseInt hOpt α β x₀ t)
      (fun t ↦ by
        dsimp only [C]
        rw [minibatch_bias_cov_duhamel_eq hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ t,
          ← hC0])
      T

/-- Mini-batch cumulative bias potential bound under the repaired step-size condition. -/
theorem sum_frobInner_upsilonMat_minibatch_bias_cov_le {R κTil α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil))
    (x₀ : Vec d) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))) ≤
      min (3 * (T + 1 : ℝ) / α) (12 * (T + 1 : ℝ) * (T + 2 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  let C : ℕ → BlockMat d := fun t ↦ expectMat P (fun ω ↦
    outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))
  have hC0 : C 0 = outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)) := by
    simp [C, expectMat_const]
  have hScale : ∀ A, opMMinibatch P (a 0) (covMatrix μ a₀) α β A =
      (1 / (m : ℝ)) • opM μ a₀ α β A :=
    opMMinibatch_eq_smul_opM P μ hm (a 0) a₀ α β (mb0_indep hIndep) (mb0_ident hIdent)
      hCov hFourth
  have hScaleAdj : ∀ A, opMMinibatchAdj P (a 0) (covMatrix μ a₀) α β A =
      (1 / (m : ℝ)) • opMAdj μ a₀ α β A :=
    opMMinibatchAdj_eq_smul_opMAdj P μ hm (a 0) a₀ α β (mb0_indep hIndep) (mb0_ident hIdent)
      hCov hFourth
  have hContr := (almost_eigen_operators_minibatch P μ hm (a 0) a₀ (mb0_indep hIndep)
    (mb0_ident hIdent) hH hCov hFourth hFourthM hStat hα hβ hL hStepR hStepK).2
  have hB1 := bias_sum_frobInner_le_of_contraction hH hα hβ hL
    (opMMinibatch P (a 0) (covMatrix μ a₀) α β) (opMMinibatchAdj P (a 0) (covMatrix μ a₀) α β)
    (by rw [hScale, opM_zero, smul_zero])
    (fun A B ↦ by rw [hScale, hScale, hScale, opM_add μ α β hCov hFourth, smul_add])
    (fun hA ↦ by rw [hScale]; exact (opM_posSemidef μ α β hCov hFourth hA).smul (by positivity))
    (fun A B ↦ by
      rw [hScale, hScaleAdj, frobInner_smul_right, frobInner_smul_left,
        frobInner_opM μ α β hCov hFourth])
    hContr C
    (fun t ↦ posSemidef_expectMat_outerBlock_biasThetaMinibatch hm hIndep hIdent hCov hFourth
      hNoiseInt hOpt α β x₀ t)
    (fun t ↦ by
      dsimp only [C]
      rw [minibatch_bias_cov_duhamel_eq hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ t,
        ← hC0]) T
  rw [hC0] at hB1
  have hPot := mul_le_mul_of_nonneg_left
    (nesterovPotential_H_sum_general hH hα hβ hL x₀ xStar T) (by norm_num : (0 : ℝ) ≤ 3)
  refine hB1.trans (hPot.trans_eq ?_)
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by norm_num)]
  congr 1; ring_nf

/-- Mini-batch cumulative bias Jensen bound under the repaired step-size condition. -/
theorem frobInner_upsilonMat_biasSumThetaMinibatch_le {R κTil α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil))
    (x₀ : Vec d) (T : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)
          (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T))) ≤
      min (3 * (T + 1 : ℝ) ^ 2 / α)
        (12 * (T + 1 : ℝ) ^ 2 * (T + 2 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  have hI := matIntegrable_outerBlock_biasSumThetaMinibatch hm hIndep hIdent hCov hFourth
    hNoiseInt hOpt α β x₀ T
  have hPt : LoewnerLE (expectMat P (fun ω ↦ outerBlock
        (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)
        (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)))
      ((T + 1 : ℝ) • ∑ t ∈ Finset.range (T + 1), expectMat P (fun ω ↦
        outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))) := by
    have hSumInt : MatIntegrable P (fun ω ↦ (T + 1 : ℝ) • ∑ t ∈ Finset.range (T + 1),
        outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)) :=
      (matIntegrable_finsetSum (Finset.range (T + 1)) fun t _ ↦
        matIntegrable_outerBlock_biasThetaMinibatch hm hIndep hIdent hCov hFourth hNoiseInt hOpt
          α β x₀ t).smul _
    rw [← expectMat_finsetSum P (Finset.range (T + 1)) _ (fun t _ ↦
        matIntegrable_outerBlock_biasThetaMinibatch hm hIndep hIdent hCov hFourth hNoiseInt hOpt
          α β x₀ t), ← expectMat_smul]
    refine expectMat_loewnerLE P (fun ω ↦ ?_) hI hSumInt
    rw [biasSumThetaMinibatch_def]
    simpa [Finset.card_range, Nat.cast_add, Nat.cast_one] using
      outerBlock_sum_le_card_mul_sum (Finset.range (T + 1))
        (fun t ↦ biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
  have hF := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef) hPt
  rw [frobInner_smul_right, frobInner_sum_right] at hF
  have hSum := mul_le_mul_of_nonneg_left (sum_frobInner_upsilonMat_minibatch_bias_cov_le hm hIndep
    hIdent hH hCov hFourth hNoiseInt hOpt hFourthM hStat hα hβ hL hStepR hStepK x₀ T)
    (by positivity : (0 : ℝ) ≤ (T + 1 : ℝ))
  refine hF.trans (hSum.trans_eq ?_)
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
  congr 1; ring_nf
end MinibatchBiasLemmas
end BiasLemmas

/-! ### Last-Iterate Volterra Recursion & Bias Bound (Lemmas 21 & 22) -/

section LastIterateBias

/-- Discrete Volterra kernel $g_{\mathbf{H}}(t) = \kappa \langle \Upsilon(\mathbf{H}),
\widetilde{\mathcal{T}}^t \circ \Xi(\alpha, \beta, \mathbf{H}) \rangle$. -/
@[expose] def volterraKernel (H : Mat d) (κ α β : ℝ) (t : ℕ) : ℝ :=
  κ * frobInner (upsilonMat H) ((opTil H α β)^[t] (xiMat α β H))

theorem volterraKernel_def (H : Mat d) (κ α β : ℝ) (t : ℕ) :
    volterraKernel H κ α β t = κ * frobInner (upsilonMat H) ((opTil H α β)^[t] (xiMat α β H)) := rfl

section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω' → Vec d} {a₀ : Ω → Vec d}
  (hIndep : iIndepFun a P) (hIdent : ∀ k, IdentDistrib (a k) a₀ P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
include hIndep hIdent hH hCov hFourth

/-- Discrete Volterra inequality for the bias excess risk of the last iterate. -/
theorem final_iterate_volterra_bias {κ α β : ℝ} (hKurt : HasUniformKurtosis μ a₀ κ)
    (hα : 0 < α) (hαβ : α ≤ β) (hL : LoewnerLE (β • covMatrix μ a₀) 1) (x₀ xStar : Vec d)
    (t : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))) ≤
      min (1 / α) (8 * (t + 1 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range t, volterraKernel (covMatrix μ a₀) κ α β (t - 1 - k) *
          frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
            outerBlock (biasTheta α β (fun j ↦ a j ω) x₀ xStar k)
              (biasTheta α β (fun j ↦ a j ω) x₀ xStar k))) := by
  let H := covMatrix μ a₀
  let C : ℕ → BlockMat d := fun s ↦ expectMat P (fun ω ↦
    outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar s)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar s))
  have hCPsd : ∀ s, (C s).PosSemidef := fun s ↦
    posSemidef_expectMat_outerBlock_biasTheta hIndep hIdent hCov hFourth α β x₀ xStar s
  have hTerm : ∀ k ∈ Finset.range t,
      LoewnerLE ((opTil H α β)^[t - 1 - k] (opM μ a₀ α β (C k)))
        ((opTil H α β)^[t - 1 - k] ((κ * frobInner (upsilonMat H) (C k)) • xiMat α β H)) :=
    fun k _ ↦ opTil_iterate_mono H α β (t - 1 - k)
      (opM_kurtosis_bound μ a₀ α β κ (hCPsd k) hCov hFourth hKurt)
  have hDuh : C t = (opTil H α β)^[t]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar))) +
      ∑ k ∈ Finset.range t, (opTil H α β)^[t - 1 - k] (opM μ a₀ α β (C k)) :=
    bias_cov_duhamel_eq hIndep hIdent hCov hFourth α β x₀ xStar t
  have hMat : LoewnerLE (C t)
      ((opTil H α β)^[t] (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar))) +
        ∑ k ∈ Finset.range t,
          (κ * frobInner (upsilonMat H) (C k)) • ((opTil H α β)^[t - 1 - k] (xiMat α β H))) := by
    rw [hDuh, show ∑ k ∈ Finset.range t,
          (κ * frobInner (upsilonMat H) (C k)) • ((opTil H α β)^[t - 1 - k] (xiMat α β H)) =
        ∑ k ∈ Finset.range t, (opTil H α β)^[t - 1 - k]
          ((κ * frobInner (upsilonMat H) (C k)) • xiMat α β H) from
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [opTil_iterate_eq, Matrix.mul_smul, Matrix.smul_mul]]
    exact LoewnerLE.rfl.add (sum_loewnerLE_univ_range t _ _ hTerm)
  have hFrob := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef) hMat
  rw [frobInner_add_right, frobInner_sum_right] at hFrob
  have hPot := nesterovPotential_H hH hα hαβ hL x₀ xStar t
  refine hFrob.trans (add_le_add hPot (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)))
  rw [frobInner_smul_right, volterraKernel_def]; ring

/-- Strong-induction bound on the last-iterate bias covariance under `HasUniformKurtosis`. -/
theorem frobInner_upsilonMat_biasTheta_le {κ α β : ℝ} (hKurt : HasUniformKurtosis μ a₀ κ)
    (hα : 0 < α) (hβ : 0 < β) (hStepTrace : κ * (α + 2 * β) * (covMatrix μ a₀).trace ≤ 1)
    (hStepDim : α ≤ β / (2 * κ * (d : ℝ))) (x₀ xStar : Vec d) (t : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))) ≤
      min (3 / α) (24 * (t + 1 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 := by
  have hd : 0 < d := by
    by_contra hd0
    have hdZ : d = 0 := Nat.eq_zero_of_not_pos hd0
    simp [hdZ] at hStepDim; linarith
  have hTrPos : 0 < (covMatrix μ a₀).trace := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_pos (fun i _ ↦ posDef_eigenvalues_pos hH i)
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hK1 : 1 ≤ κ := one_le_kurtosis_of_hasUniformKurtosis hCov hFourth hKurt hTrPos
  have hKpos : 0 < κ := by linarith
  have hFourthM := hasFourthMoment_of_hasUniformKurtosis μ a₀ κ hKurt hKpos.le hH.posSemidef
  have hStepR : (α + 2 * β) * (Real.sqrt (κ * (covMatrix μ a₀).trace)) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (mul_nonneg hKpos.le hTrPos.le)]; linarith
  have hL := loewnerLE_step_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR
  have hBL : LoewnerLE (β • covMatrix μ a₀) 1 := by
    have hDiff : LoewnerLE (β • covMatrix μ a₀) ((α + 2 * β) • covMatrix μ a₀) := by
      rw [loewnerLE_iff, ← sub_smul]
      exact hH.posSemidef.smul (by linarith)
    exact hDiff.trans hL
  have hKd : 1 ≤ κ * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hαβ : α ≤ β := by
    have : β / (2 * κ * (d : ℝ)) ≤ β / 2 :=
      div_le_div_of_nonneg_left hβ.le (by norm_num) (by linarith)
    linarith
  have hAB := eigen_lt_one_of_step hH hα hβ hL
  let Cval : ℕ → ℝ := fun s ↦ frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
    outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar s)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar s)))
  have hKerNonneg : ∀ s, 0 ≤ volterraKernel (covMatrix μ a₀) κ α β s := fun s ↦ by
    rw [volterraKernel_def]
    refine mul_nonneg hKpos.le (frobInner_nonneg_of_posSemidef
      (posSemidef_upsilonMat hH.posSemidef) ?_)
    rw [opTil_iterate_eq, ← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_xiMat α β hH.posSemidef).mul_mul_conjTranspose_same
      (meanA α β (covMatrix μ a₀) ^ s)
  have hKerSum : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      volterraKernel (covMatrix μ a₀) κ α β (n - 1 - k) ≤ 2 / 3 := fun n ↦ by
    have hRev : ∑ k ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β (n - 1 - k) =
        ∑ j ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β j :=
      Finset.sum_range_reflect (volterraKernel (covMatrix μ a₀) κ α β) n
    rw [hRev]
    have hMat := sum_range_opTil_iterate_le_invOneSubOpTil hH hα hβ (fun i ↦ (hAB i).1)
      (fun i ↦ (hAB i).2) (posSemidef_xiMat α β hH.posSemidef) n
    have hFr := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef) hMat
    rw [frobInner_sum_right] at hFr
    have hInv := frobInner_upsilonMat_invOneSubOpTil_xiMat_le hH hα hβ hL
    have h2K : 2 * κ * α * (d : ℝ) ≤ β := by
      have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * κ * (d : ℝ))).mp hStepDim
      linarith
    have h2Kd : κ * (2 * α * (d : ℝ) / β) ≤ 1 := by
      rw [show κ * (2 * α * (d : ℝ) / β) = (2 * κ * α * (d : ℝ)) / β by ring]
      exact (div_le_one hβ).mpr h2K
    have hB : κ * ((1 / 3 : ℝ) * ((α + 2 * β) * (covMatrix μ a₀).trace +
        2 * α * (d : ℝ) / β)) ≤ 2 / 3 := by
      rw [show κ * ((1 / 3 : ℝ) * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β)) =
          (1 / 3 : ℝ) * (κ * (α + 2 * β) * (covMatrix μ a₀).trace +
            κ * (2 * α * (d : ℝ) / β)) by ring]
      linarith
    calc ∑ j ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β j
        = κ * ∑ j ∈ Finset.range n, frobInner (upsilonMat (covMatrix μ a₀))
            ((opTil (covMatrix μ a₀) α β)^[j] (xiMat α β (covMatrix μ a₀))) := by
          simp_rw [volterraKernel_def, ← Finset.mul_sum]
      _ ≤ κ * ((1 / 3 : ℝ) * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β)) :=
          mul_le_mul_of_nonneg_left (hFr.trans hInv) hKpos.le
      _ ≤ 2 / 3 := hB
  refine Nat.strongRecOn
    (motive := fun s ↦ Cval s ≤ min (3 / α) (24 * (s + 1 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2)
    t fun n ih ↦ ?_
  set B : ℝ := min (3 / α) (24 * (n + 1 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2
  have hIH : ∀ k ∈ Finset.range n, Cval k ≤ B := fun k hk ↦ by
    have hkLt := Finset.mem_range.mp hk
    have hMono : min (3 / α) (24 * (k + 1 : ℝ) / β) ≤ min (3 / α) (24 * (n + 1 : ℝ) / β) :=
      min_le_min le_rfl (div_le_div_of_nonneg_right
        (by nlinarith [show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast hkLt.le]) hβ.le)
    exact (ih k hkLt).trans (mul_le_mul_of_nonneg_right hMono (sq_nonneg _))
  have hV := final_iterate_volterra_bias hIndep hIdent hH hCov hFourth hKurt hα hαβ hBL
    x₀ xStar n
  have hSumLe : ∑ k ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β (n - 1 - k) * Cval k ≤
      (2 / 3 : ℝ) * B := by
    calc ∑ k ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β (n - 1 - k) * Cval k
        ≤ ∑ k ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β (n - 1 - k) * B :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hIH k hk) (hKerNonneg _)
      _ = (∑ k ∈ Finset.range n, volterraKernel (covMatrix μ a₀) κ α β (n - 1 - k)) * B := by
          rw [Finset.sum_mul]
      _ ≤ (2 / 3 : ℝ) * B := mul_le_mul_of_nonneg_right (hKerSum n) (mul_nonneg
          (le_min (by positivity) (by positivity)) (sq_nonneg _))
  have hHead : min (1 / α) (8 * (n + 1 : ℝ) / β) * ‖x₀ - xStar‖ ^ 2 = (1 / 3 : ℝ) * B := by
    dsimp only [B]; rw [← mul_assoc, mul_min_of_nonneg _ _ (by norm_num)]
    congr 1; congr 1 <;> ring
  linarith [hV, hSumLe, hHead]
end
end LastIterateBias

/-! ### Variance Covariance Bounds (Lemmas 25 & 26) -/

section VarianceLemmas

/-- Shared cumulative variance bound for both single-sample and mini-batch AcSGD. -/
private lemma var_sum_frobInner_upsilonMat_le_of_bounds {H : Mat d} (hH : H.PosDef) {α β cσ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (hcσ : 0 ≤ cσ)
    (opM' : BlockMat d → BlockMat d)
    (hMSmul : ∀ (c : ℝ) A, opM' (c • A) = c • opM' A)
    (hMMono : ∀ {A B : BlockMat d}, LoewnerLE A B → LoewnerLE (opM' A) (opM' B))
    (hMContr : LoewnerLE (opM' (invOneSubOpTil H α β (xiMat α β H))) ((2 / 3 : ℝ) • xiMat α β H))
    (V covSum : ℕ → BlockMat d) (E : ℕ → BlockMat d)
    (hSumEq : ∀ T, covSum T = ∑ i ∈ Finset.range T,
      (∑ j ∈ Finset.range (T - i), meanA α β H ^ j) * (opM' (V i) + E i) *
      (∑ j ∈ Finset.range (T - i), meanA α β H ^ j)ᵀ)
    (hVBound : ∀ i, LoewnerLE (V i)
      (((i : ℝ) ^ 2 * cσ) • ((3 : ℝ) • invOneSubOpTil H α β (xiMat α β H))))
    (hEBound : ∀ i, LoewnerLE (E i) (((i + 1 : ℝ) ^ 2 * cσ) • xiMat α β H)) (T : ℕ) :
    frobInner (upsilonMat H) (covSum T) ≤ 18 * cσ * (d : ℝ) * (T : ℝ) ^ 3 := by
  have hUpsPsd := posSemidef_upsilonMat hH.posSemidef
  have hXiPsd := posSemidef_xiMat α β hH.posSemidef
  have hTermLe : ∀ i ∈ Finset.range T,
      LoewnerLE (opM' (V i) + E i) ((3 * cσ * (T : ℝ) ^ 2) • xiMat α β H) := fun i hi ↦ by
    have hiLt : i < T := Finset.mem_range.mp hi
    have hiLeT : (i : ℝ) ≤ (T : ℝ) := by exact_mod_cast hiLt.le
    have hi1LeT : (i + 1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hiLt
    have hV1 : LoewnerLE (opM' (V i))
        ((3 * (i : ℝ) ^ 2 * cσ) • opM' (invOneSubOpTil H α β (xiMat α β H))) := by
      have hM := hMMono (hVBound i)
      rw [hMSmul, hMSmul, smul_smul, show (i : ℝ) ^ 2 * cσ * 3 = 3 * (i : ℝ) ^ 2 * cσ by ring]
        at hM
      exact hM
    have hMV : LoewnerLE (opM' (V i)) ((2 * (i : ℝ) ^ 2 * cσ) • xiMat α β H) := by
      have hM2 := hMContr.smul_of_nonneg (show 0 ≤ 3 * (i : ℝ) ^ 2 * cσ by positivity)
      rw [smul_smul, show 3 * (i : ℝ) ^ 2 * cσ * (2 / 3 : ℝ) = 2 * (i : ℝ) ^ 2 * cσ by ring]
        at hM2
      exact hV1.trans hM2
    refine (hMV.add (hEBound i)).trans ?_
    rw [← add_smul, loewnerLE_iff, ← sub_smul]
    refine hXiPsd.smul (sub_nonneg.mpr ?_)
    have hSq : 2 * (i : ℝ) ^ 2 + (i + 1 : ℝ) ^ 2 ≤ 3 * (T : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hSq hcσ]
  have hPowSq : ∀ k : ℕ, LoewnerLE
      ((1 - meanA α β H ^ k) * xiMat α β H * (1 - meanA α β H ^ k)ᵀ)
      ((2 : ℝ) • xiMat α β H + (2 : ℝ) • (opTil H α β)^[k] (xiMat α β H)) := fun k ↦ by
    have hNonneg : ((1 + meanA α β H ^ k) * xiMat α β H * (1 + meanA α β H ^ k)ᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hXiPsd.mul_mul_conjTranspose_same (1 + meanA α β H ^ k)
    rw [loewnerLE_iff, opTil_iterate_eq]
    have hId : (2 : ℝ) • xiMat α β H + (2 : ℝ) • (meanA α β H ^ k * xiMat α β H *
          (meanA α β H ^ k)ᵀ) -
        (1 - meanA α β H ^ k) * xiMat α β H * (1 - meanA α β H ^ k)ᵀ =
        (1 + meanA α β H ^ k) * xiMat α β H * (1 + meanA α β H ^ k)ᵀ := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, two_smul]; abel
    rwa [hId]
  have hSumMat : LoewnerLE (covSum T)
      ((3 * cσ * (T : ℝ) ^ 2) • ∑ i ∈ Finset.range T,
        (oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i))) * xiMat α β H *
        (oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i)))ᵀ) := by
    rw [hSumEq T, Finset.smul_sum]
    refine sum_loewnerLE_univ_range T _ _ fun i hi ↦ ?_
    rw [sum_range_meanA_pow β hα.ne' hH (T - i), ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact LoewnerLE.conj_mul_transpose (hTermLe i hi) _
  have hF := LoewnerLE.frobInner_mono_right hUpsPsd hSumMat
  rw [frobInner_smul_right, frobInner_sum_right] at hF
  have hEach : ∀ i ∈ Finset.range T,
      frobInner (upsilonMat H) ((oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i))) *
        xiMat α β H * (oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i)))ᵀ) ≤ 6 * (d : ℝ) := by
    intro i _
    rw [show (oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i))) * xiMat α β H *
          (oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i)))ᵀ =
        oneSubMeanAInv α β H * ((1 - meanA α β H ^ (T - i)) * xiMat α β H *
          (1 - meanA α β H ^ (T - i))ᵀ) * (oneSubMeanAInv α β H)ᵀ by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc],
      frobInner_conj_eq, oneSubMeanAInv_transpose_mul_upsilonMat_mul α β hH]
    have hM := LoewnerLE.frobInner_mono_right (posSemidef_invAlpha2HInv α hH.posSemidef)
      (hPowSq (T - i))
    rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right,
      frobInner_invAlpha2HInv_xiMat β hα.ne' hH] at hM
    linarith [nesterovPotential_H_inverse_general hH hα hβ hL (T - i)]
  have hSumLe : ∑ i ∈ Finset.range T,
      frobInner (upsilonMat H) ((oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i))) *
        xiMat α β H * (oneSubMeanAInv α β H * (1 - meanA α β H ^ (T - i)))ᵀ) ≤
      (T : ℝ) * (6 * (d : ℝ)) := by
    calc ∑ i ∈ Finset.range T, _ ≤ ∑ _ ∈ Finset.range T, (6 * (d : ℝ)) :=
          Finset.sum_le_sum hEach
      _ = (T : ℝ) * (6 * (d : ℝ)) := by simp [mul_comm]
  have hScale : 0 ≤ 3 * cσ * (T : ℝ) ^ 2 := by positivity
  calc frobInner (upsilonMat H) (covSum T)
      ≤ (3 * cσ * (T : ℝ) ^ 2) * ((T : ℝ) * (6 * (d : ℝ))) :=
        hF.trans (mul_le_mul_of_nonneg_left hSumLe hScale)
    _ = 18 * cσ * (d : ℝ) * (T : ℝ) ^ 3 := by ring

section SingleVarianceLemmas
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω' → Vec d} {b : ℕ → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
  (hIndep : iIndepFun (fun k ω ↦ (a k ω, b k ω)) P)
  (hIdent : ∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
include hIndep hIdent hH hCov hFourth hNoiseInt hOpt

/-- Single-sample last-iterate variance operator bound:
$\mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}] \preccurlyeq
t^2 \sigma^2 (I - \mathcal{T})^{-1} \circ \Xi$. -/
theorem var_cov_le_invOneSubOpT {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦
        outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
          (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)))
      (((t : ℝ) ^ 2 * σ ^ 2) • invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀))) :=
  (var_cov_le_sum_opT_iterate_xiMat hIndep hIdent hCov hFourth hNoiseInt hNoise hOpt α β t).trans
    ((sum_range_opT_iterate_xiMat_le μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK t
      ).smul_of_nonneg (by positivity))

/-- Single-sample closed-form last-iterate variance matrix bound:
$\mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}] \preccurlyeq t^2 \sigma^2 \mathrm{xiInvBound}$. -/
theorem var_cov_le_xiInvBound {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦
        outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
          (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)))
      (((t : ℝ) ^ 2 * σ ^ 2) • xiInvBound (covMatrix μ a₀) α β) :=
  (var_cov_le_invOneSubOpT hIndep hIdent hH hCov hFourth hNoiseInt hOpt hFourthM hNoise hStat
    hα hβ hStepR hStepK t).trans
    ((invOneSubOpT_xiMat_le_xiInvBound μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK
      ).smul_of_nonneg (by positivity))

/-- Single-sample scalar last-iterate variance risk bound:
$\langle \Upsilon(\mathbf{H}), \mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}] \rangle \le
2 t^2 \sigma^2 \left((\alpha + 2\beta)\mathrm{Tr}(\mathbf{H}) + \frac{2\alpha d}{\beta}\right)$.
-/
theorem frobInner_upsilonMat_varTheta_le {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (t : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
          (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t))) ≤
      2 * (t : ℝ) ^ 2 * σ ^ 2 * ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) := by
  have h1 := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef)
    (var_cov_le_xiInvBound hIndep hIdent hH hCov hFourth hNoiseInt hOpt hFourthM hNoise hStat
      hα hβ hStepR hStepK t)
  rw [frobInner_smul_right, frobInner_upsilonMat_xiInvBound hH α hβ.ne'] at h1
  have hS : 0 ≤ (t : ℝ) ^ 2 * σ ^ 2 *
      ((α + 2 * β) * (covMatrix μ a₀).trace + 2 * α * (d : ℝ) / β) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) hH.posSemidef.trace_nonneg)
      (by positivity))
  linarith

/-- Single-sample cumulative averaged-iterate variance bound:
$\langle \Upsilon(\mathbf{H}), \mathbb{E}[\bar{\theta}_{v,T} \otimes \bar{\theta}_{v,T}] \rangle
\le 18 \sigma^2 d T^3$. -/
theorem frobInner_upsilonMat_varSumTheta_le {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) (T : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
        outerBlock (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)
          (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T))) ≤
      18 * σ ^ 2 * (d : ℝ) * (T : ℝ) ^ 3 := by
  have hL := loewnerLE_step_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR
  refine var_sum_frobInner_upsilonMat_le_of_bounds hH hα hβ hL (sq_nonneg σ)
    (opM μ a₀ α β) (opM_smul μ a₀ α β)
    (opM_mono μ α β hCov hFourth)
    (opM_invOneSubOpTil_xiMat_le μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK)
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar s)
      (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar s)))
    (fun s ↦ expectMat P (fun ω ↦ outerBlock
      (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar s)
      (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar s)))
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a s ω) (b s ω) s)
      (randEps α β xStar (a s ω) (b s ω) s)))
    (var_sum_cov_eq hIndep hIdent hCov hFourth hNoiseInt hOpt α β)
    (fun i ↦ (var_cov_le_invOneSubOpT hIndep hIdent hH hCov hFourth hNoiseInt hOpt hFourthM
      hNoise hStat hα hβ hStepR hStepK i).trans
      ((invOneSubOpT_xiMat_le_three_mul μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK
        ).smul_of_nonneg (by positivity)))
    (fun i ↦ expectMat_randEps_outerBlock_le (fun k ↦ hIdent k) hNoiseInt hNoise α β i) T
end SingleVarianceLemmas

section MinibatchVarianceLemmas
variable {m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hm : 0 < m)
  {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}
  {xStar : Vec d}
  (hIndep : iIndepFun (fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω)) P)
  (hIdent : ∀ t k, IdentDistrib (fun ω ↦ (a t k ω, b t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
include hm hIndep hIdent hH hCov hFourth hNoiseInt hOpt

/-- Mini-batch last-iterate variance operator bound:
$\mathbb{E}[\theta_{v,t}^{mb} \otimes \theta_{v,t}^{mb}] \preccurlyeq
\frac{t^2 \sigma^2}{m} (I - \mathcal{T}_{mb})^{-1} \circ \Xi$. -/
theorem minibatch_var_cov_le_invOneSubOpTMinibatch {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil)) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦ outerBlock
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)))
      (((t : ℝ) ^ 2 * σ ^ 2 / (m : ℝ)) •
        invOneSubOpTMinibatch P (a 0) α β (xiMat α β (covMatrix μ a₀))) := by
  have hSum := (invOneSubOpTMinibatch_xiMat_bounds P μ hm (a 0) a₀ (mb0_indep hIndep)
    (mb0_ident hIdent) hH hCov hFourth hFourthM hStat hα hβ hL hStepR hStepK).1
  have hPart : LoewnerLE
      (∑ k ∈ Finset.range t, (opTMinibatch P (a 0) α β)^[k] (xiMat α β (covMatrix μ a₀)))
      (invOneSubOpTMinibatch P (a 0) α β (xiMat α β (covMatrix μ a₀))) := by
    rw [invOneSubOpTMinibatch_def]
    refine sum_range_loewnerLE_tsum hSum (fun k ↦ ?_) t
    induction k with
    | zero => exact posSemidef_xiMat α β hH.posSemidef
    | succ k ih =>
      rw [Function.iterate_succ_apply', opTMinibatch_eq_opTil_add_opMMinibatch P μ hm (a 0) a₀
          α β (mb0_ident hIdent) hCov hFourth,
        opMMinibatch_eq_smul_opM P μ hm (a 0) a₀ α β (mb0_indep hIndep) (mb0_ident hIdent)
          hCov hFourth]
      exact (opTil_posSemidef _ _ _ ih).add ((opM_posSemidef μ α β hCov hFourth ih).smul
        (by positivity))
  exact (minibatch_var_cov_le_sum_opTMinibatch_iterate_xiMat hm hIndep hIdent hCov hFourth
    hNoiseInt hNoise hOpt α β t).trans (hPart.smul_of_nonneg (by positivity))

/-- Mini-batch closed-form last-iterate variance matrix bound:
$\mathbb{E}[\theta_{v,t}^{mb} \otimes \theta_{v,t}^{mb}] \preccurlyeq
\frac{t^2 \sigma^2}{m} \mathrm{xiInvBound}$. -/
theorem minibatch_var_cov_le_xiInvBound {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil)) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦ outerBlock
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)))
      (((t : ℝ) ^ 2 * σ ^ 2 / (m : ℝ)) • xiInvBound (covMatrix μ a₀) α β) :=
  (minibatch_var_cov_le_invOneSubOpTMinibatch hm hIndep hIdent hH hCov hFourth hNoiseInt
    hOpt hFourthM hNoise hStat hα hβ hL hStepR hStepK t).trans
    ((invOneSubOpTMinibatch_xiMat_bounds P μ hm (a 0) a₀ (mb0_indep hIndep) (mb0_ident hIdent)
      hH hCov hFourth hFourthM hStat hα hβ hL hStepR hStepK).2.2.2.smul_of_nonneg
      (by positivity))

/-- Mini-batch cumulative averaged-iterate variance bound:
$\langle \Upsilon(\mathbf{H}), \mathbb{E}[\bar{\theta}_{v,T}^{mb} \otimes \bar{\theta}_{v,T}^{mb}]
\rangle \le 18 \frac{\sigma^2}{m} d T^3$. -/
theorem frobInner_upsilonMat_varSumThetaMinibatch_le {R κTil σ α β : ℝ}
    (hFourthM : HasFourthMoment μ a₀ R) (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil)) (T : ℕ) :
    frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦ outerBlock
        (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)
        (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T))) ≤
      18 * (σ ^ 2 / (m : ℝ)) * (d : ℝ) * (T : ℝ) ^ 3 := by
  have hScale : ∀ A, opMMinibatch P (a 0) (covMatrix μ a₀) α β A =
      (1 / (m : ℝ)) • opM μ a₀ α β A :=
    opMMinibatch_eq_smul_opM P μ hm (a 0) a₀ α β (mb0_indep hIndep) (mb0_ident hIdent)
      hCov hFourth
  have hB3 := (invOneSubOpTMinibatch_xiMat_bounds P μ hm (a 0) a₀ (mb0_indep hIndep)
    (mb0_ident hIdent) hH hCov hFourth hFourthM hStat hα hβ hL hStepR hStepK).2.2.1
  have hContr := (almost_eigen_operators_minibatch P μ hm (a 0) a₀ (mb0_indep hIndep)
    (mb0_ident hIdent) hH hCov hFourth hFourthM hStat hα hβ hL hStepR hStepK).1
  refine var_sum_frobInner_upsilonMat_le_of_bounds hH hα hβ hL (by positivity)
    (opMMinibatch P (a 0) (covMatrix μ a₀) α β)
    (fun c A ↦ by rw [hScale, hScale, opM_smul, smul_comm])
    (fun {A B} hAB ↦ by
      rw [hScale, hScale]
      exact (opM_mono μ α β hCov hFourth hAB).smul_of_nonneg
        (one_div_nonneg.mpr (Nat.cast_nonneg m)))
    hContr
    (fun s ↦ expectMat P (fun ω ↦ outerBlock
      (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)
      (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)))
    (fun s ↦ expectMat P (fun ω ↦ outerBlock
      (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)
      (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)))
    (fun s ↦ expectMat P (fun ω ↦ outerBlock
      (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)
      (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)))
    (minibatch_var_sum_cov_eq hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β)
    (fun i ↦ by
      rw [show (i : ℝ) ^ 2 * (σ ^ 2 / (m : ℝ)) = (i : ℝ) ^ 2 * σ ^ 2 / (m : ℝ) by ring]
      exact (minibatch_var_cov_le_invOneSubOpTMinibatch hm hIndep hIdent hH hCov hFourth
        hNoiseInt hOpt hFourthM hNoise hStat hα hβ hL hStepR hStepK i).trans
        (hB3.smul_of_nonneg (by positivity)))
    (fun i ↦ by
      rw [show (i + 1 : ℝ) ^ 2 * (σ ^ 2 / (m : ℝ)) = (i + 1 : ℝ) ^ 2 * σ ^ 2 / (m : ℝ) by ring]
      exact expectMat_randEpsMinibatch_outerBlock_le hm hIndep hIdent hCov hFourth hNoiseInt
        hNoise hOpt α β i)
    T
end MinibatchVarianceLemmas
end VarianceLemmas

end Papers.arxiv_2203_01744

end
