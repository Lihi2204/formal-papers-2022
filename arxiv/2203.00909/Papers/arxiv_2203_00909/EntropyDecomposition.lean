module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00909.ConditionalEntropy3D

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Exact Differential Entropy Decomposition and Measure-Theoretic Equivalence (Eqs. (5)–(6))

This module bridges the canonical measure-theoretic mutual information `splittingMutualInfoBits`
defined via `InformationTheory.mutualInfoRV` on `channelProbSpace` with the exact integral mutual
information `exactSplittingMutualInfo` (Equations (5)–(6)) and establishes the exact finite-SNR
differential entropy decompositions in Section III of Yanyan Wang, Wanchun Liu, and Xiangyun Zhou,
*"Splitting Receiver with Joint Envelope and Coherent Detection"* (`arXiv:2203.00909v1`),
building on `Papers.arxiv_2203_00909.ConditionalEntropy3D`:

1. **Exact Unconditional Output Entropy Decomposition**:
   - `jointOutputPDF_eq_mul_envCondDensity1D`: exact factorization of `jointOutputPDF` into the
     marginal complex Gaussian density $\mathcal{CN}(0, v_{Y_1})$ on $\tilde{Y}_1$ and the shifted
     1D conditional envelope density `envCondDensity1D`.
   - `outputDiffEntropyBits_eq_add_integral_envCondEntropy1D`: exact decomposition of
     $\mathcal{H}(\tilde{Y}_1, Y_2)$ into $\ln(\pi e v_{Y_1})$ plus the standard normal
     expectation of `envCondEntropy1D`.
2. **Measure-Theoretic Mutual Information Equivalence (Equations (5)–(6))**:
   - `map_txInput_equivOutputRV_eq_withDensity` and `map_equivOutputRV_eq_withDensity`: explicit
     Lebesgue density representations for the joint law of $(\tilde{X}, \tilde{Y}_1, Y_2)$ and the
     marginal law of $(\tilde{Y}_1, Y_2)$.
   - `splittingMutualInfoBits_eq_exactSplittingMutualInfo` and
     `splittingMutualInfoBits_eq_entropy_decomposition`: exact equality of `splittingMutualInfoBits`
     and `exactSplittingMutualInfo` and the resulting finite-SNR entropy decomposition under
     standard Lean axioms.
-/

public section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Exact Unconditional Output Entropy Decomposition -/


/-- **Exact factorization of `jointOutputPDF`**:
$f_{\tilde{Y}_1, Y_2}(y_1, y_2) = f_{\mathcal{CN}(0, v_{Y_1})}(y_1)\,
\mathrm{envCondDensity1D}\bigl(\rho, v_{\mathrm{post}}, \sigma_{\mathrm{rec}}^2,
\frac{\sqrt{\rho}\,v_V}{v_{Y_1}}\|y_1\|,\,
y_2 - \sqrt{1 - \rho}\,\frac{\sqrt{\rho}\,v_V}{v_{Y_1}}\|y_1\|\bigr)$. -/
theorem jointOutputPDF_eq_mul_envCondDensity1D
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (y₁ : ℂ) (y₂ : ℝ) :
    let vV := P * ‖h‖ ^ 2 + σ_A_sq
    let vY₁ := ρ * vV + σ_cov_sq
    let vPost := vV * σ_cov_sq / vY₁
    jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ =
      complexGaussianPDF 0 vY₁ y₁ *
        envCondDensity1D ρ vPost σ_rec_sq (Real.sqrt ρ * vV / vY₁ * ‖y₁‖)
          (y₂ - Real.sqrt (1 - ρ) * (Real.sqrt ρ * vV / vY₁ * ‖y₁‖)) := by
  intro vV vY₁ vPost
  have hvV : 0 < vV := by positivity
  have hvY₁ : 0 < vY₁ := by dsimp only [vY₁]; nlinarith [hρ.1]
  have hvPost : 0 < vPost := by positivity
  let a₀ := Real.sqrt P * ‖h‖
  have ha₀_sq : a₀ ^ 2 = P * ‖h‖ ^ 2 := by
    dsimp only [a₀]
    rw [mul_pow, Real.sq_sqrt hP]
  have ha₀_eq : (Real.sqrt P : ℂ) * (‖h‖ : ℂ) = (a₀ : ℂ) := by
    dsimp only [a₀]
    push_cast
    rfl
  have hshift_x : ∀ x : ℂ,
      (∫ w : ℂ,
        condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ *
          standardComplexGaussianInputPDF x * complexGaussianPDF 0 σ_A_sq w) =
      ∫ v : ℂ,
        complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
          gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂ *
          complexGaussianPDF 0 1 x *
          complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x) := by
    intro x
    rw [← integral_sub_right_eq_self (fun v : ℂ ↦
      condCDPDF ρ P h σ_cov_sq x v y₁ * condEDPDF ρ P h σ_rec_sq x v y₂ *
        standardComplexGaussianInputPDF x * complexGaussianPDF 0 σ_A_sq v) ((a₀ : ℂ) * x)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hsig : (Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + (v - (a₀ : ℂ) * x) = v := by
      rw [ha₀_eq]
      ring
    dsimp only
    rw [condCDPDF_def, condEDPDF_def, standardComplexGaussianInputPDF_def, hsig]
  have hint_pair := integrable_jointOutputPDF_inner_pair (ρ := ρ) (P := P) h hA hcov hrec y₁ y₂
  have hconv_v :
      jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ =
        ∫ v : ℂ,
          complexGaussianPDF 0 vV v *
            complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
            gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂ := by
    rw [jointOutputPDF_def]
    simp_rw [hshift_x]
    rw [integral_integral_swap hint_pair]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hrew :
        (fun x : ℂ ↦
          complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
            gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂ *
            complexGaussianPDF 0 1 x *
            complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) =
        fun x : ℂ ↦
          (complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
            gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂) *
          (complexGaussianPDF 0 1 x * complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) := by
      ext x
      ring
    dsimp only
    rw [hrew, integral_const_mul, integral_complexGaussianPDF_convolution zero_lt_one hA a₀ v,
      ha₀_sq, mul_one]
    change (complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
        gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂) *
        complexGaussianPDF 0 vV v = _
    ring
  let μ : ℂ := ((Real.sqrt ρ * vV / vY₁ : ℝ) : ℂ) * y₁
  have hcomp_sq : ∀ v : ℂ,
      complexGaussianPDF 0 vV v * complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ =
        complexGaussianPDF 0 vY₁ y₁ * complexGaussianPDF μ vPost v := by
    intro v
    have hcs := complexGaussianPDF_mul_linear_eq hvV hcov (Real.sqrt ρ) v y₁
    have hV_eq : (Real.sqrt ρ) ^ 2 * vV + σ_cov_sq = vY₁ := by
      rw [Real.sq_sqrt hρ.1]
    simp only [hV_eq] at hcs
    exact hcs
  rw [hconv_v]
  simp_rw [hcomp_sq, mul_assoc, integral_const_mul]
  congr 1
  set r := Real.sqrt ρ * vV / vY₁ * ‖y₁‖
  have hcoeff_nn : 0 ≤ Real.sqrt ρ * vV / vY₁ := by positivity
  have hμ_norm : ‖μ‖ = r := by
    dsimp only [μ, r]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
  let φ := Complex.arg μ
  let uμ := phaseFactor φ
  have huμ : ‖uμ‖ = 1 := norm_phaseFactor φ
  have hμ_fac : (r : ℂ) * uμ = μ := by
    rw [← hμ_norm]
    exact norm_mul_phaseFactor_arg μ
  rw [← integral_add_left_eq_self _ μ, ← integral_unitMul uμ huμ]
  have hrew_e :
      (fun e : ℂ ↦
        complexGaussianPDF μ vPost (μ + uμ * e) *
          gaussianPDFReal (Real.sqrt (1 - ρ) * ‖μ + uμ * e‖) σ_rec_sq.toNNReal y₂) =
      fun e : ℂ ↦
        (fun e' : ℝ × ℝ ↦
          gaussianPDFReal 0 (vPost / 2).toNNReal e'.1 *
            gaussianPDFReal 0 (vPost / 2).toNNReal e'.2 *
            gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e'.1 e'.2)
              σ_rec_sq.toNNReal (y₂ - Real.sqrt (1 - ρ) * r))
          (Complex.measurableEquivRealProd e) := by
    ext e
    simp only [Complex.measurableEquivRealProd_apply]
    have h1 : complexGaussianPDF μ vPost (μ + uμ * e) =
        gaussianPDFReal 0 (vPost / 2).toNNReal e.re *
          gaussianPDFReal 0 (vPost / 2).toNNReal e.im := by
      have hsub : (μ + uμ * e) - μ = uμ * e := by ring
      have hrot : complexGaussianPDF μ vPost (μ + uμ * e) = complexGaussianPDF 0 vPost e := by
        rw [complexGaussianPDF_def, hsub, ← sub_zero (uμ * e), ← complexGaussianPDF_def]
        exact complexGaussianPDF_zero_phaseRotate φ vPost e
      rw [hrot]
      simpa using complexGaussianPDF_eq_mul_gaussianPDFReal 0 hvPost e
    have h2 :
        gaussianPDFReal (Real.sqrt (1 - ρ) * ‖μ + uμ * e‖) σ_rec_sq.toNNReal y₂ =
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.re e.im)
            σ_rec_sq.toNNReal (y₂ - Real.sqrt (1 - ρ) * r) := by
      have hsum : μ + uμ * e = uμ * ((r : ℂ) + e) := by
        calc
          μ + uμ * e = (r : ℂ) * uμ + uμ * e := by rw [hμ_fac]
          _ = uμ * ((r : ℂ) + e) := by ring
      have hnorm : ‖μ + uμ * e‖ = Real.sqrt ((r + e.re) ^ 2 + e.im ^ 2) := by
        rw [hsum, norm_mul, huμ, one_mul, Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add,
          sq]
      have hmean :
          Real.sqrt (1 - ρ) * Real.sqrt ((r + e.re) ^ 2 + e.im ^ 2) =
            Real.sqrt (1 - ρ) * envShift r e.re e.im + Real.sqrt (1 - ρ) * r := by
        rw [envShift_def]
        ring
      rw [hnorm, hmean, gaussianPDFReal_add_mean]
    rw [h1, h2]
  rw [hrew_e, Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun e' : ℝ × ℝ ↦
      gaussianPDFReal 0 (vPost / 2).toNNReal e'.1 *
        gaussianPDFReal 0 (vPost / 2).toNNReal e'.2 *
        gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e'.1 e'.2)
          σ_rec_sq.toNNReal (y₂ - Real.sqrt (1 - ρ) * r)),
    envCondDensity1D_def]

private lemma continuous_jointOutputPDF {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Continuous (fun q : ℂ × ℝ ↦
      jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq q.1 q.2) := by
  let G : (ℂ × ℝ) → (ℂ × ℂ) → ℝ := fun q p ↦
    condCDPDF ρ P h σ_cov_sq p.1 p.2 q.1 * condEDPDF ρ P h σ_rec_sq p.1 p.2 q.2 *
      standardComplexGaussianInputPDF p.1 * complexGaussianPDF 0 σ_A_sq p.2
  set C := (Real.pi * σ_cov_sq)⁻¹ * (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹
  have hG_bd : ∀ q : ℂ × ℝ, ∀ p : ℂ × ℂ,
      ‖G q p‖ ≤ C * (complexGaussianPDF 0 1 p.1 * complexGaussianPDF 0 σ_A_sq p.2) := by
    intro q p
    have hG_nn : 0 ≤ G q p := by
      dsimp only [G]
      rw [condCDPDF_def, condEDPDF_def, standardComplexGaussianInputPDF_def]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (complexGaussianPDF_nonneg _ hcov.le q.1) (gaussianPDFReal_nonneg _ _ q.2))
          (complexGaussianPDF_nonneg 0 zero_le_one p.1))
        (complexGaussianPDF_nonneg 0 hA.le p.2)
    rw [Real.norm_of_nonneg hG_nn]
    dsimp only [G]
    rw [standardComplexGaussianInputPDF_def]
    calc
      _ = (condCDPDF ρ P h σ_cov_sq p.1 p.2 q.1 * condEDPDF ρ P h σ_rec_sq p.1 p.2 q.2) *
            (complexGaussianPDF 0 1 p.1 * complexGaussianPDF 0 σ_A_sq p.2) := by ring
      _ ≤ C * (complexGaussianPDF 0 1 p.1 * complexGaussianPDF 0 σ_A_sq p.2) :=
          mul_le_mul_of_nonneg_right
            (condCDPDF_mul_condEDPDF_le ρ P h hcov hrec p.1 p.2 q.1 q.2)
            (mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one p.1)
              (complexGaussianPDF_nonneg 0 hA.le p.2))
  have hdom : Integrable (fun p : ℂ × ℂ ↦
      C * (complexGaussianPDF 0 1 p.1 * complexGaussianPDF 0 σ_A_sq p.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_complexGaussianPDF 0 zero_lt_one).mul_prod
      (integrable_complexGaussianPDF 0 hA)).const_mul C
  have hG_cont : ∀ q : ℂ × ℝ, Continuous (G q) := by
    intro q
    simp only [G, condCDPDF_def, condEDPDF_def, standardComplexGaussianInputPDF_def,
      complexGaussianPDF_def, gaussianPDFReal_def]
    fun_prop
  have hrew :
      (fun q : ℂ × ℝ ↦
        jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq q.1 q.2) =
      fun q : ℂ × ℝ ↦ ∫ p : ℂ × ℂ, G q p := by
    ext ⟨y₁, y₂⟩
    rw [jointOutputPDF_def]
    have hint_p : Integrable (G (y₁, y₂)) (volume.prod volume) :=
      (hdom.mono' (hG_cont (y₁, y₂)).aestronglyMeasurable
        (ae_of_all _ (hG_bd (y₁, y₂)))).congr (ae_of_all _ fun _ ↦ rfl)
    exact (integral_prod (G (y₁, y₂)) hint_p).symm
  rw [hrew]
  refine continuous_of_dominated
    (bound := fun p : ℂ × ℂ ↦ C * (complexGaussianPDF 0 1 p.1 * complexGaussianPDF 0 σ_A_sq p.2))
    (fun q ↦ (hG_cont q).aestronglyMeasurable) (fun q ↦ ae_of_all _ (hG_bd q)) hdom ?_
  refine ae_of_all _ fun p ↦ ?_
  simp only [G, condCDPDF_def, condEDPDF_def, standardComplexGaussianInputPDF_def,
    complexGaussianPDF_def, gaussianPDFReal_def]
  fun_prop

private lemma integrable_jointOutputPDF_mul_log
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Integrable (fun q : ℂ × ℝ ↦
      jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq q.1 q.2 *
        Real.log
          (jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq q.1 q.2))
      volume := by
  let vV := P * ‖h‖ ^ 2 + σ_A_sq
  let vY₁ := ρ * vV + σ_cov_sq
  let vPost := vV * σ_cov_sq / vY₁
  have hvV : 0 < vV := by positivity
  have hvY₁ : 0 < vY₁ := by dsimp only [vY₁]; nlinarith [hρ.1]
  have hvPost : 0 < vPost := by positivity
  obtain ⟨C₁, _, c₁, hc₁, htail⟩ := exists_envCondDensity1D_le_exp hvPost hrec
  obtain ⟨C₂, _, hlog⟩ := exists_abs_log_envCondDensity1D_le hvPost hrec
  let H : ℝ → ℝ := fun t ↦ C₁ * C₂ * ((1 + t ^ 2) * Real.exp (-c₁ * t ^ 2))
  have hH_int : Integrable H volume :=
    (integrable_one_add_sq_mul_exp_neg_mul_sq' hc₁).const_mul (C₁ * C₂)
  have hH_nn : ∀ t, 0 ≤ H t := fun t ↦ by dsimp only [H]; positivity
  let g : ℂ → ℝ := complexGaussianPDF 0 vY₁
  let r : ℂ → ℝ := fun y₁ ↦ Real.sqrt ρ * vV / vY₁ * ‖y₁‖
  let c : ℂ → ℝ := fun y₁ ↦ Real.sqrt (1 - ρ) * r y₁
  let q : ℂ → ℝ → ℝ := fun y₁ t ↦ envCondDensity1D ρ vPost σ_rec_sq (r y₁) t
  have hr_nn : ∀ y₁, 0 ≤ r y₁ := fun y₁ ↦ by dsimp only [r]; positivity
  have hg_pos : ∀ y₁, 0 < g y₁ := fun y₁ ↦ complexGaussianPDF_pos 0 hvY₁ y₁
  have hq_pos : ∀ y₁ t, 0 < q y₁ t := fun y₁ t ↦ envCondDensity1D_pos hvPost hrec (r y₁) t
  have hg_int : Integrable g volume := integrable_complexGaussianPDF 0 hvY₁
  obtain ⟨hg_log_int, _⟩ := integrable_and_integral_complexGaussianPDF_mul_log hvY₁
  let M₁ : ℂ × ℝ → ℝ := fun y ↦ |g y.1 * Real.log (g y.1)| * q y.1 (y.2 - c y.1)
  let M₂ : ℂ × ℝ → ℝ := fun y ↦ g y.1 * H (y.2 - c y.1)
  have hM₁_int : Integrable M₁ volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff]
    · refine ⟨ae_of_all _ fun y₁ ↦ ?_, ?_⟩
      · exact ((integrable_envCondDensity1D hrec (r y₁)).comp_sub_right (c y₁)).const_mul
          |g y₁ * Real.log (g y₁)|
      · have hnorm : (fun y₁ : ℂ ↦ ∫ y₂ : ℝ, ‖M₁ (y₁, y₂)‖) =
            fun y₁ : ℂ ↦ |g y₁ * Real.log (g y₁)| := by
          ext y₁
          have hnn : ∀ y₂ : ℝ, 0 ≤ M₁ (y₁, y₂) := fun y₂ ↦
            mul_nonneg (abs_nonneg _) (hq_pos y₁ _).le
          simp_rw [Real.norm_of_nonneg (hnn _)]
          dsimp only [M₁]
          rw [integral_const_mul, integral_sub_right_eq_self (q y₁),
            integral_envCondDensity1D_eq_one hvPost hrec (r y₁), mul_one]
        rw [hnorm]
        exact hg_log_int.abs
    · have hcont : Continuous M₁ := by
        have hq_cont : Continuous (fun y : ℂ × ℝ ↦ q y.1 (y.2 - c y.1)) := by
          have hp_eq :
              (fun y : ℂ × ℝ ↦ q y.1 (y.2 - c y.1)) =
              fun y : ℂ × ℝ ↦
                jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq
                  y.1 y.2 / g y.1 := by
            ext ⟨y₁, y₂⟩
            have hfac := jointOutputPDF_eq_mul_envCondDensity1D h hρ hP hA hcov hrec y₁ y₂
            change jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq
                y₁ y₂ = g y₁ * q y₁ (y₂ - c y₁) at hfac
            rw [hfac, mul_div_cancel_left₀ _ (hg_pos y₁).ne']
          rw [hp_eq]
          exact (continuous_jointOutputPDF h hA hcov hrec).div
            ((continuous_complexGaussianPDF 0 vY₁).comp continuous_fst)
            (fun y ↦ (hg_pos y.1).ne')
        exact (Real.continuous_mul_log.comp
          ((continuous_complexGaussianPDF 0 vY₁).comp continuous_fst)).abs.mul hq_cont
      exact hcont.aestronglyMeasurable
  have hM₂_int : Integrable M₂ volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff]
    · refine ⟨ae_of_all _ fun y₁ ↦ ?_, ?_⟩
      · exact (hH_int.comp_sub_right (c y₁)).const_mul (g y₁)
      · have hnorm : (fun y₁ : ℂ ↦ ∫ y₂ : ℝ, ‖M₂ (y₁, y₂)‖) =
            fun y₁ : ℂ ↦ g y₁ * ∫ t : ℝ, H t := by
          ext y₁
          have hnn : ∀ y₂ : ℝ, 0 ≤ M₂ (y₁, y₂) := fun y₂ ↦
            mul_nonneg (hg_pos y₁).le (hH_nn _)
          simp_rw [Real.norm_of_nonneg (hnn _)]
          dsimp only [M₂]
          rw [integral_const_mul, integral_sub_right_eq_self H]
        rw [hnorm]
        exact hg_int.mul_const _
    · have hcont : Continuous M₂ := by
        simp only [M₂, H, c, r, g, complexGaussianPDF_def]
        fun_prop
      exact hcont.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun y : ℂ × ℝ ↦
      jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y.1 y.2 *
        Real.log
          (jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y.1 y.2))
      volume :=
    (Real.continuous_mul_log.comp (continuous_jointOutputPDF h hA hcov hrec)).aestronglyMeasurable
  refine (hM₁_int.add hM₂_int).mono' hmeas (ae_of_all _ fun ⟨y₁, y₂⟩ ↦ ?_)
  have hfac := jointOutputPDF_eq_mul_envCondDensity1D h hρ hP hA hcov hrec y₁ y₂
  change jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ =
    g y₁ * q y₁ (y₂ - c y₁) at hfac
  dsimp only
  rw [hfac, Real.log_mul (hg_pos y₁).ne' (hq_pos y₁ _).ne',
    show (g y₁ * q y₁ (y₂ - c y₁)) * (Real.log (g y₁) + Real.log (q y₁ (y₂ - c y₁))) =
      (g y₁ * Real.log (g y₁)) * q y₁ (y₂ - c y₁) +
      g y₁ * (q y₁ (y₂ - c y₁) * Real.log (q y₁ (y₂ - c y₁))) by ring]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(g y₁ * Real.log (g y₁)) * q y₁ (y₂ - c y₁)‖ = M₁ (y₁, y₂) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos y₁ _)]
  have h2 : ‖g y₁ * (q y₁ (y₂ - c y₁) * Real.log (q y₁ (y₂ - c y₁)))‖ ≤ M₂ (y₁, y₂) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos y₁)]
    have hq_bd : |q y₁ (y₂ - c y₁) * Real.log (q y₁ (y₂ - c y₁))| ≤ H (y₂ - c y₁) := by
      rw [abs_mul, abs_of_pos (hq_pos y₁ _)]
      exact (mul_le_mul
        (htail ρ hρ vPost ⟨hvPost, le_rfl⟩ (r y₁) (hr_nn y₁) (y₂ - c y₁))
        (hlog ρ hρ vPost ⟨hvPost, le_rfl⟩ (r y₁) (hr_nn y₁) (y₂ - c y₁))
        (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [H]; ring)
    exact mul_le_mul_of_nonneg_left hq_bd (hg_pos y₁).le
  exact add_le_add h1.le h2

private lemma continuousOn_envCondEntropy1D {ρ v_post v_r : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hvpost : 0 < v_post) (hvr : 0 < v_r) :
    ContinuousOn (fun r : ℝ ↦ envCondEntropy1D ρ v_post v_r r) (Ici 0) := by
  obtain ⟨C₁, _, c₁, hc₁, htail⟩ := exists_envCondDensity1D_le_exp hvpost hvr
  obtain ⟨C₂, _, hlog⟩ := exists_abs_log_envCondDensity1D_le hvpost hvr
  let H : ℝ → ℝ := fun y ↦ C₁ * C₂ * ((1 + y ^ 2) * Real.exp (-c₁ * y ^ 2))
  have hH_int : Integrable H volume :=
    (integrable_one_add_sq_mul_exp_neg_mul_sq' hc₁).const_mul (C₁ * C₂)
  have hcont_r : ∀ y : ℝ, Continuous (fun r : ℝ ↦ envCondDensity1D ρ v_post v_r r y) := by
    intro y
    simp_rw [envCondDensity1D_def]
    let g2 : ℝ × ℝ → ℝ := fun e ↦
      gaussianPDFReal 0 (v_post / 2).toNNReal e.1 * gaussianPDFReal 0 (v_post / 2).toNNReal e.2
    have hg2_int : Integrable g2 volume := by
      rw [Measure.volume_eq_prod]
      exact (integrable_gaussianPDFReal 0 (v_post / 2).toNNReal).mul_prod
        (integrable_gaussianPDFReal 0 (v_post / 2).toNNReal)
    set Cvr := (Real.sqrt (2 * Real.pi * v_r))⁻¹
    refine continuous_of_dominated (bound := fun e ↦ Cvr * g2 e) ?_ ?_
      (hg2_int.const_mul Cvr) ?_
    · intro r
      have hcont : Continuous (fun e : ℝ × ℝ ↦
          g2 e * gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) := by
        simp only [g2, gaussianPDFReal_def, envShift_def]
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro r
      refine ae_of_all _ fun e ↦ ?_
      have hg2_nn : 0 ≤ g2 e :=
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
      have hG_le :
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y ≤ Cvr := by
        rw [gaussianPDFReal_def]
        dsimp only [Cvr]
        rw [Real.coe_toNNReal _ hvr.le]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      rw [Real.norm_of_nonneg (mul_nonneg hg2_nn (gaussianPDFReal_nonneg _ _ _))]
      nlinarith
    · refine ae_of_all _ fun e ↦ ?_
      simp only [gaussianPDFReal_def, envShift_def]
      fun_prop
  have hint_cont : ContinuousOn (fun r : ℝ ↦ ∫ y : ℝ,
      envCondDensity1D ρ v_post v_r r y * Real.log (envCondDensity1D ρ v_post v_r r y)) (Ici 0)
        := by
    refine continuousOn_of_dominated (bound := H) ?_ ?_ hH_int ?_
    · intro r hr0
      exact (integrable_envCondDensity1D_mul_log hρ hvpost hvr hr0).aestronglyMeasurable
    · intro r hr0
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (envCondDensity1D_pos hvpost hvr r y)]
      exact (mul_le_mul (htail ρ hρ v_post ⟨hvpost, le_rfl⟩ r hr0 y)
        (hlog ρ hρ v_post ⟨hvpost, le_rfl⟩ r hr0 y)
        (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [H]; ring)
    · refine ae_of_all _ fun y ↦ ?_
      exact (Real.continuous_mul_log.comp (hcont_r y)).continuousOn
  have hrew : (fun r : ℝ ↦ envCondEntropy1D ρ v_post v_r r) =
      -(fun r : ℝ ↦ ∫ y : ℝ,
        envCondDensity1D ρ v_post v_r r y * Real.log (envCondDensity1D ρ v_post v_r r y)) := by
    ext r
    simp only [Pi.neg_apply, envCondEntropy1D_def]
  rw [hrew]
  exact hint_cont.neg

/-- **Exact unconditional output differential entropy decomposition**:
$\mathcal{H}(\tilde{Y}_1, Y_2) = \frac{1}{\ln 2}\Bigl(\ln(\pi e v_{Y_1}) +
\int_{\mathbb{C}} f_{\mathcal{CN}(0, 1)}(z)\,
\mathrm{envCondEntropy1D}(\rho, v_{\mathrm{post}}, \sigma_{\mathrm{rec}}^2,
\mathrm{radScale}\,\|z\|)\,\mathrm{d}z\Bigr)$. -/
theorem outputDiffEntropyBits_eq_add_integral_envCondEntropy1D
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    let vV := P * ‖h‖ ^ 2 + σ_A_sq
    let vY₁ := ρ * vV + σ_cov_sq
    let vPost := vV * σ_cov_sq / vY₁
    let radScale := Real.sqrt ρ * vV / Real.sqrt vY₁
    outputDiffEntropyBits standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      (Real.log (Real.pi * Real.exp 1 * vY₁) +
        ∫ z : ℂ, complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) / Real.log 2 := by
  intro vV vY₁ vPost radScale
  have hvV : 0 < vV := by positivity
  have hvY₁ : 0 < vY₁ := by dsimp only [vY₁]; nlinarith [hρ.1]
  have hvPost : 0 < vPost := by positivity
  let p : ℂ → ℝ → ℝ :=
    jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq
  let g : ℂ → ℝ := complexGaussianPDF 0 vY₁
  let r : ℂ → ℝ := fun y₁ ↦ Real.sqrt ρ * vV / vY₁ * ‖y₁‖
  let c : ℂ → ℝ := fun y₁ ↦ Real.sqrt (1 - ρ) * r y₁
  let q : ℂ → ℝ → ℝ := fun y₁ t ↦ envCondDensity1D ρ vPost σ_rec_sq (r y₁) t
  have hr_nn : ∀ y₁, 0 ≤ r y₁ := fun y₁ ↦ by dsimp only [r]; positivity
  have hg_pos : ∀ y₁, 0 < g y₁ := fun y₁ ↦ complexGaussianPDF_pos 0 hvY₁ y₁
  have hq_pos : ∀ y₁ t, 0 < q y₁ t := fun y₁ t ↦ envCondDensity1D_pos hvPost hrec (r y₁) t
  have hint_joint : Integrable (Function.uncurry (fun y₂ y₁ ↦ p y₁ y₂ * Real.log (p y₁ y₂)))
      (volume.prod volume) := by
    have h0 := integrable_jointOutputPDF_mul_log h hρ hP hA hcov hrec
    rw [Measure.volume_eq_prod] at h0
    exact h0.swap
  have hinner_y₁ : ∀ y₁ : ℂ,
      (∫ y₂ : ℝ, p y₁ y₂ * Real.log (p y₁ y₂)) =
        g y₁ * Real.log (g y₁) - g y₁ * envCondEntropy1D ρ vPost σ_rec_sq (r y₁) := by
    intro y₁
    have hfac : ∀ y₂ : ℝ, p y₁ y₂ = g y₁ * q y₁ (y₂ - c y₁) :=
      fun y₂ ↦ jointOutputPDF_eq_mul_envCondDensity1D h hρ hP hA hcov hrec y₁ y₂
    have h1_int : Integrable (fun y₂ : ℝ ↦ (g y₁ * Real.log (g y₁)) * q y₁ (y₂ - c y₁))
        volume :=
      ((integrable_envCondDensity1D hrec (r y₁)).comp_sub_right (c y₁)).const_mul _
    have h2_int : Integrable (fun y₂ : ℝ ↦
        g y₁ * (q y₁ (y₂ - c y₁) * Real.log (q y₁ (y₂ - c y₁)))) volume :=
      ((integrable_envCondDensity1D_mul_log hρ hvPost hrec (hr_nn y₁)).comp_sub_right
        (c y₁)).const_mul _
    have hrew :
        (fun y₂ : ℝ ↦ p y₁ y₂ * Real.log (p y₁ y₂)) =
        fun y₂ : ℝ ↦
          (g y₁ * Real.log (g y₁)) * q y₁ (y₂ - c y₁) +
          g y₁ * (q y₁ (y₂ - c y₁) * Real.log (q y₁ (y₂ - c y₁))) := by
      ext y₂
      rw [hfac y₂, Real.log_mul (hg_pos y₁).ne' (hq_pos y₁ _).ne']
      ring
    rw [hrew, integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (q y₁),
      integral_sub_right_eq_self (fun t ↦ q y₁ t * Real.log (q y₁ t)),
      integral_envCondDensity1D_eq_one hvPost hrec (r y₁), mul_one,
      show (∫ t : ℝ, q y₁ t * Real.log (q y₁ t)) = -envCondEntropy1D ρ vPost σ_rec_sq (r y₁)
        by rw [envCondEntropy1D_def, neg_neg]]
    ring
  obtain ⟨hg_log_int, hg_log_val⟩ := integrable_and_integral_complexGaussianPDF_mul_log hvY₁
  obtain ⟨B, _, hB⟩ := exists_abs_envCondEntropy1D_le hvPost hrec
  have hent_int : Integrable (fun y₁ : ℂ ↦ g y₁ * envCondEntropy1D ρ vPost σ_rec_sq (r y₁))
      volume := by
    have hcont : Continuous (fun y₁ : ℂ ↦ envCondEntropy1D ρ vPost σ_rec_sq (r y₁)) :=
      (continuousOn_envCondEntropy1D hρ hvPost hrec).comp_continuous
        (continuous_const.mul continuous_norm) hr_nn
    refine ((integrable_complexGaussianPDF 0 hvY₁).const_mul B).mono'
      ((continuous_complexGaussianPDF 0 vY₁).mul hcont).aestronglyMeasurable
      (ae_of_all _ fun y₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos y₁)]
    exact (mul_le_mul_of_nonneg_left (hB ρ hρ vPost ⟨hvPost, le_rfl⟩ (r y₁) (hr_nn y₁))
      (hg_pos y₁).le).trans_eq (mul_comm _ _)
  have hrescale :
      (∫ y₁ : ℂ, g y₁ * envCondEntropy1D ρ vPost σ_rec_sq (r y₁)) =
        ∫ z : ℂ, complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖) := by
    let s := Real.sqrt vY₁
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hvY₁
    have hs_sq : s ^ 2 = vY₁ := Real.sq_sqrt hvY₁.le
    have hsmul := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun y₁ : ℂ ↦ g y₁ * envCondEntropy1D ρ vPost σ_rec_sq (r y₁)) s
    rw [Complex.finrank_real_complex, smul_eq_mul, hs_sq,
      abs_of_pos (inv_pos.mpr hvY₁)] at hsmul
    have hpt :
        (fun z : ℂ ↦ g (s • z) * envCondEntropy1D ρ vPost σ_rec_sq (r (s • z))) =
        fun z : ℂ ↦ vY₁⁻¹ * (complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) := by
      ext z
      rw [Complex.real_smul]
      have hg_z : g ((s : ℂ) * z) = vY₁⁻¹ * complexGaussianPDF 0 1 z := by
        dsimp only [g]
        rw [complexGaussianPDF_def, complexGaussianPDF_def, sub_zero, sub_zero,
          Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hs_sq]
        have hns : -(vY₁ * Complex.normSq z) / vY₁ = -Complex.normSq z / 1 := by
          field_simp
        rw [hns, mul_inv]
        ring
      have hr_z : r ((s : ℂ) * z) = radScale * ‖z‖ := by
        dsimp only [r, radScale]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        have h1 : Real.sqrt vY₁ / vY₁ = (Real.sqrt vY₁)⁻¹ := by
          rw [div_eq_iff hvY₁.ne']
          calc
            Real.sqrt vY₁ = 1 * Real.sqrt vY₁ := (one_mul _).symm
            _ = ((Real.sqrt vY₁)⁻¹ * Real.sqrt vY₁) * Real.sqrt vY₁ := by
              rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hvY₁).ne']
            _ = (Real.sqrt vY₁)⁻¹ * vY₁ := by rw [mul_assoc, Real.mul_self_sqrt hvY₁.le]
        dsimp only [s]
        calc
          Real.sqrt ρ * vV / vY₁ * (Real.sqrt vY₁ * ‖z‖)
            = Real.sqrt ρ * vV * (Real.sqrt vY₁ / vY₁) * ‖z‖ := by ring
          _ = Real.sqrt ρ * vV * (Real.sqrt vY₁)⁻¹ * ‖z‖ := by rw [h1]
          _ = Real.sqrt ρ * vV / Real.sqrt vY₁ * ‖z‖ := by ring
      rw [hg_z, hr_z]
      ring
    rw [hpt, integral_const_mul] at hsmul
    exact mul_left_cancel₀ (inv_ne_zero hvY₁.ne') hsmul.symm
  rw [outputDiffEntropyBits_def]
  simp_rw [Real.logb, ← mul_div_assoc, integral_div]
  rw [integral_integral_swap hint_joint]
  simp_rw [hinner_y₁]
  rw [integral_sub hg_log_int hent_int, hg_log_val, hrescale]
  ring

/-! ### 2. Measure-Theoretic Mutual Information = Exact Integral Mutual Information -/

private lemma measurable_condJointPDFGivenX (ρ P : ℝ) (h : ℂ)
    {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Measurable (fun t : ℂ × (ℂ × ℝ) ↦
      condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq t.1 t.2.1 t.2.2) := by
  let G : (ℂ × (ℂ × ℝ)) → ℂ → ℝ := fun t w ↦
    condCDPDF ρ P h σ_cov_sq t.1 w t.2.1 * condEDPDF ρ P h σ_rec_sq t.1 w t.2.2 *
      complexGaussianPDF 0 σ_A_sq w
  have hrew :
      (fun t : ℂ × (ℂ × ℝ) ↦
        condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq t.1 t.2.1 t.2.2) =
      fun t : ℂ × (ℂ × ℝ) ↦ ∫ w : ℂ, G t w := by
    ext t
    rw [condJointPDFGivenX_def]
  set C := (Real.pi * σ_cov_sq)⁻¹ * (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹
  have hcont : Continuous (fun t : ℂ × (ℂ × ℝ) ↦ ∫ w : ℂ, G t w) := by
    refine continuous_of_dominated (bound := fun w ↦ C * complexGaussianPDF 0 σ_A_sq w)
      ?_ ?_ ((integrable_complexGaussianPDF 0 hA).const_mul C) ?_
    · intro t
      exact (continuous_and_integrable_condJointGivenX_integrand ρ P h hA hcov hrec
        t.1 t.2.1 t.2.2).2.aestronglyMeasurable
    · intro t
      refine ae_of_all _ fun w ↦ ?_
      have hG_nn : 0 ≤ G t w := by
        dsimp only [G]
        rw [condCDPDF_def, condEDPDF_def]
        exact mul_nonneg
          (mul_nonneg (complexGaussianPDF_nonneg _ hcov.le _) (gaussianPDFReal_nonneg _ _ _))
          (complexGaussianPDF_nonneg 0 hA.le w)
      rw [Real.norm_of_nonneg hG_nn]
      exact mul_le_mul_of_nonneg_right
        (condCDPDF_mul_condEDPDF_le ρ P h hcov hrec t.1 w t.2.1 t.2.2)
        (complexGaussianPDF_nonneg 0 hA.le w)
    · refine ae_of_all _ fun w ↦ ?_
      simp only [G, condCDPDF_def, condEDPDF_def, complexGaussianPDF_def, gaussianPDFReal_def]
      fun_prop
  rw [hrew]
  exact hcont.measurable

private lemma lintegral_withDensity_volume {α : Type*} [MeasureSpace α]
    {w f : α → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) :
    ∫⁻ x, f x ∂(volume.withDensity w) = ∫⁻ x, w x * f x :=
  lintegral_withDensity_eq_lintegral_mul volume hw hf

private lemma measurable_of_uncurry_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable (fun p : α × β ↦ f p.1 p.2)) (a : α) :
    Measurable (fun b ↦ f a b) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma measurable_of_uncurry_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable (fun p : α × β ↦ f p.1 p.2)) (b : β) :
    Measurable (fun a ↦ f a b) :=
  hf.comp (measurable_id.prodMk measurable_const)

private lemma lintegral_condCDED_eq_condJointGivenX
    (ρ P : ℝ) (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (x : ℂ) {ψ : ℂ × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ w : ℂ, ENNReal.ofReal (complexGaussianPDF 0 σ_A_sq w) *
      ∫⁻ z : ℂ, ENNReal.ofReal (complexGaussianPDF 0 σ_cov_sq z) *
        ∫⁻ n : ℝ, ENNReal.ofReal (gaussianPDFReal 0 σ_rec_sq.toNNReal n) *
          ψ (equivOutputRV ρ P h (x, w, z, n))) =
      ∫⁻ y₁ : ℂ, ∫⁻ y₂ : ℝ,
        ENNReal.ofReal (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) *
          ψ (y₁, y₂) := by
  have hinner_xw : ∀ w : ℂ,
      (∫⁻ z : ℂ, ENNReal.ofReal (complexGaussianPDF 0 σ_cov_sq z) *
        ∫⁻ n : ℝ, ENNReal.ofReal (gaussianPDFReal 0 σ_rec_sq.toNNReal n) *
          ψ (equivOutputRV ρ P h (x, w, z, n))) =
        ∫⁻ y₁ : ℂ, ∫⁻ y₂ : ℝ,
          ENNReal.ofReal (condCDPDF ρ P h σ_cov_sq x w y₁ *
            condEDPDF ρ P h σ_rec_sq x w y₂) * ψ (y₁, y₂) := by
    intro w
    let μCD : ℂ := (Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w)
    let μED : ℝ := Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w‖
    have hout_eq : ∀ z : ℂ, ∀ n : ℝ,
        equivOutputRV ρ P h (x, w, z, n) = (z + μCD, n + μED) := by
      intro z n
      simp only [equivOutputRV_def, equivCDSignal_def, equivEDSignal_def,
        txInput_def, antNoise_def, covNoise_def, recNoise_def, μCD, μED]
      exact Prod.ext (add_comm _ _) (add_comm _ _)
    have hn_shift : ∀ z : ℂ,
        (∫⁻ n : ℝ, ENNReal.ofReal (gaussianPDFReal 0 σ_rec_sq.toNNReal n) *
            ψ (equivOutputRV ρ P h (x, w, z, n))) =
          ∫⁻ y₂ : ℝ, ENNReal.ofReal (condEDPDF ρ P h σ_rec_sq x w y₂) *
            ψ (z + μCD, y₂) := by
      intro z
      simp_rw [hout_eq z]
      rw [← lintegral_sub_right_eq_self _ μED]
      refine lintegral_congr fun y₂ ↦ ?_
      rw [sub_add_cancel y₂ μED]
      congr 1
      dsimp only [μED]
      rw [condEDPDF_def]
      simp only [gaussianPDFReal_def, sub_zero]
    simp_rw [hn_shift]
    rw [← lintegral_sub_right_eq_self _ μCD]
    refine lintegral_congr fun y₁ ↦ ?_
    have hwZ_eq : ENNReal.ofReal (complexGaussianPDF 0 σ_cov_sq (y₁ - μCD)) =
        ENNReal.ofReal (condCDPDF ρ P h σ_cov_sq x w y₁) := by
      dsimp only [μCD]
      rw [condCDPDF_def]
      simp only [complexGaussianPDF_def, sub_zero]
    rw [sub_add_cancel y₁ μCD, hwZ_eq, ← lintegral_const_mul]
    · refine lintegral_congr fun y₂ ↦ ?_
      have hnnCD : 0 ≤ condCDPDF ρ P h σ_cov_sq x w y₁ := by
        rw [condCDPDF_def]
        exact complexGaussianPDF_nonneg _ hcov.le y₁
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnnCD]
    · have hmED : Measurable (fun y₂ : ℝ ↦ condEDPDF ρ P h σ_rec_sq x w y₂) := by
        simp only [condEDPDF_def, gaussianPDFReal_def]
        fun_prop
      exact hmED.ennreal_ofReal.mul
        (measurable_of_uncurry_left (f := fun a b ↦ ψ (a, b)) hψ y₁)
  simp_rw [hinner_xw]
  let K : ℂ → (ℂ × ℝ) → ℝ≥0∞ := fun w y ↦
    ENNReal.ofReal (condCDPDF ρ P h σ_cov_sq x w y.1 *
      condEDPDF ρ P h σ_rec_sq x w y.2 * complexGaussianPDF 0 σ_A_sq w) * ψ y
  have hK_meas : Measurable (Function.uncurry K) := by
    have h1 : Measurable (fun p : ℂ × (ℂ × ℝ) ↦
        condCDPDF ρ P h σ_cov_sq x p.1 p.2.1 *
          condEDPDF ρ P h σ_rec_sq x p.1 p.2.2 *
          complexGaussianPDF 0 σ_A_sq p.1) := by
      simp only [condCDPDF_def, condEDPDF_def, complexGaussianPDF_def, gaussianPDFReal_def]
      fun_prop
    exact h1.ennreal_ofReal.mul (hψ.comp measurable_snd)
  have hswap1 :
      (∫⁻ w : ℂ, ENNReal.ofReal (complexGaussianPDF 0 σ_A_sq w) *
        ∫⁻ y₁ : ℂ, ∫⁻ y₂ : ℝ,
          ENNReal.ofReal (condCDPDF ρ P h σ_cov_sq x w y₁ *
            condEDPDF ρ P h σ_rec_sq x w y₂) * ψ (y₁, y₂)) =
      ∫⁻ w : ℂ, ∫⁻ y : ℂ × ℝ, K w y := by
    refine lintegral_congr fun w ↦ ?_
    have hprod_meas : Measurable (fun y : ℂ × ℝ ↦
        ENNReal.ofReal (condCDPDF ρ P h σ_cov_sq x w y.1 *
          condEDPDF ρ P h σ_rec_sq x w y.2) * ψ y) := by
      have h1 : Measurable (fun y : ℂ × ℝ ↦
          condCDPDF ρ P h σ_cov_sq x w y.1 * condEDPDF ρ P h σ_rec_sq x w y.2) := by
        simp only [condCDPDF_def, condEDPDF_def, complexGaussianPDF_def, gaussianPDFReal_def]
        fun_prop
      exact h1.ennreal_ofReal.mul hψ
    have hKw_meas : Measurable (K w) :=
      measurable_of_uncurry_left (f := K) hK_meas w
    rw [Measure.volume_eq_prod, lintegral_prod _ hKw_meas.aemeasurable, ← lintegral_const_mul]
    · refine lintegral_congr fun y₁ ↦ ?_
      rw [← lintegral_const_mul]
      · refine lintegral_congr fun y₂ ↦ ?_
        dsimp only [K]
        have hnn : 0 ≤ condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ := by
          rw [condCDPDF_def, condEDPDF_def]
          exact mul_nonneg (complexGaussianPDF_nonneg _ hcov.le y₁) (gaussianPDFReal_nonneg _ _ y₂)
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (complexGaussianPDF 0 σ_A_sq w)),
          ← ENNReal.ofReal_mul hnn]
      · exact measurable_of_uncurry_left
          (f := fun y₁ y₂ ↦
            ENNReal.ofReal (condCDPDF ρ P h σ_cov_sq x w y₁ *
              condEDPDF ρ P h σ_rec_sq x w y₂) * ψ (y₁, y₂)) hprod_meas y₁
    · exact hprod_meas.lintegral_prod_right'
  have hK_left : Measurable (fun y : ℂ × ℝ ↦ ∫⁻ w : ℂ, K w y) :=
    hK_meas.lintegral_prod_left'
  rw [hswap1, lintegral_lintegral_swap hK_meas.aemeasurable,
    Measure.volume_eq_prod, lintegral_prod (fun y : ℂ × ℝ ↦ ∫⁻ w : ℂ, K w y) hK_left.aemeasurable]
  refine lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ ?_
  dsimp only [K]
  rw [lintegral_mul_const _ (Measurable.ennreal_ofReal ?_)]
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (continuous_and_integrable_condJointGivenX_integrand ρ P h hA hcov hrec x y₁ y₂).2
      (ae_of_all _ fun w ↦ by
        dsimp only
        rw [condCDPDF_def, condEDPDF_def]
        exact mul_nonneg
          (mul_nonneg (complexGaussianPDF_nonneg _ hcov.le y₁) (gaussianPDFReal_nonneg _ _ y₂))
          (complexGaussianPDF_nonneg 0 hA.le w)),
      condJointPDFGivenX_def]
  · exact (continuous_and_integrable_condJointGivenX_integrand ρ P h hA hcov hrec
      x y₁ y₂).1.measurable

/-- **Joint law density representation**: under `channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq`, the
joint pushforward of `(txInput, equivOutputRV ρ P h)` has Lebesgue density
`(x, (y₁, y₂)) ↦ standardComplexGaussianInputPDF x *
condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂`. -/
theorem map_txInput_equivOutputRV_eq_withDensity
    (ρ P : ℝ) (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq).map (fun ω ↦ (txInput ω, equivOutputRV ρ P h ω)) =
      volume.withDensity (fun p : ℂ × (ℂ × ℝ) ↦
        ENNReal.ofReal (standardComplexGaussianInputPDF p.1 *
          condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2.1 p.2.2)) := by
  let P₀ := channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq
  let F : ℂ × ℂ × ℂ × ℝ → ℂ × (ℂ × ℝ) := fun ω ↦ (txInput ω, equivOutputRV ρ P h ω)
  have hF : Measurable F := measurable_txInput.prodMk (measurable_equivOutputRV ρ P h)
  have hrec_ne : σ_rec_sq.toNNReal ≠ 0 := toNNReal_pos_ne_zero hrec
  let wX : ℂ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (complexGaussianPDF 0 1 x)
  let wW : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (complexGaussianPDF 0 σ_A_sq w)
  let wZ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (complexGaussianPDF 0 σ_cov_sq z)
  let wN : ℝ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (gaussianPDFReal 0 σ_rec_sq.toNNReal n)
  have hwX : Measurable wX := (continuous_complexGaussianPDF 0 1).measurable.ennreal_ofReal
  have hwW : Measurable wW := (continuous_complexGaussianPDF 0 σ_A_sq).measurable.ennreal_ofReal
  have hwZ : Measurable wZ := (continuous_complexGaussianPDF 0 σ_cov_sq).measurable.ennreal_ofReal
  have hwN : Measurable wN := (measurable_gaussianPDFReal 0 σ_rec_sq.toNNReal).ennreal_ofReal
  have hP₀_eq : P₀ = (volume.withDensity wX).prod
      ((volume.withDensity wW).prod ((volume.withDensity wZ).prod (volume.withDensity wN))) := by
    change channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq = _
    rw [channelProbSpace_def, cnMeasure_eq_withDensity zero_lt_one, cnMeasure_eq_withDensity hA,
      cnMeasure_eq_withDensity hcov, gaussianReal_of_var_ne_zero 0 hrec_ne]
    rfl
  let g : ℂ × (ℂ × ℝ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (standardComplexGaussianInputPDF p.1 *
      condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2.1 p.2.2)
  have hg : Measurable g :=
    ((continuous_complexGaussianPDF 0 1).measurable.comp measurable_fst).mul
      (measurable_condJointPDFGivenX ρ P h hA hcov hrec) |>.ennreal_ofReal
  refine Measure.ext fun S hS ↦ ?_
  let φ : ℂ × (ℂ × ℝ) → ℝ≥0∞ := S.indicator 1
  have hφ : Measurable φ := measurable_one.indicator hS
  have hwith_S :
      (volume.withDensity (fun p : ℂ × (ℂ × ℝ) ↦
        ENNReal.ofReal (standardComplexGaussianInputPDF p.1 *
          condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2.1 p.2.2))) S =
      ∫⁻ p, g p * φ p := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ S <;> simp [φ, g, hp]
  rw [Measure.map_apply hF hS, hwith_S, ← lintegral_indicator_one (hF hS)]
  have hind : (F ⁻¹' S).indicator (1 : (ℂ × ℂ × ℂ × ℝ) → ℝ≥0∞) = φ ∘ F := by
    ext ω
    by_cases hω : F ω ∈ S <;> simp [φ, hω]
  change ∫⁻ ω, (F ⁻¹' S).indicator (1 : (ℂ × ℂ × ℂ × ℝ) → ℝ≥0∞) ω ∂P₀ = ∫⁻ p, g p * φ p
  rw [hind, hP₀_eq]
  have hstep1 :
      (∫⁻ ω, (φ ∘ F) ω ∂(volume.withDensity wX).prod
        ((volume.withDensity wW).prod ((volume.withDensity wZ).prod (volume.withDensity wN)))) =
      ∫⁻ x : ℂ, wX x * ∫⁻ w : ℂ, wW w * ∫⁻ z : ℂ, wZ z * ∫⁻ n : ℝ,
        wN n * φ (x, equivOutputRV ρ P h (x, w, z, n)) := by
    rw [lintegral_prod _ (hφ.comp hF).aemeasurable, lintegral_withDensity_volume hwX]
    · refine lintegral_congr fun x ↦ ?_
      congr 1
      dsimp only [Function.comp_apply]
      have hm1 : Measurable (fun t : ℂ × ℂ × ℝ ↦ φ (F (x, t))) :=
        measurable_of_uncurry_left (f := fun a t ↦ φ (F (a, t))) (hφ.comp hF) x
      rw [lintegral_prod _ hm1.aemeasurable, lintegral_withDensity_volume hwW]
      · refine lintegral_congr fun w ↦ ?_
        congr 1
        have hm2 : Measurable (fun t : ℂ × ℝ ↦ φ (F (x, w, t))) :=
          measurable_of_uncurry_left (f := fun a t ↦ φ (F (x, a, t))) hm1 w
        rw [lintegral_prod _ hm2.aemeasurable, lintegral_withDensity_volume hwZ]
        · refine lintegral_congr fun z ↦ ?_
          congr 1
          have hm3 : Measurable (fun n : ℝ ↦ φ (F (x, w, z, n))) :=
            measurable_of_uncurry_left (f := fun a n ↦ φ (F (x, w, a, n))) hm2 z
          rw [lintegral_withDensity_volume hwN hm3]
          refine lintegral_congr fun n ↦ ?_
          simp only [F, txInput_def]
        · exact hm2.lintegral_prod_right'
      · exact hm1.lintegral_prod_right'
    · exact (hφ.comp hF).lintegral_prod_right'
  rw [hstep1]
  have hgφ : Measurable (fun p : ℂ × (ℂ × ℝ) ↦ g p * φ p) := hg.mul hφ
  rw [Measure.volume_eq_prod, lintegral_prod (fun p ↦ g p * φ p) hgφ.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hφx : Measurable (fun y : ℂ × ℝ ↦ φ (x, y)) :=
    measurable_of_uncurry_left (f := fun a y ↦ φ (a, y)) hφ x
  rw [lintegral_condCDED_eq_condJointGivenX ρ P h hA hcov hrec x hφx]
  have hqx_meas : Measurable (fun y : ℂ × ℝ ↦
      ENNReal.ofReal (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y.1 y.2) *
        φ (x, y)) :=
    (measurable_of_uncurry_left
      (f := fun a (y : ℂ × ℝ) ↦ condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq a y.1 y.2)
      (measurable_condJointPDFGivenX ρ P h hA hcov hrec) x).ennreal_ofReal.mul hφx
  have hgφx : Measurable (fun y : ℂ × ℝ ↦ g (x, y) * φ (x, y)) :=
    measurable_of_uncurry_left (f := fun a y ↦ g (a, y) * φ (a, y)) hgφ x
  rw [Measure.volume_eq_prod, lintegral_prod _ hgφx.aemeasurable, ← lintegral_const_mul]
  · refine lintegral_congr fun y₁ ↦ ?_
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun y₂ ↦ ?_
      dsimp only [wX, g]
      rw [standardComplexGaussianInputPDF_def]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (complexGaussianPDF_nonneg 0 zero_le_one x)]
    · exact measurable_of_uncurry_left
        (f := fun y₁ y₂ ↦
          ENNReal.ofReal (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) *
            φ (x, y₁, y₂)) hqx_meas y₁
  · exact hqx_meas.lintegral_prod_right'

private lemma integrable_stdInput_mul_condJointGivenX_x
    (ρ P : ℝ) (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (y₁ : ℂ) (y₂ : ℝ) :
    Integrable (fun x : ℂ ↦
      standardComplexGaussianInputPDF x *
        condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) volume := by
  set C := (Real.pi * σ_cov_sq)⁻¹ * (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹
  have hmeas : Measurable (fun x : ℂ ↦
      standardComplexGaussianInputPDF x *
        condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) := by
    have hfX : Measurable standardComplexGaussianInputPDF := by
      have hstd : standardComplexGaussianInputPDF = complexGaussianPDF 0 1 :=
        funext standardComplexGaussianInputPDF_def
      rw [hstd]
      exact (continuous_complexGaussianPDF 0 1).measurable
    have hq : Measurable (fun x : ℂ ↦
        condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) :=
      measurable_of_uncurry_right
        (f := fun x (y : ℂ × ℝ) ↦ condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y.1 y.2)
        (measurable_condJointPDFGivenX ρ P h hA hcov hrec) (y₁, y₂)
    exact hfX.mul hq
  refine ((integrable_complexGaussianPDF 0 zero_lt_one).const_mul C).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hq_le : condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ ≤ C := by
    rw [condJointPDFGivenX_def]
    calc
      ∫ w : ℂ, condCDPDF ρ P h σ_cov_sq x w y₁ *
          condEDPDF ρ P h σ_rec_sq x w y₂ * complexGaussianPDF 0 σ_A_sq w
        ≤ ∫ w : ℂ, C * complexGaussianPDF 0 σ_A_sq w := by
          refine integral_mono
            (continuous_and_integrable_condJointGivenX_integrand ρ P h hA hcov hrec x y₁ y₂).2
            ((integrable_complexGaussianPDF 0 hA).const_mul C) fun w ↦
            mul_le_mul_of_nonneg_right
              (condCDPDF_mul_condEDPDF_le ρ P h hcov hrec x w y₁ y₂)
              (complexGaussianPDF_nonneg 0 hA.le w)
      _ = C := by rw [integral_const_mul, integral_complexGaussianPDF_eq_one 0 hA, mul_one]
  have hnn : 0 ≤ standardComplexGaussianInputPDF x *
      condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ :=
    mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one x)
      (condJointPDFGivenX_pos ρ P h hA hcov hrec x y₁ y₂).le
  rw [Real.norm_of_nonneg hnn, standardComplexGaussianInputPDF_def]
  exact (mul_le_mul_of_nonneg_left hq_le (complexGaussianPDF_nonneg 0 zero_le_one x)).trans_eq
    (mul_comm _ _)

/-- **Marginal output law density representation**: under
`channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq`, the pushforward of `equivOutputRV ρ P h` has Lebesgue
density `jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq`. -/
theorem map_equivOutputRV_eq_withDensity
    (ρ P : ℝ) (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    (channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq).map (equivOutputRV ρ P h) =
      volume.withDensity (fun p : ℂ × ℝ ↦
        ENNReal.ofReal
          (jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2))
            := by
  let F : ℂ × ℂ × ℂ × ℝ → ℂ × (ℂ × ℝ) := fun ω ↦ (txInput ω, equivOutputRV ρ P h ω)
  have hF : Measurable F := measurable_txInput.prodMk (measurable_equivOutputRV ρ P h)
  have hout : equivOutputRV ρ P h = Prod.snd ∘ F := rfl
  let gJoint : ℂ × (ℂ × ℝ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (standardComplexGaussianInputPDF p.1 *
      condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2.1 p.2.2)
  have hgJoint : Measurable gJoint :=
    ((continuous_complexGaussianPDF 0 1).measurable.comp measurable_fst).mul
      (measurable_condJointPDFGivenX ρ P h hA hcov hrec) |>.ennreal_ofReal
  let gMarg : ℂ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal
      (jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2)
  have hgMarg : Measurable gMarg :=
    (continuous_jointOutputPDF h hA hcov hrec).measurable.ennreal_ofReal
  rw [hout, ← Measure.map_map measurable_snd hF,
    map_txInput_equivOutputRV_eq_withDensity ρ P h hA hcov hrec]
  refine Measure.ext fun S hS ↦ ?_
  have hwith_S :
      (volume.withDensity (fun p : ℂ × ℝ ↦
        ENNReal.ofReal (jointOutputPDF standardComplexGaussianInputPDF ρ P h
          σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2))) S =
      ∫⁻ p, gMarg p * S.indicator 1 p := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ S <;> simp [gMarg, hp]
  rw [Measure.map_apply measurable_snd hS, hwith_S]
  have hwith_pre :
      (volume.withDensity (fun p : ℂ × (ℂ × ℝ) ↦
        ENNReal.ofReal (standardComplexGaussianInputPDF p.1 *
          condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq p.1 p.2.1 p.2.2)))
        (Prod.snd ⁻¹' S) =
      ∫⁻ p, gJoint p * S.indicator 1 p.2 := by
    rw [withDensity_apply _ (measurable_snd hS), ← lintegral_indicator (measurable_snd hS)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.2 ∈ S <;> simp [gJoint, hp]
  rw [hwith_pre]
  have hK_meas : Measurable (fun p : ℂ × (ℂ × ℝ) ↦ gJoint p * S.indicator 1 p.2) :=
    hgJoint.mul ((measurable_one.indicator hS).comp measurable_snd)
  rw [Measure.volume_eq_prod, lintegral_prod _ hK_meas.aemeasurable,
    lintegral_lintegral_swap hK_meas.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hgy : Measurable (fun x : ℂ ↦ gJoint (x, y)) :=
    measurable_of_uncurry_right (f := fun x y' ↦ gJoint (x, y')) hgJoint y
  dsimp only
  rw [lintegral_mul_const _ hgy]
  congr 1
  dsimp only [gJoint, gMarg]
  have hint_x := integrable_stdInput_mul_condJointGivenX_x ρ P h hA hcov hrec y.1 y.2
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x
    (ae_of_all _ fun x ↦ mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one x)
      (condJointPDFGivenX_pos ρ P h hA hcov hrec x y.1 y.2).le),
    ← jointOutputPDF_eq_integral_condJointPDFGivenX]

private lemma llr_withDensity_ofReal_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hpos : ∀ x, 0 < p x ∧ 0 < q x) :
    MeasureTheory.llr (ν.withDensity fun x ↦ ENNReal.ofReal (p x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) =ᵐ[ν]
      fun x ↦ Real.log (p x) - Real.log (q x) := by
  let fp : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p x)
  let fq : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q x)
  have hfp : Measurable fp := hp.ennreal_ofReal
  have hfq : Measurable fq := hq.ennreal_ofReal
  have : SigmaFinite (ν.withDensity fp) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have : SigmaFinite (ν.withDensity fq) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h1 := Measure.rnDeriv_withDensity_right (ν.withDensity fp) ν hfq.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x).2).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity ν hfp
  filter_upwards [h1, h2] with x hx1 hx2
  obtain ⟨hpx, hqx⟩ := hpos x
  dsimp [MeasureTheory.llr, fp, fq] at hx1 hx2 ⊢
  rw [hx1, hx2, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hqx,
    ENNReal.toReal_ofReal (div_nonneg hpx.le hqx.le), Real.log_div hpx.ne' hqx.ne']

/-- **Exact equivalence of measure-theoretic and integral mutual information (Equations (5)–(6))**:
for $\rho \in [0, 1]$, $P \ge 0$, and positive noise variances, the canonical mutual information
`splittingMutualInfoBits` defined via `InformationTheory.mutualInfoRV` equals
`exactSplittingMutualInfo standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq`. -/
theorem splittingMutualInfoBits_eq_exactSplittingMutualInfo
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      exactSplittingMutualInfo standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq := by
  let P₀ := channelProbSpace σ_A_sq σ_cov_sq σ_rec_sq
  let F : ℂ × ℂ × ℂ × ℝ → ℂ × (ℂ × ℝ) := fun ω ↦ (txInput ω, equivOutputRV ρ P h ω)
  have hF : Measurable F := measurable_txInput.prodMk (measurable_equivOutputRV ρ P h)
  let μ : Measure (ℂ × (ℂ × ℝ)) := P₀.map F
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let fX := standardComplexGaussianInputPDF
  let q := condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq
  let p := jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq
  let fJoint : ℂ × (ℂ × ℝ) → ℝ := fun z ↦ fX z.1 * q z.1 z.2.1 z.2.2
  let fProd : ℂ × (ℂ × ℝ) → ℝ := fun z ↦ fX z.1 * p z.2.1 z.2.2
  have hfX_meas : Measurable fX := (continuous_complexGaussianPDF 0 1).measurable
  have hq_meas : Measurable (fun z : ℂ × (ℂ × ℝ) ↦ q z.1 z.2.1 z.2.2) :=
    measurable_condJointPDFGivenX ρ P h hA hcov hrec
  have hp_meas : Measurable (fun y : ℂ × ℝ ↦ p y.1 y.2) :=
    continuous_jointOutputPDF h hA hcov hrec |>.measurable
  have hfJoint_meas : Measurable fJoint := (hfX_meas.comp measurable_fst).mul hq_meas
  have hfProd_meas : Measurable fProd :=
    (hfX_meas.comp measurable_fst).mul (hp_meas.comp measurable_snd)
  have hμ_eq : μ = volume.withDensity (fun z ↦ ENNReal.ofReal (fJoint z)) :=
    map_txInput_equivOutputRV_eq_withDensity ρ P h hA hcov hrec
  have hμ_fst : μ.fst = volume.withDensity (fun x : ℂ ↦ ENNReal.ofReal (fX x)) := by
    have hcomp : Prod.fst ∘ F = txInput := rfl
    have htx_eq : (txInput : ℂ × ℂ × ℂ × ℝ → ℂ) = Prod.fst := funext txInput_def
    have htx : P₀.map txInput = cnMeasure 1 := by
      dsimp only [P₀]
      rw [htx_eq, channelProbSpace_def, Measure.map_fst_prod, measure_univ, one_smul]
    rw [Measure.fst, Measure.map_map measurable_fst hF, hcomp, htx,
      cnMeasure_eq_withDensity zero_lt_one]
    rfl
  have hμ_snd : μ.snd = volume.withDensity (fun y : ℂ × ℝ ↦ ENNReal.ofReal (p y.1 y.2)) := by
    have hcomp : Prod.snd ∘ F = equivOutputRV ρ P h := rfl
    rw [Measure.snd, Measure.map_map measurable_snd hF, hcomp,
      map_equivOutputRV_eq_withDensity ρ P h hA hcov hrec]
  let ν : Measure (ℂ × (ℂ × ℝ)) := μ.fst.prod μ.snd
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_eq : ν = volume.withDensity (fun z ↦ ENNReal.ofReal (fProd z)) := by
    dsimp only [ν]
    rw [hμ_fst, hμ_snd, prod_withDensity hfX_meas.ennreal_ofReal hp_meas.ennreal_ofReal,
      ← Measure.volume_eq_prod]
    congr 1
    ext z
    exact (ENNReal.ofReal_mul (complexGaussianPDF_nonneg 0 zero_le_one z.1)).symm
  have hpos_all : ∀ z : ℂ × (ℂ × ℝ), 0 < fJoint z ∧ 0 < fProd z := by
    intro ⟨x, y₁, y₂⟩
    have hfX_pos : 0 < fX x := complexGaussianPDF_pos 0 zero_lt_one x
    have hq_pos : 0 < q x y₁ y₂ := condJointPDFGivenX_pos ρ P h hA hcov hrec x y₁ y₂
    have hp_pos : 0 < p y₁ y₂ := by
      have hfac := jointOutputPDF_eq_mul_envCondDensity1D h hρ hP hA hcov hrec y₁ y₂
      dsimp only at hfac
      change p y₁ y₂ = _ at hfac
      rw [hfac]
      have hvV : 0 < P * ‖h‖ ^ 2 + σ_A_sq := by positivity
      have hvY₁ : 0 < ρ * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq := by nlinarith [hρ.1]
      have hvPost : 0 < (P * ‖h‖ ^ 2 + σ_A_sq) * σ_cov_sq /
          (ρ * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq) := by positivity
      exact mul_pos (complexGaussianPDF_pos 0 hvY₁ y₁) (envCondDensity1D_pos hvPost hrec _ _)
    exact ⟨mul_pos hfX_pos hq_pos, mul_pos hfX_pos hp_pos⟩
  have hμ_ac_vol : μ ≪ volume := by
    rw [hμ_eq]
    exact withDensity_absolutelyContinuous volume _
  have hvol_ac_ν : volume ≪ ν := by
    rw [hν_eq]
    exact withDensity_absolutelyContinuous' hfProd_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (hpos_all z).2).ne')
  have hμ_ac_ν : μ ≪ ν := hμ_ac_vol.trans hvol_ac_ν
  have huniv : μ Set.univ = ν Set.univ := by rw [measure_univ, measure_univ]
  have hllr_vol : MeasureTheory.llr μ ν =ᵐ[volume]
      fun z : ℂ × (ℂ × ℝ) ↦ Real.log (q z.1 z.2.1 z.2.2) - Real.log (p z.2.1 z.2.2) := by
    have h1 := llr_withDensity_ofReal_ae volume hfJoint_meas hfProd_meas hpos_all
    rw [← hμ_eq, ← hν_eq] at h1
    filter_upwards [h1] with ⟨x, y₁, y₂⟩ hz
    rw [hz]
    have hfX_pos : 0 < fX x := complexGaussianPDF_pos 0 zero_lt_one x
    have hq_pos : 0 < q x y₁ y₂ := condJointPDFGivenX_pos ρ P h hA hcov hrec x y₁ y₂
    have hp_pos : 0 < p y₁ y₂ := by
      have hfac := jointOutputPDF_eq_mul_envCondDensity1D h hρ hP hA hcov hrec y₁ y₂
      dsimp only at hfac
      change p y₁ y₂ = _ at hfac
      rw [hfac]
      have hvV : 0 < P * ‖h‖ ^ 2 + σ_A_sq := by positivity
      have hvY₁ : 0 < ρ * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq := by nlinarith [hρ.1]
      have hvPost : 0 < (P * ‖h‖ ^ 2 + σ_A_sq) * σ_cov_sq /
          (ρ * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq) := by positivity
      exact mul_pos (complexGaussianPDF_pos 0 hvY₁ y₁) (envCondDensity1D_pos hvPost hrec _ _)
    dsimp only [fJoint, fProd]
    rw [Real.log_mul hfX_pos.ne' hq_pos.ne', Real.log_mul hfX_pos.ne' hp_pos.ne']
    ring
  have hllr_μ : MeasureTheory.llr μ ν =ᵐ[μ]
      fun z : ℂ × (ℂ × ℝ) ↦ Real.log (q z.1 z.2.1 z.2.2) - Real.log (p z.2.1 z.2.2) :=
    hμ_ac_vol.ae_eq hllr_vol
  let T₁ : ℂ × (ℂ × ℝ) → ℝ := fun z ↦ fJoint z * Real.log (q z.1 z.2.1 z.2.2)
  let T₂ : ℂ × (ℂ × ℝ) → ℝ := fun z ↦ fJoint z * Real.log (p z.2.1 z.2.2)
  have hT₁_int : Integrable T₁ volume := by
    obtain ⟨C₁, _, c₁, hc₁, htail⟩ := exists_jointCondDensity3D_le_exp hA hcov hrec
    obtain ⟨C₂, _, hlog⟩ := exists_abs_log_jointCondDensity3D_le hA hcov hrec
    let G : ℝ × ℝ × ℝ → ℝ := fun u ↦
      C₁ * C₂ * ((1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) *
        Real.exp (-c₁ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)))
    have hG_int : Integrable G volume := (integrable_poly_mul_exp_3d' hc₁).const_mul (C₁ * C₂)
    set M := ∫ u : ℝ × ℝ × ℝ, G u
    have hT₁_meas : AEStronglyMeasurable T₁ volume :=
      (hfJoint_meas.mul (Real.measurable_log.comp hq_meas)).aestronglyMeasurable
    rw [Measure.volume_eq_prod] at hT₁_meas ⊢
    rw [integrable_prod_iff hT₁_meas]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · exact (integrable_and_integral_condJointPDFGivenX_mul_log h hρ hA hcov hrec x).1.const_mul
        (fX x) |>.congr (ae_of_all _ fun y ↦ by dsimp only [T₁, fJoint]; ring)
    · refine ((integrable_complexGaussianPDF 0 zero_lt_one).const_mul M).mono'
        hT₁_meas.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
      have hnorm_nn : 0 ≤ ∫ y : ℂ × ℝ, ‖T₁ (x, y)‖ :=
        integral_nonneg fun y ↦ norm_nonneg (T₁ (x, y))
      rw [Real.norm_of_nonneg hnorm_nn]
      set r := Real.sqrt P * ‖h‖ * ‖x‖
      have hr0 : 0 ≤ r := by positivity
      have hint3D := integrable_jointCondDensity3D_mul_log hρ.1 hρ.2 hA hcov hrec hr0
      have hcomp :
          (fun y : ℂ × ℝ ↦ ‖T₁ (x, y)‖) =
          fun y : ℂ × ℝ ↦
            (fun u : ℝ × ℝ × ℝ ↦ fX x * ‖jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u *
              Real.log (jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u)‖)
              (condTransform3D ρ r x y) := by
        ext ⟨y₁, y₂⟩
        simp only [condTransform3D_apply, T₁, fJoint, q]
        have hfX_nn : 0 ≤ fX x := by
          dsimp only [fX]
          rw [standardComplexGaussianInputPDF_def]
          exact complexGaussianPDF_nonneg 0 zero_le_one x
        rw [mul_assoc, norm_mul, Real.norm_of_nonneg hfX_nn,
          condJointPDFGivenX_eq_jointCondDensity3D h hA hcov x y₁ y₂]
      rw [hcomp, (measurePreserving_condTransform3D ρ r x).integral_comp'
        (fun u : ℝ × ℝ × ℝ ↦ fX x * ‖jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u *
          Real.log (jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u)‖),
        integral_const_mul]
      have hbd3D :
          (∫ u : ℝ × ℝ × ℝ, ‖jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u *
            Real.log (jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u)‖) ≤ M := by
        refine integral_mono hint3D.norm hG_int fun u ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jointCondDensity3D_pos hA hcov hrec u)]
        exact (mul_le_mul (htail ρ hρ r hr0 u) (hlog ρ hρ r hr0 u)
          (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [G]; ring)
      exact (mul_le_mul_of_nonneg_left hbd3D (complexGaussianPDF_nonneg 0 zero_le_one x)).trans_eq
        (mul_comm _ _)
  have hT₂_int : Integrable T₂ volume := by
    have hT₂_meas : AEStronglyMeasurable T₂ volume :=
      (hfJoint_meas.mul ((Real.measurable_log.comp hp_meas).comp
        measurable_snd)).aestronglyMeasurable
    rw [Measure.volume_eq_prod] at hT₂_meas ⊢
    rw [integrable_prod_iff' hT₂_meas]
    refine ⟨ae_of_all _ fun y ↦
      (integrable_stdInput_mul_condJointGivenX_x ρ P h hA hcov hrec y.1 y.2).mul_const
        (Real.log (p y.1 y.2)), ?_⟩
    have hnorm_eq : (fun y : ℂ × ℝ ↦ ∫ x : ℂ, ‖T₂ (x, y)‖) =
        fun y : ℂ × ℝ ↦ ‖p y.1 y.2 * Real.log (p y.1 y.2)‖ := by
      ext ⟨y₁, y₂⟩
      have hpt : (fun x : ℂ ↦ ‖T₂ (x, (y₁, y₂))‖) =
          fun x : ℂ ↦ fJoint (x, (y₁, y₂)) * |Real.log (p y₁ y₂)| := by
        ext x
        dsimp only [T₂]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos_all (x, (y₁, y₂))).1]
      rw [hpt, integral_mul_const]
      have hint_p : (∫ x : ℂ, fJoint (x, (y₁, y₂))) = p y₁ y₂ := by
        dsimp only [fJoint, p]
        exact (jointOutputPDF_eq_integral_condJointPDFGivenX fX ρ P h
          σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂).symm
      have hp_pos : 0 < p y₁ y₂ :=
        pos_of_mul_pos_right (hpos_all (0, (y₁, y₂))).2 (complexGaussianPDF_nonneg 0 zero_le_one 0)
      rw [hint_p, Real.norm_eq_abs, abs_mul]
      dsimp only
      rw [abs_of_pos hp_pos]
    rw [hnorm_eq]
    exact (integrable_jointOutputPDF_mul_log h hρ hP hA hcov hrec).norm
  have hI1 : ∫ z : ℂ × (ℂ × ℝ), T₁ z =
      -Real.log 2 *
        condOutputDiffEntropyBits standardComplexGaussianInputPDF
          ρ P h σ_A_sq σ_cov_sq σ_rec_sq := by
    have hT₁' : Integrable T₁ (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, integral_prod T₁ hT₁', condOutputDiffEntropyBits_def]
    have hinner : ∀ x : ℂ,
        (∫ y : ℂ × ℝ, T₁ (x, y)) =
          -Real.log 2 * -(∫ y₁ : ℂ, ∫ y₂ : ℝ,
            fX x * q x y₁ y₂ * Real.logb 2 (q x y₁ y₂)) := by
      intro x
      obtain ⟨hint_x, _⟩ :=
        integrable_and_integral_condJointPDFGivenX_mul_log h hρ hA hcov hrec x
      have hrew1 : (fun y : ℂ × ℝ ↦ T₁ (x, y)) =
          fun y : ℂ × ℝ ↦ fX x * (q x y.1 y.2 * Real.log (q x y.1 y.2)) := by
        ext ⟨y₁, y₂⟩
        dsimp only [T₁, fJoint]
        ring
      have hrew2 : (fun y : ℂ × ℝ ↦ fX x * q x y.1 y.2 * Real.logb 2 (q x y.1 y.2)) =
          fun y : ℂ × ℝ ↦ (fX x / Real.log 2) * (q x y.1 y.2 * Real.log (q x y.1 y.2)) := by
        ext ⟨y₁, y₂⟩
        simp only [Real.logb]
        ring
      have hint_x2 : Integrable (fun y : ℂ × ℝ ↦
          fX x * q x y.1 y.2 * Real.logb 2 (q x y.1 y.2)) (volume.prod volume) := by
        rw [hrew2, ← Measure.volume_eq_prod]
        exact hint_x.const_mul _
      rw [hrew1, integral_const_mul, ← integral_prod _ hint_x2, hrew2,
        ← Measure.volume_eq_prod, integral_const_mul]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    simp_rw [hinner, integral_const_mul, integral_neg]
    rfl
  have hI2 : ∫ z : ℂ × (ℂ × ℝ), T₂ z =
      -Real.log 2 *
        outputDiffEntropyBits standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq := by
    have hT₂' : Integrable T₂ (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, integral_prod_symm T₂ hT₂']
    have hinner : ∀ y : ℂ × ℝ, (∫ x : ℂ, T₂ (x, y)) = p y.1 y.2 * Real.log (p y.1 y.2) := by
      intro ⟨y₁, y₂⟩
      dsimp only [T₂, fJoint]
      rw [integral_mul_const,
        ← jointOutputPDF_eq_integral_condJointPDFGivenX fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂]
    simp_rw [hinner]
    have hint_out := integrable_jointOutputPDF_mul_log h hρ hP hA hcov hrec
    have hint_out' : Integrable (fun y : ℂ × ℝ ↦ p y.1 y.2 * Real.log (p y.1 y.2))
        (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, integral_prod _ hint_out', integral_integral_swap hint_out',
      outputDiffEntropyBits_def]
    have hrew : ∀ y₂ : ℝ, ∀ y₁ : ℂ,
        jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ *
          Real.logb 2
            (jointOutputPDF standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂) =
        (Real.log 2)⁻¹ * (p y₁ y₂ * Real.log (p y₁ y₂)) := by
      intro y₂ y₁
      simp only [Real.logb, p, fX]
      ring
    simp_rw [hrew, integral_const_mul]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
  rw [splittingMutualInfoBits_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfo_def]
  change (InformationTheory.klDiv μ ν).toReal / Real.log 2 = _
  rw [InformationTheory.toReal_klDiv_of_measure_eq hμ_ac_ν huniv, integral_congr_ae hllr_μ, hμ_eq,
    integral_withDensity_eq_integral_toReal_smul hfJoint_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsub_eq :
      (fun z : ℂ × (ℂ × ℝ) ↦
        (ENNReal.ofReal (fJoint z)).toReal •
          (Real.log (q z.1 z.2.1 z.2.2) - Real.log (p z.2.1 z.2.2))) =
      fun z : ℂ × (ℂ × ℝ) ↦ T₁ z - T₂ z := by
    ext z
    rw [ENNReal.toReal_ofReal (hpos_all z).1.le, smul_eq_mul]
    dsimp only [T₁, T₂]
    ring
  rw [hsub_eq, integral_sub hT₁_int hT₂_int, hI1, hI2, exactSplittingMutualInfo_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  ring

/-- **Exact finite-SNR differential entropy decomposition of the splitting receiver mutual
information**:
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2) =
\frac{1}{\ln 2}\Bigl(\ln(\pi e v_{Y_1}) +
\int_{\mathbb{C}} f_{\mathcal{CN}(0, 1)}(z)\,
\mathrm{envCondEntropy1D}(\rho, v_{\mathrm{post}}, \sigma_{\mathrm{rec}}^2,
\mathrm{radScale}\,\|z\|)\,\mathrm{d}z\Bigr) -
\frac{1}{\ln 2}\int_{\mathbb{C}} f_{\mathcal{CN}(0, 1)}(x)\,
\mathrm{jointCondEntropy3D}(\rho, \sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2,
\sigma_{\mathrm{rec}}^2, \sqrt{P}\|\tilde{h}\|\|x\|)\,\mathrm{d}x$. -/
theorem splittingMutualInfoBits_eq_entropy_decomposition
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hP : 0 ≤ P)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    let vV := P * ‖h‖ ^ 2 + σ_A_sq
    let vY₁ := ρ * vV + σ_cov_sq
    let vPost := vV * σ_cov_sq / vY₁
    let radScale := Real.sqrt ρ * vV / Real.sqrt vY₁
    splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      (Real.log (Real.pi * Real.exp 1 * vY₁) +
        ∫ z : ℂ, complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) / Real.log 2 -
      (∫ x : ℂ, complexGaussianPDF 0 1 x *
        jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq
          (Real.sqrt P * ‖h‖ * ‖x‖)) / Real.log 2 := by
  intro vV vY₁ vPost radScale
  rw [splittingMutualInfoBits_eq_exactSplittingMutualInfo h hρ hP hA hcov hrec,
    exactSplittingMutualInfo_def,
    outputDiffEntropyBits_eq_add_integral_envCondEntropy1D h hρ hP hA hcov hrec,
    condOutputDiffEntropyBits_eq_integral_jointCondEntropy3D h hρ hA hcov hrec]

end Papers.arxiv_2203_00909
