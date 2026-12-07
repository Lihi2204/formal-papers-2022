module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v2), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00586.CharacteristicFunction
public import Papers.arxiv_2205_00586.MaximumLikelihoodAndFRFT

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Seven-Parameter GTS Maximum Likelihood Regularity, Positivity, and FRFT Convergence

Formalization under standard Lean axioms of the 7-parameter Generalized Tempered Stable (GTS)
maximum-likelihood estimation framework, $C^2$ parameter regularity of the Fourier-inversion
probability density on the open smooth infinite-activity domain, discharged score/Hessian and
second-order necessary optimality conditions, strict origin and neighborhood positivity of the
canonical symmetric GTS benchmark density, and Fractional Fourier Transform (FRFT) quadrature
density convergence from Section 3.2 and Section 4 of A. H. Nzokem and V. T. Montshiwa,
*Fitting Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach*
(`arXiv:2205.00586v2`).

## Main declarations

- **7-parameter GTS likelihood, score, Hessian, and Newton--Raphson iteration**:
  `gtsParamDensity`, `gtsParamDensity_def`, `gtsParamDensity_toFin7`, `gtsParamDensity_nonneg`,
  `gtsLikelihood`, `gtsLikelihood_def`, `gtsLikelihood_toFin7`, `gtsLogLikelihood`,
  `gtsLogLikelihood_def`, `exp_gtsLogLikelihood`, `gtsScoreVec`, `gtsScoreVec_def`,
  `gtsHessianMat`, `gtsHessianMat_def`, `gtsNewtonRaphsonStep`, `gtsNewtonRaphsonStep_def`,
  `gtsNewtonRaphsonSeq`, `gtsNewtonRaphsonSeq_def`, `gtsNewtonRaphsonStep_eq_self_iff`.
- **Smooth GTS parameter domain and $C^2$ regularity**: `gtsSmoothDomain`, `gtsSmoothDomain_def`,
  `mem_gtsSmoothDomain_iff`, `isOpen_gtsSmoothDomain`, `GTSParams.toFin7_mem_gtsSmoothDomain`,
  `contDiffAt_gtsParamDensity`, `contDiffOn_gtsParamDensity`,
  `partialParam_gtsLogLikelihood_eq_gtsScoreVec`, `partialParam_gtsScore_eq_gtsHessianMat`,
  `isSymm_gtsHessianMat`, `gtsSecondOrderNecessary_of_isLocalMax`.
- **FRFT quadrature convergence for GTS densities**: `tendsto_truncatedGtsCharExpIntegral_atTop`,
  `exists_frftDensityGrid_tendsto_gtsDensity`, `GTSParams.exists_frftDensityGrid_tendsto_density`,
  `GTSParams.exists_frftDensityGrid_charExpRaw_tendsto_density`, `witness_gts_frft_empirical_fits`.
- **Strict GTS density positivity and intended-domain ML witness**:
  `gtsDensity_symmetricHalf_zero_pos`, `exists_nhds_zero_gtsDensity_symmetricHalf_pos`,
  `witness_gts_mle_regularity_and_positivity`.

## Source correspondence

- `arXiv:2205.00586v2`, Section 3.2, Eq. (3.2): `gtsParamDensity`,
  `gtsLikelihood`, `gtsLogLikelihood`, `exp_gtsLogLikelihood`, `gtsDensity_symmetricHalf_zero_pos`,
  `exists_nhds_zero_gtsDensity_symmetricHalf_pos`.
- `arXiv:2205.00586v2`, Section 3.2, Eq. (3.3)--Eq. (3.5): `gtsSmoothDomain`,
  `contDiffAt_gtsParamDensity`, `contDiffOn_gtsParamDensity`,
  `gtsScoreVec`, `gtsHessianMat`, `partialParam_gtsLogLikelihood_eq_gtsScoreVec`,
  `partialParam_gtsScore_eq_gtsHessianMat`, `isSymm_gtsHessianMat`,
  `gtsSecondOrderNecessary_of_isLocalMax`.
- `arXiv:2205.00586v2`, Section 3.2, Eq. (3.6): `gtsNewtonRaphsonStep`,
  `gtsNewtonRaphsonSeq`, `gtsNewtonRaphsonStep_eq_self_iff`.
- `arXiv:2205.00586v2`, Section 3.2 & Section 4, Table 2:
  `tendsto_truncatedGtsCharExpIntegral_atTop`, `exists_frftDensityGrid_tendsto_gtsDensity`,
  `GTSParams.exists_frftDensityGrid_tendsto_density`,
  `GTSParams.exists_frftDensityGrid_charExpRaw_tendsto_density`,
  `witness_gts_frft_empirical_fits`, `witness_gts_mle_regularity_and_positivity`.
-/

public section

noncomputable section

open scoped BigOperators ContDiff ProbabilityTheory Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2205_00586

/-! ### Seven-Parameter GTS Likelihood, Score, Hessian, and Smooth Domain -/

/-- Parametric GTS Fourier-inversion density $f(x, V)$ at
$V = (\mu, \beta_+, \beta_-, \alpha_+, \alpha_-, \lambda_+, \lambda_-) \in \mathbb{R}^7$. -/
def gtsParamDensity (x : ℝ) (V : Fin 7 → ℝ) : ℝ :=
  gtsDensity (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) x

theorem gtsParamDensity_def (x : ℝ) (V : Fin 7 → ℝ) :
    gtsParamDensity x V = gtsDensity (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) x := by
  rfl

/-- Evaluation of `gtsParamDensity` at `p.toFin7` recovers `p.density`. -/
@[simp, grind =] theorem gtsParamDensity_toFin7 (p : GTSParams) (x : ℝ) :
    gtsParamDensity x p.toFin7 = p.density x := by
  rw [gtsParamDensity_def, GTSParams.density_def, p.toFin7_zero, p.toFin7_one, p.toFin7_two,
    p.toFin7_three, p.toFin7_four, p.toFin7_five, p.toFin7_six]

/-- Nonnegativity of `gtsParamDensity` across the interior GTS parameter domain. -/
theorem gtsParamDensity_nonneg (x : ℝ) {V : Fin 7 → ℝ} (hV : V ∈ gtsInteriorDomain) :
    0 ≤ gtsParamDensity x V := by
  have : IsProbabilityMeasure (gtsMeasure (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6)) :=
    isProbabilityMeasure_gtsMeasure (V 0) hV.1 hV.2.1 hV.2.2.1.le hV.2.2.2.1.le
      hV.2.2.2.2.1 hV.2.2.2.2.2
  rw [gtsParamDensity_def, gtsDensity_def]
  exact Measure.charFunDensity_nonneg x

/-- Sample likelihood $L(x, V) = \prod_{i=1}^m f_{\mathrm{GTS}}(x_i, V)$ for the GTS family. -/
def gtsLikelihood {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) : ℝ := likelihood gtsParamDensity x V

theorem gtsLikelihood_def {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) :
    gtsLikelihood x V = likelihood gtsParamDensity x V := by
  rfl

/-- Evaluation of `gtsLikelihood` at `p.toFin7` equals the sample product of `p.density`. -/
@[simp, grind =] theorem gtsLikelihood_toFin7 {m : ℕ} (p : GTSParams) (x : Fin m → ℝ) :
    gtsLikelihood x p.toFin7 = ∏ i : Fin m, p.density (x i) := by
  rw [gtsLikelihood_def, likelihood_def]
  simp only [gtsParamDensity_toFin7]

/-- Sample log-likelihood $l(x, V) = \sum_{i=1}^m \log f_{\mathrm{GTS}}(x_i, V)$. -/
def gtsLogLikelihood {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) : ℝ :=
  logLikelihood gtsParamDensity x V

theorem gtsLogLikelihood_def {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) :
    gtsLogLikelihood x V = logLikelihood gtsParamDensity x V := by
  rfl

/-- Exponential of `gtsLogLikelihood` recovers `gtsLikelihood` at positive GTS densities. -/
theorem exp_gtsLogLikelihood {m : ℕ} {x : Fin m → ℝ} {V : Fin 7 → ℝ}
    (hpos : ∀ i, 0 < gtsParamDensity (x i) V) :
    Real.exp (gtsLogLikelihood x V) = gtsLikelihood x V := exp_logLikelihood hpos

/-- Seven-dimensional GTS score vector $I'(x, V) \in \mathbb{R}^7$. -/
def gtsScoreVec {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) : Fin 7 → ℝ :=
  scoreVec gtsParamDensity x V

theorem gtsScoreVec_def {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) :
    gtsScoreVec x V = scoreVec gtsParamDensity x V := by
  rfl

/-- $7 \times 7$ GTS log-likelihood Hessian matrix $I''(x, V)$. -/
def gtsHessianMat {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  hessianMat gtsParamDensity x V

theorem gtsHessianMat_def {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) :
    gtsHessianMat x V = hessianMat gtsParamDensity x V := by
  rfl

/-- Single Newton--Raphson update $V - I''(x, V)^{-1} I'(x, V)$ on `gtsLogLikelihood`. -/
def gtsNewtonRaphsonStep {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) : Fin 7 → ℝ :=
  newtonRaphsonStep gtsParamDensity x V

theorem gtsNewtonRaphsonStep_def {m : ℕ} (x : Fin m → ℝ) (V : Fin 7 → ℝ) :
    gtsNewtonRaphsonStep x V = newtonRaphsonStep gtsParamDensity x V := by
  rfl

/-- Iterated Newton--Raphson sequence $V^{(n)}$ on `gtsLogLikelihood` starting from $V_0$. -/
def gtsNewtonRaphsonSeq {m : ℕ} (x : Fin m → ℝ) (V₀ : Fin 7 → ℝ) : ℕ → (Fin 7 → ℝ) :=
  newtonRaphsonSeq gtsParamDensity x V₀

theorem gtsNewtonRaphsonSeq_def {m : ℕ} (x : Fin m → ℝ) (V₀ : Fin 7 → ℝ) :
    gtsNewtonRaphsonSeq x V₀ = newtonRaphsonSeq gtsParamDensity x V₀ := by
  rfl

/-- Fixed-point characterization of `gtsNewtonRaphsonStep` at nonsingular GTS Hessians. -/
theorem gtsNewtonRaphsonStep_eq_self_iff {m : ℕ} {x : Fin m → ℝ} {V : Fin 7 → ℝ}
    (hdet : (gtsHessianMat x V).det ≠ 0) :
    gtsNewtonRaphsonStep x V = V ↔ gtsScoreVec x V = 0 := newtonRaphsonStep_eq_self_iff hdet

/-- Open infinite-activity non-zero-index GTS parameter domain in $\mathbb{R}^7$:
$\beta_\pm \in (-\infty, 1) \setminus \{0\}$, $\alpha_\pm > 0$, $\lambda_\pm > 0$, and
$\beta_+ > 0 \lor \beta_- > 0$. -/
def gtsSmoothDomain : Set (Fin 7 → ℝ) :=
  {V | V ∈ gtsInteriorDomain ∧ V 1 ≠ 0 ∧ V 2 ≠ 0 ∧ (0 < V 1 ∨ 0 < V 2)}

theorem gtsSmoothDomain_def :
    gtsSmoothDomain =
      {V | V ∈ gtsInteriorDomain ∧ V 1 ≠ 0 ∧ V 2 ≠ 0 ∧ (0 < V 1 ∨ 0 < V 2)} := by
  rfl

@[grind =] theorem mem_gtsSmoothDomain_iff {V : Fin 7 → ℝ} :
    V ∈ gtsSmoothDomain ↔ V ∈ gtsInteriorDomain ∧ V 1 ≠ 0 ∧ V 2 ≠ 0 ∧ (0 < V 1 ∨ 0 < V 2) := by
  rfl

/-- The smooth GTS parameter domain `gtsSmoothDomain` is an open subset of `Fin 7 → ℝ`. -/
theorem isOpen_gtsSmoothDomain : IsOpen gtsSmoothDomain := by
  rw [gtsSmoothDomain_def]
  exact isOpen_gtsInteriorDomain.inter
    (((continuous_apply 1).isOpen_preimage _ isOpen_compl_singleton).inter
      (((continuous_apply 2).isOpen_preimage _ isOpen_compl_singleton).inter
        (((continuous_apply 1).isOpen_preimage _ isOpen_Ioi).union
          ((continuous_apply 2).isOpen_preimage _ isOpen_Ioi))))

/-- Any `GTSParams` with nonzero stability indices, strictly positive scale intensities, and at
least one positive stability index maps into `gtsSmoothDomain`. -/
theorem GTSParams.toFin7_mem_gtsSmoothDomain {p : GTSParams}
    (hβPos0 : p.βPos ≠ 0) (hβNeg0 : p.βNeg ≠ 0)
    (hαPos : 0 < p.αPos) (hαNeg : 0 < p.αNeg)
    (hact : 0 < p.βPos ∨ 0 < p.βNeg) :
    p.toFin7 ∈ gtsSmoothDomain :=
  mem_gtsSmoothDomain_iff.mpr ⟨p.toFin7_mem_gtsInteriorDomain hαPos hαNeg, hβPos0, hβNeg0, hact⟩

/-! ### $C^2$ Parameter Regularity of `gtsParamDensity` -/

section RegularityHelpers

private lemma ne_zero_of_re_pos' {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma slitPlane_of_re_pos' {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

private lemma isOpen_gammaSmoothSet : IsOpen {z : ℂ | -1 < z.re ∧ z ≠ 0} :=
  (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).inter isOpen_compl_singleton

private lemma differentiableOn_gamma_smoothSet :
    DifferentiableOn ℂ Complex.Gamma {z : ℂ | -1 < z.re ∧ z ≠ 0} := by
  intro z ⟨hre, hz0⟩
  refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
  rcases m with _ | k
  · exact hz0 (by simpa using hm)
  · have hre_eq := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre_eq
    have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    linarith

private lemma contDiffAt_gamma_of_re {z : ℂ} (hre : -1 < z.re) (hz : z ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℂ n Complex.Gamma z :=
  (differentiableOn_gamma_smoothSet.contDiffOn isOpen_gammaSmoothSet).contDiffAt
    (isOpen_gammaSmoothSet.mem_nhds ⟨hre, hz⟩)

private def cproj (j : Fin 7) : (Fin 7 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj j

private def toComplexVec : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

private lemma toComplexVec_apply (W : Fin 7 → ℝ) (j : Fin 7) :
    toComplexVec W j = (W j : ℂ) := by rfl

private lemma norm_toComplexVec (U : Fin 7 → ℝ) : ‖toComplexVec U‖ = ‖U‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr fun j ↦ ?_
    rw [toComplexVec_apply, Complex.norm_real]
    exact norm_le_pi_norm U j
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (toComplexVec U))).mpr fun j ↦ ?_
    rw [← Complex.norm_real, ← toComplexVec_apply]
    exact norm_le_pi_norm (toComplexVec U) j

private def gtsComplexDomain : Set (Fin 7 → ℂ) :=
  {Z | (Z 1).re < 1 ∧ Z 1 ≠ 0 ∧ (Z 2).re < 1 ∧ Z 2 ≠ 0 ∧ 0 < (Z 5).re ∧ 0 < (Z 6).re}

private lemma isOpen_gtsComplexDomain : IsOpen gtsComplexDomain :=
  ((Complex.continuous_re.comp (continuous_apply 1)).isOpen_preimage _ isOpen_Iio).inter
    (((continuous_apply 1).isOpen_preimage _ isOpen_compl_singleton).inter
      (((Complex.continuous_re.comp (continuous_apply 2)).isOpen_preimage _ isOpen_Iio).inter
        (((continuous_apply 2).isOpen_preimage _ isOpen_compl_singleton).inter
          (((Complex.continuous_re.comp (continuous_apply 5)).isOpen_preimage _ isOpen_Ioi).inter
            ((Complex.continuous_re.comp (continuous_apply 6)).isOpen_preimage _ isOpen_Ioi)))))

private lemma toComplexVec_mem_gtsComplexDomain {V : Fin 7 → ℝ} (hV : V ∈ gtsSmoothDomain) :
    toComplexVec V ∈ gtsComplexDomain := by
  rw [mem_gtsSmoothDomain_iff] at hV
  refine ⟨by simp [toComplexVec_apply, hV.1.1], ?_, by simp [toComplexVec_apply, hV.1.2.1], ?_,
    by simp [toComplexVec_apply, hV.1.2.2.2.2.1], by simp [toComplexVec_apply, hV.1.2.2.2.2.2]⟩
  · exact Complex.ofReal_ne_zero.mpr hV.2.1
  · exact Complex.ofReal_ne_zero.mpr hV.2.2.1

private def gtsCharExpComplex (Z : Fin 7 → ℂ) (ξ : ℝ) : ℂ :=
  Complex.I * Z 0 * ξ +
    Z 3 * Complex.Gamma (-Z 1) * ((Z 5 - Complex.I * ξ) ^ (Z 1) - (Z 5) ^ (Z 1)) +
    Z 4 * Complex.Gamma (-Z 2) * ((Z 6 + Complex.I * ξ) ^ (Z 2) - (Z 6) ^ (Z 2))

private lemma gtsCharExpComplex_toComplexVec (W : Fin 7 → ℝ) (ξ : ℝ) :
    gtsCharExpComplex (toComplexVec W) ξ =
      gtsCharExpRaw (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6) ξ := by
  rw [gtsCharExpRaw_def]
  simp [gtsCharExpComplex, toComplexVec]

private lemma contDiffAt_complex_cpow_term (j k : Fin 7) (c : ℂ) (hc : c.re = 0)
    {Z : Fin 7 → ℂ} (hre : 0 < (Z j).re) :
    ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ (Z' j + c) ^ (Z' k)) Z := by
  have hopen : IsOpen {Z' : Fin 7 → ℂ | 0 < (Z' j).re} :=
    (Complex.continuous_re.comp (continuous_apply j)).isOpen_preimage _ isOpen_Ioi
  have hev : (fun Z' : Fin 7 → ℂ ↦ (Z' j + c) ^ (Z' k)) =ᶠ[𝓝 Z]
      fun Z' ↦ Complex.exp (Complex.log (Z' j + c) * Z' k) := by
    filter_upwards [hopen.mem_nhds hre] with Z' hZ'
    exact Complex.cpow_def_of_ne_zero
      (ne_zero_of_re_pos' (z := Z' j + c) (by rw [Complex.add_re, hc, add_zero]; exact hZ'))
      (Z' k)
  have hbase : ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ Z' j + c) Z :=
    (cproj j).contDiff.contDiffAt.add contDiffAt_const
  have hlog0 : ContDiffAt ℂ 2 Complex.log (Z j + c) :=
    Complex.contDiffAt_log (slitPlane_of_re_pos' (z := Z j + c)
      (by rw [Complex.add_re, hc, add_zero]; exact hre))
  have hlog : ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ Complex.log (Z' j + c)) Z :=
    ContDiffAt.comp (g := Complex.log) Z hlog0 hbase
  have hexp : ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ Complex.exp (Complex.log (Z' j + c) * Z' k)) Z :=
    Complex.contDiff_exp.contDiffAt.comp Z (hlog.mul (cproj k).contDiff.contDiffAt)
  exact hexp.congr_of_eventuallyEq hev

private lemma contDiffOn_gtsCharExpComplex (ξ : ℝ) :
    ContDiffOn ℂ 2 (fun Z ↦ gtsCharExpComplex Z ξ) gtsComplexDomain := by
  intro Z hZ
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 : ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ Complex.I * Z' 0 * (ξ : ℂ)) Z :=
    (contDiffAt_const.mul (cproj 0).contDiff.contDiffAt).mul contDiffAt_const
  have hΓ1 : ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ Complex.Gamma (-Z' 1)) Z :=
    (contDiffAt_gamma_of_re (by simp; linarith [hZ.1]) (neg_ne_zero.mpr hZ.2.1)).comp Z
      (cproj 1).contDiff.contDiffAt.neg
  have hΓ2 : ContDiffAt ℂ 2 (fun Z' : Fin 7 → ℂ ↦ Complex.Gamma (-Z' 2)) Z :=
    (contDiffAt_gamma_of_re (by simp; linarith [hZ.2.2.1]) (neg_ne_zero.mpr hZ.2.2.2.1)).comp Z
      (cproj 2).contDiff.contDiffAt.neg
  have hp1 := contDiffAt_complex_cpow_term 5 1 (-(Complex.I * ξ)) (by simp) hZ.2.2.2.2.1
  have hp10 := contDiffAt_complex_cpow_term 5 1 0 (by simp) hZ.2.2.2.2.1
  have hp2 := contDiffAt_complex_cpow_term 6 2 (Complex.I * ξ) (by simp) hZ.2.2.2.2.2
  have hp20 := contDiffAt_complex_cpow_term 6 2 0 (by simp) hZ.2.2.2.2.2
  simp only [add_zero, ← sub_eq_add_neg] at hp1 hp10 hp20
  have ht1 := ((cproj 3).contDiff.contDiffAt.mul hΓ1).mul (hp1.sub hp10)
  have ht2 := ((cproj 4).contDiff.contDiffAt.mul hΓ2).mul (hp2.sub hp20)
  exact (h0.add ht1).add ht2

private lemma contDiffAt_joint_cpow_term (j k : Fin 7) (sgn : ℝ)
    {p : (Fin 7 → ℝ) × ℝ} (hre : 0 < p.1 j) :
    ContDiffAt ℝ 2
      (fun q : (Fin 7 → ℝ) × ℝ ↦
        ((q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) ^ (q.1 k : ℂ)) p := by
  have hopen : IsOpen {q : (Fin 7 → ℝ) × ℝ | 0 < q.1 j} :=
    ((continuous_apply j).comp continuous_fst).isOpen_preimage _ isOpen_Ioi
  have hev : (fun q : (Fin 7 → ℝ) × ℝ ↦
      ((q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) ^ (q.1 k : ℂ)) =ᶠ[𝓝 p]
      fun q ↦ Complex.exp
        (Complex.log ((q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) * (q.1 k : ℂ)) := by
    filter_upwards [hopen.mem_nhds hre] with q hq
    exact Complex.cpow_def_of_ne_zero (ne_zero_of_re_pos'
      (z := (q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) (by simp [Complex.mul_re, hq]))
      (q.1 k : ℂ)
  let L_fst (idx : Fin 7) : (Fin 7 → ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj idx).comp
      (ContinuousLinearMap.fst ℝ (Fin 7 → ℝ) ℝ))
  let L_snd : (Fin 7 → ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (Fin 7 → ℝ) ℝ)
  have hbase : ContDiffAt ℝ 2
      (fun q : (Fin 7 → ℝ) × ℝ ↦ (q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) p := by
    have hlin : (fun q : (Fin 7 → ℝ) × ℝ ↦ (q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) =
        fun q ↦ L_fst j q + (Complex.I * sgn) * L_snd q := by
      ext q; simp [L_fst, L_snd]; ring
    rw [hlin]
    exact (L_fst j).contDiff.contDiffAt.add (contDiffAt_const.mul L_snd.contDiff.contDiffAt)
  have hlog0 : ContDiffAt ℝ 2 Complex.log
      ((p.1 j : ℂ) + Complex.I * ((sgn * p.2 : ℝ) : ℂ)) :=
    (Complex.contDiffAt_log (n := 2) (slitPlane_of_re_pos'
      (z := (p.1 j : ℂ) + Complex.I * ((sgn * p.2 : ℝ) : ℂ))
      (by simp [Complex.mul_re, hre]))).restrict_scalars ℝ
  have hlog : ContDiffAt ℝ 2
      (fun q : (Fin 7 → ℝ) × ℝ ↦
        Complex.log ((q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ))) p :=
    ContDiffAt.comp (g := Complex.log) p hlog0 hbase
  have hexp : ContDiffAt ℝ 2
      (fun q : (Fin 7 → ℝ) × ℝ ↦ Complex.exp
        (Complex.log ((q.1 j : ℂ) + Complex.I * ((sgn * q.2 : ℝ) : ℂ)) * (q.1 k : ℂ))) p :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp p
      (hlog.mul (L_fst k).contDiff.contDiffAt)
  exact hexp.congr_of_eventuallyEq hev

private def gtsFourierIntegrand (x₀ : ℝ) (W : Fin 7 → ℝ) (ξ : ℝ) : ℂ :=
  Complex.exp (-(↑ξ * ↑x₀ * Complex.I)) *
    Complex.exp (gtsCharExpRaw (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6) ξ)

private lemma contDiffOn_gtsFourierIntegrand_uncurry (x₀ : ℝ) :
    ContDiffOn ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ ↦ gtsFourierIntegrand x₀ q.1 q.2)
      (gtsSmoothDomain ×ˢ Set.univ) := by
  rintro p ⟨hp, _⟩
  rw [mem_gtsSmoothDomain_iff] at hp
  refine ContDiffAt.contDiffWithinAt ?_
  let L_fst (idx : Fin 7) : (Fin 7 → ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj idx).comp
      (ContinuousLinearMap.fst ℝ (Fin 7 → ℝ) ℝ))
  let L_snd : (Fin 7 → ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (Fin 7 → ℝ) ℝ)
  have hphase : ContDiffAt ℝ 2
      (fun q : (Fin 7 → ℝ) × ℝ ↦ Complex.exp (-(↑q.2 * ↑x₀ * Complex.I))) p :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp p
      ((L_snd.contDiff.contDiffAt.mul contDiffAt_const).mul contDiffAt_const).neg
  have h0 : ContDiffAt ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ ↦ Complex.I * (q.1 0 : ℂ) * (q.2 : ℂ)) p :=
    (contDiffAt_const.mul (L_fst 0).contDiff.contDiffAt).mul L_snd.contDiff.contDiffAt
  have hΓ1 : ContDiffAt ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ ↦ Complex.Gamma (-(q.1 1 : ℂ))) p :=
    ((contDiffAt_gamma_of_re (n := 2) (by simp; linarith [hp.1.1])
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.2.1))).restrict_scalars ℝ).comp p
        (L_fst 1).contDiff.contDiffAt.neg
  have hΓ2 : ContDiffAt ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ ↦ Complex.Gamma (-(q.1 2 : ℂ))) p :=
    ((contDiffAt_gamma_of_re (n := 2) (by simp; linarith [hp.1.2.1])
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.2.2.1))).restrict_scalars ℝ).comp p
        (L_fst 2).contDiff.contDiffAt.neg
  have hp1 := contDiffAt_joint_cpow_term 5 1 (-1) hp.1.2.2.2.2.1
  have hp10 := contDiffAt_joint_cpow_term 5 1 0 hp.1.2.2.2.2.1
  have hp2 := contDiffAt_joint_cpow_term 6 2 1 hp.1.2.2.2.2.2
  have hp20 := contDiffAt_joint_cpow_term 6 2 0 hp.1.2.2.2.2.2
  have hraw : ContDiffAt ℝ 2
      (fun q : (Fin 7 → ℝ) × ℝ ↦
        gtsCharExpRaw (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) (q.1 5) (q.1 6) q.2) p := by
    have heq : (fun q : (Fin 7 → ℝ) × ℝ ↦
        gtsCharExpRaw (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) (q.1 5) (q.1 6) q.2) =
        fun q ↦ Complex.I * (q.1 0 : ℂ) * (q.2 : ℂ) +
          (q.1 3 : ℂ) * Complex.Gamma (-(q.1 1 : ℂ)) *
            (((q.1 5 : ℂ) + Complex.I * (((-1 : ℝ) * q.2 : ℝ) : ℂ)) ^ (q.1 1 : ℂ) -
              ((q.1 5 : ℂ) + Complex.I * ((0 * q.2 : ℝ) : ℂ)) ^ (q.1 1 : ℂ)) +
          (q.1 4 : ℂ) * Complex.Gamma (-(q.1 2 : ℂ)) *
            (((q.1 6 : ℂ) + Complex.I * ((1 * q.2 : ℝ) : ℂ)) ^ (q.1 2 : ℂ) -
              ((q.1 6 : ℂ) + Complex.I * ((0 * q.2 : ℝ) : ℂ)) ^ (q.1 2 : ℂ)) := by
      ext q
      simp only [gtsCharExpRaw_def, neg_one_mul, zero_mul, one_mul, Complex.ofReal_neg,
        Complex.ofReal_zero, mul_neg, mul_zero, add_zero, sub_eq_add_neg]
    rw [heq]
    exact (h0.add (((L_fst 3).contDiff.contDiffAt.mul hΓ1).mul (hp1.sub hp10))).add
      (((L_fst 4).contDiff.contDiffAt.mul hΓ2).mul (hp2.sub hp20))
  exact hphase.mul ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp p hraw)

private lemma norm_fderiv_complex_le_of_closedBall_bound
    {H : (Fin 7 → ℂ) → ℂ} {Ω : Set (Fin 7 → ℂ)} (hΩ : IsOpen Ω)
    (hH : DifferentiableOn ℂ H Ω) {Z₀ : Fin 7 → ℂ} {R r M : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall Z₀ (R + r) ⊆ Ω)
    (hbnd : ∀ Z ∈ Metric.closedBall Z₀ (R + r), ‖H Z‖ ≤ M)
    {Z : Fin 7 → ℂ} (hZ : Z ∈ Metric.closedBall Z₀ R) (U : Fin 7 → ℂ) :
    ‖fderiv ℂ H Z U‖ ≤ (M / r) * ‖U‖ := by
  by_cases hU : U = 0
  · subst hU; simp
  · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU
    let V : Fin 7 → ℂ := ((‖U‖⁻¹ : ℝ) : ℂ) • U
    have hV_norm : ‖V‖ = 1 := by simp [V, norm_smul, inv_mul_cancel₀ hU_pos.ne']
    have hU_eq : U = ((‖U‖ : ℝ) : ℂ) • V := by
      simp [V, smul_smul, mul_inv_cancel₀ hU_pos.ne']
    let g : ℂ → ℂ := fun ζ ↦ H (Z + ζ • V)
    have hmem_ball :
        ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, Z + ζ • V ∈ Metric.closedBall Z₀ (R + r) := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      rw [Metric.mem_closedBall, dist_eq_norm] at hZ ⊢
      calc ‖Z + ζ • V - Z₀‖ = ‖(Z - Z₀) + ζ • V‖ := by abel_nf
        _ ≤ ‖Z - Z₀‖ + ‖ζ • V‖ := norm_add_le _ _
        _ = ‖Z - Z₀‖ + ‖ζ‖ * ‖V‖ := by rw [norm_smul]
        _ ≤ R + r * 1 := by rw [hV_norm]; linarith
        _ = R + r := by ring
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 r) := by
      intro ζ hζ
      have hZζ : Z + ζ • V ∈ Ω := hsub (hmem_ball ζ hζ)
      have hH_at : DifferentiableAt ℂ H (Z + ζ • V) :=
        (hH _ hZζ).differentiableAt (hΩ.mem_nhds hZζ)
      exact (hH_at.comp ζ ((differentiableAt_id.smul_const V).const_add Z)).differentiableWithinAt
    have hcauchy : ‖deriv g 0‖ ≤ M / r :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        (hg_diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl
        (fun ζ hζ ↦ hbnd _ (hmem_ball ζ (Metric.sphere_subset_closedBall hζ)))
    have hZ_in_Ω : Z ∈ Ω := hsub (Metric.closedBall_subset_closedBall (by linarith) hZ)
    have hH_at0 : DifferentiableAt ℂ H Z := (hH Z hZ_in_Ω).differentiableAt (hΩ.mem_nhds hZ_in_Ω)
    have hg_deriv0 : deriv g 0 = fderiv ℂ H Z V := by
      have hlin0 : HasDerivAt (fun w : ℂ ↦ Z + w • V) V 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add Z
      have hH0 : HasFDerivAt H (fderiv ℂ H Z) (Z + (0 : ℂ) • V) := by
        simpa using hH_at0.hasFDerivAt
      exact (hH0.comp_hasDerivAt 0 hlin0).deriv
    conv_lhs => rw [hU_eq]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hU_pos.le,
      ← hg_deriv0, mul_comm]
    exact mul_le_mul_of_nonneg_right hcauchy hU_pos.le

private lemma norm_add_I_mul_cpow_le {w b : ℂ} (hw : 0 < w.re) (hb : b.re ≤ 1) (η : ℝ) :
    ‖(w + Complex.I * (η : ℂ)) ^ b‖ ≤
      ((w.re ^ b.re + 1 + ‖w‖) * Real.exp (Real.pi * |b.im|)) * (1 + |η|) := by
  set u : ℂ := w + Complex.I * (η : ℂ)
  have hu_re : u.re = w.re := by simp [u]
  have hu_ne : u ≠ 0 := ne_zero_of_re_pos' (hu_re ▸ hw)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hnorm : ‖u ^ b‖ = ‖u‖ ^ b.re * Real.exp (-u.arg * b.im) := by
    rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.norm_exp, Complex.mul_re,
      Complex.log_re, Complex.log_im, sub_eq_add_neg, ← neg_mul, Real.exp_add,
      Real.rpow_def_of_pos hu_pos]
  have hexp_le : Real.exp (-u.arg * b.im) ≤ Real.exp (Real.pi * |b.im|) := by
    refine Real.exp_le_exp.mpr ?_
    calc -u.arg * b.im ≤ |-u.arg * b.im| := le_abs_self _
      _ = |u.arg| * |b.im| := by rw [abs_mul, abs_neg]
      _ ≤ Real.pi * |b.im| :=
          mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi u) (abs_nonneg _)
  have hu_ge : w.re ≤ ‖u‖ := hu_re ▸ (le_abs_self u.re).trans (Complex.abs_re_le_norm u)
  have hu_le : ‖u‖ ≤ (1 + ‖w‖) * (1 + |η|) := by
    have h1 : ‖u‖ ≤ ‖w‖ + |η| :=
      (norm_add_le w (Complex.I * (η : ℂ))).trans_eq (by simp)
    nlinarith [norm_nonneg w, abs_nonneg η]
  have hrpow_le : ‖u‖ ^ b.re ≤ (w.re ^ b.re + 1 + ‖w‖) * (1 + |η|) := by
    rcases le_or_gt 0 b.re with hb0 | hb0
    · have hbase_ge : 1 ≤ (1 + ‖w‖) * (1 + |η|) := by nlinarith [norm_nonneg w, abs_nonneg η]
      calc ‖u‖ ^ b.re ≤ ((1 + ‖w‖) * (1 + |η|)) ^ b.re :=
            Real.rpow_le_rpow hu_pos.le hu_le hb0
        _ ≤ ((1 + ‖w‖) * (1 + |η|)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge hb
        _ = (1 + ‖w‖) * (1 + |η|) := Real.rpow_one _
        _ ≤ (w.re ^ b.re + 1 + ‖w‖) * (1 + |η|) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hw b.re])
              (by positivity)
    · calc ‖u‖ ^ b.re ≤ w.re ^ b.re := Real.rpow_le_rpow_of_nonpos hw hu_ge hb0.le
        _ = w.re ^ b.re * 1 := by ring
        _ ≤ (w.re ^ b.re + 1 + ‖w‖) * (1 + |η|) :=
            mul_le_mul (by linarith [norm_nonneg w]) (by linarith [abs_nonneg η])
              zero_le_one (by linarith [Real.rpow_pos_of_pos hw b.re, norm_nonneg w])
  rw [hnorm]
  calc ‖u‖ ^ b.re * Real.exp (-u.arg * b.im)
      ≤ ((w.re ^ b.re + 1 + ‖w‖) * (1 + |η|)) * Real.exp (Real.pi * |b.im|) :=
        mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _)
          (mul_nonneg (by linarith [Real.rpow_pos_of_pos hw b.re, norm_nonneg w]) (by positivity))
    _ = ((w.re ^ b.re + 1 + ‖w‖) * Real.exp (Real.pi * |b.im|)) * (1 + |η|) := by ring

private lemma exists_bound_gtsCharExpComplex_on_closedBall {Z₀ : Fin 7 → ℂ} {R : ℝ}
    (hsub : Metric.closedBall Z₀ R ⊆ gtsComplexDomain) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Z ∈ Metric.closedBall Z₀ R, ∀ ξ : ℝ,
      ‖gtsCharExpComplex Z ξ‖ ≤ C₀ * (1 + |ξ|) := by
  let BSide (j k : Fin 7) (Z : Fin 7 → ℂ) : ℝ :=
    2 * ((Z j).re ^ (Z k).re + 1 + ‖Z j‖) * Real.exp (Real.pi * |(Z k).im|)
  let Bfn : (Fin 7 → ℂ) → ℝ := fun Z ↦
    ‖Z 0‖ + ‖Z 3 * Complex.Gamma (-Z 1)‖ * BSide 5 1 Z +
      ‖Z 4 * Complex.Gamma (-Z 2)‖ * BSide 6 2 Z
  have hcont_side : ∀ (j k : Fin 7) {Z : Fin 7 → ℂ}, 0 < (Z j).re →
      ContinuousAt (BSide j k) Z := by
    intro j k Z hpos
    have hrpow : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ (Z' j).re ^ (Z' k).re) Z :=
      ContinuousAt.rpow (Complex.continuous_re.comp (continuous_apply j)).continuousAt
        (Complex.continuous_re.comp (continuous_apply k)).continuousAt (Or.inl hpos.ne')
    have hnorm_j : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ ‖Z' j‖) Z :=
      (continuous_norm.comp (continuous_apply j)).continuousAt
    have hexp_k : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ Real.exp (Real.pi * |(Z' k).im|)) Z :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply k))))).continuousAt
    exact (continuousAt_const.mul ((hrpow.add continuousAt_const).add hnorm_j)).mul hexp_k
  have hcont : ContinuousOn Bfn (Metric.closedBall Z₀ R) := by
    intro Z hZ
    have hZc : Z ∈ gtsComplexDomain := hsub hZ
    refine ContinuousAt.continuousWithinAt ?_
    have hΓ1 : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ Complex.Gamma (-Z' 1)) Z :=
      ((contDiffAt_gamma_of_re (n := 1) (by simp; linarith [hZc.1])
        (neg_ne_zero.mpr hZc.2.1)).comp Z (cproj 1).contDiff.contDiffAt.neg).continuousAt
    have hΓ2 : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ Complex.Gamma (-Z' 2)) Z :=
      ((contDiffAt_gamma_of_re (n := 1) (by simp; linarith [hZc.2.2.1])
        (neg_ne_zero.mpr hZc.2.2.2.1)).comp Z (cproj 2).contDiff.contDiffAt.neg).continuousAt
    have hc0 : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ ‖Z' 0‖) Z :=
      (continuous_norm.comp (continuous_apply 0)).continuousAt
    have hc3 : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ ‖Z' 3 * Complex.Gamma (-Z' 1)‖) Z :=
      continuous_norm.continuousAt.comp (((continuous_apply 3).continuousAt).mul hΓ1)
    have hc4 : ContinuousAt (fun Z' : Fin 7 → ℂ ↦ ‖Z' 4 * Complex.Gamma (-Z' 2)‖) Z :=
      continuous_norm.continuousAt.comp (((continuous_apply 4).continuousAt).mul hΓ2)
    exact (hc0.add (hc3.mul (hcont_side 5 1 hZc.2.2.2.2.1))).add
      (hc4.mul (hcont_side 6 2 hZc.2.2.2.2.2))
  obtain ⟨M, hM⟩ := (isCompact_closedBall Z₀ R).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun Z hZ ξ ↦ ?_⟩
  have hZc : Z ∈ gtsComplexDomain := hsub hZ
  have hMZ : ‖Bfn Z‖ ≤ M := hM Z hZ
  rw [Real.norm_eq_abs] at hMZ
  have hBM : Bfn Z ≤ max M 0 := (le_abs_self (Bfn Z)).trans (hMZ.trans (le_max_left _ _))
  have ht0 : ‖Complex.I * Z 0 * (ξ : ℂ)‖ ≤ ‖Z 0‖ * (1 + |ξ|) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ξ]) (norm_nonneg _)
  have hp1_a : ‖(Z 5 - Complex.I * (ξ : ℂ)) ^ (Z 1)‖ ≤
      (((Z 5).re ^ (Z 1).re + 1 + ‖Z 5‖) * Real.exp (Real.pi * |(Z 1).im|)) * (1 + |ξ|) := by
    simpa [sub_eq_add_neg] using norm_add_I_mul_cpow_le hZc.2.2.2.2.1 hZc.1.le (-ξ)
  have hp1_b : ‖(Z 5) ^ (Z 1)‖ ≤
      (((Z 5).re ^ (Z 1).re + 1 + ‖Z 5‖) * Real.exp (Real.pi * |(Z 1).im|)) * (1 + |ξ|) := by
    have h := norm_add_I_mul_cpow_le hZc.2.2.2.2.1 hZc.1.le 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, abs_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ξ])
      (mul_nonneg (by linarith [Real.rpow_pos_of_pos hZc.2.2.2.2.1 (Z 1).re, norm_nonneg (Z 5)])
        (Real.exp_nonneg _)))
  have hp2_a : ‖(Z 6 + Complex.I * (ξ : ℂ)) ^ (Z 2)‖ ≤
      (((Z 6).re ^ (Z 2).re + 1 + ‖Z 6‖) * Real.exp (Real.pi * |(Z 2).im|)) * (1 + |ξ|) :=
    norm_add_I_mul_cpow_le hZc.2.2.2.2.2 hZc.2.2.1.le ξ
  have hp2_b : ‖(Z 6) ^ (Z 2)‖ ≤
      (((Z 6).re ^ (Z 2).re + 1 + ‖Z 6‖) * Real.exp (Real.pi * |(Z 2).im|)) * (1 + |ξ|) := by
    have h := norm_add_I_mul_cpow_le hZc.2.2.2.2.2 hZc.2.2.1.le 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, abs_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ξ])
      (mul_nonneg (by linarith [Real.rpow_pos_of_pos hZc.2.2.2.2.2 (Z 2).re, norm_nonneg (Z 6)])
        (Real.exp_nonneg _)))
  calc ‖gtsCharExpComplex Z ξ‖
      ≤ ‖Complex.I * Z 0 * (ξ : ℂ)‖ +
          ‖Z 3 * Complex.Gamma (-Z 1)‖ *
            (‖(Z 5 - Complex.I * (ξ : ℂ)) ^ (Z 1)‖ + ‖(Z 5) ^ (Z 1)‖) +
          ‖Z 4 * Complex.Gamma (-Z 2)‖ *
            (‖(Z 6 + Complex.I * (ξ : ℂ)) ^ (Z 2)‖ + ‖(Z 6) ^ (Z 2)‖) := by
        rw [gtsCharExpComplex]
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_) <;>
          (rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    _ ≤ Bfn Z * (1 + |ξ|) := by
        dsimp only [Bfn, BSide]
        have h1 := mul_le_mul_of_nonneg_left (add_le_add hp1_a hp1_b)
          (norm_nonneg (Z 3 * Complex.Gamma (-Z 1)))
        have h2 := mul_le_mul_of_nonneg_left (add_le_add hp2_a hp2_b)
          (norm_nonneg (Z 4 * Complex.Gamma (-Z 2)))
        linarith
    _ ≤ max M 0 * (1 + |ξ|) := mul_le_mul_of_nonneg_right hBM (by positivity)

private lemma fderiv_real_comp_toComplexVec {H : (Fin 7 → ℂ) → ℂ} {W : Fin 7 → ℝ}
    (hH : DifferentiableAt ℂ H (toComplexVec W)) (u : Fin 7 → ℝ) :
    fderiv ℝ (fun W' ↦ H (toComplexVec W')) W u =
      fderiv ℂ H (toComplexVec W) (toComplexVec u) := by
  have hfd : HasFDerivAt (fun W' ↦ H (toComplexVec W'))
      (((fderiv ℂ H (toComplexVec W)).restrictScalars ℝ).comp toComplexVec) W :=
    (hH.hasFDerivAt.restrictScalars ℝ).comp W toComplexVec.hasFDerivAt
  rw [hfd.fderiv]; rfl

private lemma restrict_Ioi_oneSidedGTSMeasure' (β α lam : ℝ) :
    (oneSidedGTSMeasure β α lam).restrict (Ioi (0 : ℝ)) = oneSidedGTSMeasure β α lam := by
  rw [oneSidedGTSMeasure_def, restrict_withDensity measurableSet_Ioi]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter measurableSet_Ioi), ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 < x
  · by_cases hxs : x ∈ s <;> simp [hx, hxs]
  · by_cases hxs : x ∈ s <;> simp [oneSidedGTSDensity_of_nonpos (not_lt.mp hx), hx, hxs]

private lemma re_subordinatorCharExponent_ge_of_box {b₀ β a₁ α lam z : ℝ}
    (hb₀ : 0 < b₀) (hβ_lo : b₀ ≤ β) (hβ1 : β < 1) (ha₁ : 0 < a₁) (hα_lo : a₁ ≤ α)
    (hlam : 0 < lam) (hz_lam : lam ≤ |z|) (hz1 : 1 ≤ |z|) :
    (a₁ * Real.exp (-Real.pi) / (2 * Real.pi)) * |z| ^ b₀ ≤
      (subordinatorCharExponent (oneSidedGTSMeasure β α lam) z).re := by
  have hβ0 : 0 < β := hb₀.trans_le hβ_lo
  have hα0 : 0 < α := ha₁.trans_le hα_lo
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ1 hα0.le hlam
  rw [re_subordinatorCharExponent hQ z, restrict_Ioi_oneSidedGTSMeasure']
  have hre := re_temperedStableCharExp_eq hβ0 (by linarith) hα0 hlam z
  have hle := re_temperedStableCharExp_le hβ0 (by linarith) hα0 hlam hz_lam
  have heq : ∫ x, (1 - Real.cos (z * x)) ∂(oneSidedGTSMeasure β α lam) =
      -(temperedStableCharExp β α lam z).re := by
    rw [hre, neg_neg, oneSidedGTSMeasure_def,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero,
          ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (oneSidedGTSDensity_nonneg β α lam x),
      oneSidedGTSDensity_of_pos hα0.le hx, smul_eq_mul, add_comm 1 β]
    ring
  have hpi_pow : Real.pi ^ β ≤ Real.pi :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) hβ1.le).trans_eq
      (Real.rpow_one _)
  have hcoef : a₁ * Real.exp (-Real.pi) / (2 * Real.pi) ≤
      α * Real.exp (-Real.pi) / (2 * Real.pi ^ β) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hα_lo (Real.exp_nonneg _))
      (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
      (mul_le_mul_of_nonneg_left hpi_pow zero_le_two)
  have hrpow : |z| ^ b₀ ≤ |z| ^ β := Real.rpow_le_rpow_of_exponent_le hz1 hβ_lo
  have hprod : (a₁ * Real.exp (-Real.pi) / (2 * Real.pi)) * |z| ^ b₀ ≤
      (α * Real.exp (-Real.pi) / (2 * Real.pi ^ β)) * |z| ^ β :=
    mul_le_mul hcoef hrpow (by positivity) (by positivity)
  rw [heq]; linarith

private lemma integrable_rpow_nat_mul_exp_neg_rpow {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (j : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ j * Real.exp (-c * |ξ| ^ b)) := by
  have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hb (q := (j : ℝ))).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hscale : 0 < c ^ b⁻¹ := Real.rpow_pos_of_pos hc _
  have hscaled := (h0.comp_mul_left' hscale.ne').const_mul ((c ^ b⁻¹) ^ (-(j : ℝ)))
  refine hscaled.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have heq1 : (c ^ b⁻¹ * |ξ|) ^ b = c * |ξ| ^ b := by
    rw [Real.mul_rpow hscale.le (abs_nonneg ξ), ← Real.rpow_mul hc.le,
      inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have heq2 : (c ^ b⁻¹) ^ (-(j : ℝ)) * (c ^ b⁻¹ * |ξ|) ^ (j : ℝ) = |ξ| ^ j := by
    rw [Real.mul_rpow hscale.le (abs_nonneg ξ), ← mul_assoc, ← Real.rpow_add hscale,
      neg_add_cancel, Real.rpow_zero, one_mul, Real.rpow_natCast]
  rw [abs_mul, abs_of_pos hscale, heq1, ← mul_assoc, heq2, neg_mul]

private lemma integrable_one_add_abs_pow_mul_exp {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-c * |ξ| ^ b)) ∧
      Integrable (fun ξ : ℝ ↦ (1 + |ξ|) * Real.exp (-c * |ξ| ^ b)) ∧
      Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ 2 * Real.exp (-c * |ξ| ^ b)) := by
  have h0 : Integrable (fun ξ : ℝ ↦ Real.exp (-c * |ξ| ^ b)) := by
    simpa using integrable_rpow_nat_mul_exp_neg_rpow hb hc 0
  have h1 : Integrable (fun ξ : ℝ ↦ |ξ| * Real.exp (-c * |ξ| ^ b)) := by
    simpa using integrable_rpow_nat_mul_exp_neg_rpow hb hc 1
  have h2 := integrable_rpow_nat_mul_exp_neg_rpow hb hc 2
  refine ⟨h0, ?_, ?_⟩
  · exact (h0.add h1).congr (ae_of_all _ fun ξ ↦ by simp only [Pi.add_apply]; ring)
  · exact ((h0.add (h1.const_mul 2)).add h2).congr
      (ae_of_all _ fun ξ ↦ by simp only [Pi.add_apply]; ring)

private lemma hasFDerivAt_gtsFourierIntegrand (x₀ : ℝ) {W : Fin 7 → ℝ} (hW : W ∈ gtsSmoothDomain)
    (ξ : ℝ) :
    HasFDerivAt (fun W' ↦ gtsFourierIntegrand x₀ W' ξ)
      (gtsFourierIntegrand x₀ W ξ •
        fderiv ℝ (fun W' ↦ gtsCharExpRaw (W' 0) (W' 1) (W' 2) (W' 3) (W' 4) (W' 5) (W' 6) ξ) W)
      W := by
  have hZc : toComplexVec W ∈ gtsComplexDomain := toComplexVec_mem_gtsComplexDomain hW
  have hH_at : DifferentiableAt ℂ (fun Z ↦ gtsCharExpComplex Z ξ) (toComplexVec W) :=
    ((contDiffOn_gtsCharExpComplex ξ).differentiableOn two_ne_zero _ hZc).differentiableAt
      (isOpen_gtsComplexDomain.mem_nhds hZc)
  have hΨ_eq :
      (fun W' : Fin 7 → ℝ ↦ gtsCharExpRaw (W' 0) (W' 1) (W' 2) (W' 3) (W' 4) (W' 5) (W' 6) ξ) =
        (fun Z ↦ gtsCharExpComplex Z ξ) ∘ toComplexVec := by
    funext W'
    exact (gtsCharExpComplex_toComplexVec W' ξ).symm
  have hΨ_diff : DifferentiableAt ℝ
      (fun W' : Fin 7 → ℝ ↦
        gtsCharExpRaw (W' 0) (W' 1) (W' 2) (W' 3) (W' 4) (W' 5) (W' 6) ξ) W := by
    rw [hΨ_eq]
    exact (hH_at.restrictScalars ℝ).comp W toComplexVec.differentiableAt
  simpa [gtsFourierIntegrand, smul_smul] using
    hΨ_diff.hasFDerivAt.cexp.const_mul (Complex.exp (-(↑ξ * ↑x₀ * Complex.I)))

end RegularityHelpers

/-- $C^2$ parameter smoothness of `gtsParamDensity x₀` at every point of `gtsSmoothDomain`. -/
theorem contDiffAt_gtsParamDensity (x₀ : ℝ) {V : Fin 7 → ℝ} (hV : V ∈ gtsSmoothDomain) :
    ContDiffAt ℝ 2 (gtsParamDensity x₀) V := by
  have hVm := mem_gtsSmoothDomain_iff.mp hV
  obtain ⟨R_c, hR_c, hsub_c⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      (isOpen_gtsComplexDomain.mem_nhds (toComplexVec_mem_gtsComplexDomain hV))
  obtain ⟨R_s, hR_s, hsub_s⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_gtsSmoothDomain.mem_nhds hV)
  set a₁ : ℝ := min (V 3) (V 4) / 2
  have ha₁ : 0 < a₁ := half_pos (lt_min hVm.1.2.2.1 hVm.1.2.2.2.1)
  set l₂ : ℝ := max (V 5) (V 6) + 1
  have hl₂ : 0 < l₂ := by linarith [le_max_left (V 5) (V 6), hVm.1.2.2.2.2.1]
  set b₀ : ℝ := (if 0 < V 1 then V 1 else V 2) / 2
  have hb₀ : 0 < b₀ := by
    dsimp only [b₀]
    split_ifs with h1
    · exact half_pos h1
    · exact half_pos (hVm.2.2.2.resolve_left h1)
  set r : ℝ := min (min (R_c / 4) (R_s / 2)) (min a₁ (min b₀ 1))
  have hr : 0 < r :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min ha₁ (lt_min hb₀ zero_lt_one))
  have hr_Rc : 3 * r ≤ R_c := by
    have : r ≤ R_c / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_Rs : r ≤ R_s := by
    have : r ≤ R_s / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_a₁ : r ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_b₀ : r ≤ b₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_one : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set B : Set (Fin 7 → ℝ) := Metric.ball V r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hV_mem : V ∈ B := Metric.mem_ball_self hr
  have hB_smooth : B ⊆ gtsSmoothDomain := (Metric.ball_subset_ball hr_Rs).trans hsub_s
  have hK3_sub : Metric.closedBall (toComplexVec V) (3 * r) ⊆ gtsComplexDomain :=
    (Metric.closedBall_subset_closedBall hr_Rc).trans hsub_c
  obtain ⟨C₀, hC₀, hΨ_bnd⟩ := exists_bound_gtsCharExpComplex_on_closedBall hK3_sub
  set C₁ : ℝ := C₀ / r
  set C₂ : ℝ := C₀ / r ^ 2
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hsub_2r_r : Metric.closedBall (toComplexVec V) (2 * r + r) ⊆ gtsComplexDomain := by
    convert hK3_sub using 2; ring
  have hΨ_deriv1 : ∀ W ∈ B, ∀ ξ : ℝ, ∀ u₁ : Fin 7 → ℝ,
      ‖fderiv ℝ (fun W' ↦ gtsCharExpRaw (W' 0) (W' 1) (W' 2) (W' 3) (W' 4) (W' 5) (W' 6) ξ)
        W u₁‖ ≤ C₁ * (1 + |ξ|) * ‖u₁‖ := by
    intro W hW ξ u₁
    have hWZ : toComplexVec W ∈ Metric.closedBall (toComplexVec V) r := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, norm_toComplexVec]
      exact (Metric.mem_ball.mp hW).le
    have hZ_in : toComplexVec W ∈ gtsComplexDomain :=
      hK3_sub (Metric.closedBall_subset_closedBall (by linarith) hWZ)
    have hdiff_on : DifferentiableOn ℂ (fun Z ↦ gtsCharExpComplex Z ξ) gtsComplexDomain :=
      (contDiffOn_gtsCharExpComplex ξ).differentiableOn two_ne_zero
    have hH_at := (hdiff_on _ hZ_in).differentiableAt (isOpen_gtsComplexDomain.mem_nhds hZ_in)
    have heq := fderiv_real_comp_toComplexVec hH_at u₁
    simp only [gtsCharExpComplex_toComplexVec] at heq
    rw [heq]
    have hb := norm_fderiv_complex_le_of_closedBall_bound isOpen_gtsComplexDomain hdiff_on
      hr hsub_2r_r (fun Z hZ ↦ hΨ_bnd Z (by convert hZ using 2; ring) ξ)
      (Metric.closedBall_subset_closedBall (by linarith) hWZ) (toComplexVec u₁)
    rw [norm_toComplexVec] at hb
    exact hb.trans_eq (by dsimp [C₁]; ring)
  have hΨ_deriv2 : ∀ W ∈ B, ∀ ξ : ℝ, ∀ u₁ u₂ : Fin 7 → ℝ,
      ‖fderiv ℝ (fun W' ↦ fderiv ℝ
          (fun W'' ↦ gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ)
          W' u₁) W u₂‖ ≤ C₂ * (1 + |ξ|) * ‖u₁‖ * ‖u₂‖ := by
    intro W hW ξ u₁ u₂
    have hdiff_on : DifferentiableOn ℂ (fun Z ↦ gtsCharExpComplex Z ξ) gtsComplexDomain :=
      (contDiffOn_gtsCharExpComplex ξ).differentiableOn two_ne_zero
    let H₁ : (Fin 7 → ℂ) → ℂ := fun Z ↦
      fderiv ℂ (fun Z' ↦ gtsCharExpComplex Z' ξ) Z (toComplexVec u₁)
    have hH₁_diff : DifferentiableOn ℂ H₁ gtsComplexDomain :=
      (ContinuousLinearMap.apply ℂ ℂ (toComplexVec u₁)).differentiable.comp_differentiableOn
        (((contDiffOn_gtsCharExpComplex ξ).fderiv_of_isOpen isOpen_gtsComplexDomain
          le_rfl).differentiableOn one_ne_zero)
    have hH₁_bnd : ∀ Z ∈ Metric.closedBall (toComplexVec V) (r + r),
        ‖H₁ Z‖ ≤ C₁ * (1 + |ξ|) * ‖u₁‖ := by
      intro Z hZ
      have hZ2 : Z ∈ Metric.closedBall (toComplexVec V) (2 * r) := by convert hZ using 2; ring
      have hb := norm_fderiv_complex_le_of_closedBall_bound isOpen_gtsComplexDomain hdiff_on
        hr hsub_2r_r (fun Z' hZ' ↦ hΨ_bnd Z' (by convert hZ' using 2; ring) ξ) hZ2
        (toComplexVec u₁)
      rw [norm_toComplexVec] at hb
      exact hb.trans_eq (by dsimp [C₁]; ring)
    have hWZ : toComplexVec W ∈ Metric.closedBall (toComplexVec V) r := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, norm_toComplexVec]
      exact (Metric.mem_ball.mp hW).le
    have hZ_in : toComplexVec W ∈ gtsComplexDomain :=
      hK3_sub (Metric.closedBall_subset_closedBall (by linarith) hWZ)
    have hH₁_at := (hH₁_diff _ hZ_in).differentiableAt (isOpen_gtsComplexDomain.mem_nhds hZ_in)
    have hev : (fun W' : Fin 7 → ℝ ↦ fderiv ℝ
        (fun W'' ↦ gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ)
        W' u₁) =ᶠ[𝓝 W] fun W' ↦ H₁ (toComplexVec W') := by
      filter_upwards [hB_open.mem_nhds hW] with W' hW'
      have hZ' := toComplexVec_mem_gtsComplexDomain (hB_smooth hW')
      have h_at' := (hdiff_on _ hZ').differentiableAt (isOpen_gtsComplexDomain.mem_nhds hZ')
      simpa [H₁, gtsCharExpComplex_toComplexVec] using fderiv_real_comp_toComplexVec h_at' u₁
    rw [hev.fderiv_eq, fderiv_real_comp_toComplexVec hH₁_at u₂]
    have hsub_rr : Metric.closedBall (toComplexVec V) (r + r) ⊆ gtsComplexDomain :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hK3_sub
    have hb2 := norm_fderiv_complex_le_of_closedBall_bound isOpen_gtsComplexDomain hH₁_diff
      hr hsub_rr hH₁_bnd hWZ (toComplexVec u₂)
    rw [norm_toComplexVec] at hb2
    exact hb2.trans_eq (by dsimp [C₁, C₂]; ring)
  set R₀ : ℝ := max l₂ 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ _
  set c₀ : ℝ := a₁ * Real.exp (-Real.pi) / (2 * Real.pi)
  have hc₀ : 0 < c₀ := by positivity
  set M₀ : ℝ := Real.exp (c₀ * R₀ ^ b₀)
  have hM₀_pos : 0 < M₀ := Real.exp_pos _
  have hE_bnd : ∀ W ∈ B, ∀ ξ : ℝ,
      ‖gtsFourierIntegrand x₀ W ξ‖ ≤ M₀ * Real.exp (-c₀ * |ξ| ^ b₀) := by
    intro W hW ξ
    have hWs := mem_gtsSmoothDomain_iff.mp (hB_smooth hW)
    have hcoord : ∀ j : Fin 7, |W j - V j| < r := fun j ↦
      (norm_le_pi_norm (W - V) j).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hW)
    have hcf_eq : gtsFourierIntegrand x₀ W ξ =
        Complex.exp (-(↑ξ * ↑x₀ * Complex.I)) *
          charFun (gtsMeasure (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6)) ξ := by
      rw [gtsFourierIntegrand, charFun_gtsMeasure (W 0) hWs.1.1 hWs.1.2.1 hWs.1.2.2.1.le
        hWs.1.2.2.2.1.le hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2 ξ,
        gtsCharExp_eq_gtsCharExpRaw hWs.1.1 hWs.1.2.1 hWs.2.1 hWs.2.2.1
          hWs.1.2.2.1.le hWs.1.2.2.2.1.le hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2 ξ]
    have hprob : IsProbabilityMeasure (gtsMeasure (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6)) :=
      isProbabilityMeasure_gtsMeasure (W 0) hWs.1.1 hWs.1.2.1 hWs.1.2.2.1.le
        hWs.1.2.2.2.1.le hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2
    rw [hcf_eq, Measure.norm_cexp_mul_charFun]
    rcases lt_or_ge |ξ| R₀ with hξ_lt | hξ_ge
    · have hrpow_le : c₀ * |ξ| ^ b₀ ≤ c₀ * R₀ ^ b₀ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg ξ) hξ_lt.le hb₀.le) hc₀.le
      calc ‖charFun (gtsMeasure (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6)) ξ‖ ≤ 1 :=
            norm_charFun_le_one _
        _ = Real.exp (c₀ * R₀ ^ b₀ + (-c₀ * R₀ ^ b₀)) := by simp
        _ = M₀ * Real.exp (-c₀ * R₀ ^ b₀) := Real.exp_add _ _
        _ ≤ M₀ * Real.exp (-c₀ * |ξ| ^ b₀) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM₀_pos.le
    · rw [charFun_gtsMeasure (W 0) hWs.1.1 hWs.1.2.1 hWs.1.2.2.1.le hWs.1.2.2.2.1.le
        hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2 ξ, Complex.norm_exp]
      have hM₀_ge1 : 1 ≤ M₀ := Real.one_le_exp (by positivity)
      suffices hre_le : (gtsCharExp (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6) ξ).re ≤
          -c₀ * |ξ| ^ b₀ from
        (Real.exp_le_exp.mpr hre_le).trans
          (by simpa using mul_le_mul_of_nonneg_right hM₀_ge1 (Real.exp_nonneg _))
      have hQPos := isSubordinatorLevyMeasure_oneSidedGTSMeasure hWs.1.1 hWs.1.2.2.1.le
        hWs.1.2.2.2.2.1
      have hQNeg := isSubordinatorLevyMeasure_oneSidedGTSMeasure hWs.1.2.1 hWs.1.2.2.2.1.le
        hWs.1.2.2.2.2.2
      have hre_decomp : (gtsCharExp (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6) ξ).re =
          -(subordinatorCharExponent (oneSidedGTSMeasure (W 1) (W 3) (W 5)) ξ).re -
            (subordinatorCharExponent (oneSidedGTSMeasure (W 2) (W 4) (W 6)) (-ξ)).re := by
        rw [gtsCharExp_eq_add hWs.1.1 hWs.1.2.1 hWs.1.2.2.1.le hWs.1.2.2.2.1.le
          hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2 ξ]
        have hsub_eq (β α lam z : ℝ) :
            (∫ y, (Complex.exp (Complex.I * z * y) - 1) ∂(oneSidedGTSMeasure β α lam)).re =
              -(subordinatorCharExponent (oneSidedGTSMeasure β α lam) z).re := by
          have heq_c : (∫ y, (Complex.exp (Complex.I * z * y) - 1) ∂(oneSidedGTSMeasure β α lam)) =
              -subordinatorCharExponent (oneSidedGTSMeasure β α lam) z := by
            rw [subordinatorCharExponent_def, restrict_Ioi_oneSidedGTSMeasure', ← integral_neg]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
          exact congrArg Complex.re heq_c
        simp only [Complex.add_re, hsub_eq]
        have hdrift : (Complex.I * (W 0 : ℂ) * (ξ : ℂ)).re = 0 := by simp [Complex.mul_re]
        linarith
      rw [hre_decomp]
      have hξ_ge1 : 1 ≤ |ξ| := hR₀_ge1.trans hξ_ge
      have hW3_ge : a₁ ≤ W 3 := by
        have := (abs_lt.mp (hcoord 3)).1; dsimp [a₁] at *; linarith [min_le_left (V 3) (V 4)]
      have hW4_ge : a₁ ≤ W 4 := by
        have := (abs_lt.mp (hcoord 4)).1; dsimp [a₁] at *; linarith [min_le_right (V 3) (V 4)]
      by_cases hV1 : 0 < V 1
      · have hb₀_eq : b₀ = V 1 / 2 := by simp [b₀, hV1]
        have hW1_ge : b₀ ≤ W 1 := by linarith [(abs_lt.mp (hcoord 1)).1]
        have hW5_le : W 5 ≤ |ξ| := by
          have h2 : V 5 + r ≤ l₂ := by dsimp [l₂]; linarith [le_max_left (V 5) (V 6)]
          exact (by linarith [(abs_lt.mp (hcoord 5)).2] : W 5 ≤ l₂).trans
            ((le_max_left l₂ 1).trans hξ_ge)
        have hlow := re_subordinatorCharExponent_ge_of_box hb₀ hW1_ge hWs.1.1 ha₁ hW3_ge
          hWs.1.2.2.2.2.1 hW5_le hξ_ge1
        have hnn := re_subordinatorCharExponent_nonneg hQNeg (-ξ)
        dsimp [c₀]; linarith
      · have hb₀_eq : b₀ = V 2 / 2 := by simp [b₀, hV1]
        have hW2_ge : b₀ ≤ W 2 := by linarith [(abs_lt.mp (hcoord 2)).1]
        have hW6_le : W 6 ≤ |-ξ| := by
          rw [abs_neg]
          have h2 : V 6 + r ≤ l₂ := by dsimp [l₂]; linarith [le_max_right (V 5) (V 6)]
          exact (by linarith [(abs_lt.mp (hcoord 6)).2] : W 6 ≤ l₂).trans
            ((le_max_left l₂ 1).trans hξ_ge)
        have hlow := re_subordinatorCharExponent_ge_of_box hb₀ hW2_ge hWs.1.2.1 ha₁ hW4_ge
          hWs.1.2.2.2.2.2 hW6_le (by rwa [abs_neg])
        rw [abs_neg] at hlow
        have hnn := re_subordinatorCharExponent_nonneg hQPos ξ
        dsimp [c₀]; linarith
  obtain ⟨hint0, hint1, hint2⟩ := integrable_one_add_abs_pow_mul_exp hb₀ hc₀
  let G : (Fin 7 → ℝ) × ℝ → ℂ := fun q ↦ gtsFourierIntegrand x₀ q.1 q.2
  have hBU_open : IsOpen (B ×ˢ (Set.univ : Set ℝ)) := hB_open.prod isOpen_univ
  have hG_cd : ContDiffOn ℝ 2 G (B ×ˢ Set.univ) :=
    (contDiffOn_gtsFourierIntegrand_uncurry x₀).mono (prod_mono_left hB_smooth)
  have hG_fd_cd : ContDiffOn ℝ 1 (fderiv ℝ G) (B ×ˢ Set.univ) :=
    hG_cd.fderiv_of_isOpen hBU_open le_rfl
  let inl7 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) × ℝ := ContinuousLinearMap.inl ℝ (Fin 7 → ℝ) ℝ
  have hfderiv_W_eq : ∀ W ∈ B, ∀ ξ : ℝ,
      fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W = (fderiv ℝ G (W, ξ)).comp inl7 := by
    intro W hW ξ
    have hG_at : DifferentiableAt ℝ G (W, ξ) :=
      (hG_cd.differentiableOn two_ne_zero (W, ξ) ⟨hW, trivial⟩).differentiableAt
        (hBU_open.mem_nhds ⟨hW, trivial⟩)
    have hslice : HasFDerivAt (fun W' : Fin 7 → ℝ ↦ (W', ξ)) inl7 W :=
      (hasFDerivAt_id W).prodMk (hasFDerivAt_const ξ W)
    exact (hG_at.hasFDerivAt.comp W hslice).fderiv
  let bound₁ : ℝ → ℝ := fun ξ ↦ C₁ * M₀ * ((1 + |ξ|) * Real.exp (-c₀ * |ξ| ^ b₀))
  have hbound₁_int : Integrable bound₁ := hint1.const_mul (C₁ * M₀)
  have hE_int : ∀ W ∈ B, Integrable (fun ξ : ℝ ↦ gtsFourierIntegrand x₀ W ξ) := by
    intro W hW
    have hcont_ξ : Continuous (fun ξ : ℝ ↦ gtsFourierIntegrand x₀ W ξ) :=
      hG_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun ξ ↦ ⟨hW, trivial⟩
    exact (hint0.const_mul M₀).mono' hcont_ξ.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ hE_bnd W hW ξ)
  have hE_fderiv_le : ∀ W ∈ B, ∀ ξ : ℝ,
      ‖fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W‖ ≤ bound₁ ξ := by
    intro W hW ξ
    rw [(hasFDerivAt_gtsFourierIntegrand x₀ (hB_smooth hW) ξ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [bound₁]; positivity) fun u₁ ↦ ?_
    simp only [smul_apply, smul_eq_mul, norm_mul]
    calc ‖gtsFourierIntegrand x₀ W ξ‖ *
          ‖fderiv ℝ (fun W' ↦ gtsCharExpRaw (W' 0) (W' 1) (W' 2) (W' 3) (W' 4) (W' 5) (W' 6) ξ)
            W u₁‖
        ≤ (M₀ * Real.exp (-c₀ * |ξ| ^ b₀)) * (C₁ * (1 + |ξ|) * ‖u₁‖) :=
          mul_le_mul (hE_bnd W hW ξ) (hΨ_deriv1 W hW ξ u₁) (norm_nonneg _) (by positivity)
      _ = bound₁ ξ * ‖u₁‖ := by dsimp [bound₁]; ring
  have hcont_F1 : ∀ W ∈ B,
      Continuous (fun ξ : ℝ ↦ fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W) := by
    intro W hW
    exact (((ContinuousLinearMap.compL ℝ (Fin 7 → ℝ) ((Fin 7 → ℝ) × ℝ) ℂ).flip
      inl7).continuous.comp
      (hG_fd_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun ξ ↦ ⟨hW, trivial⟩)).congr fun ξ ↦ (hfderiv_W_eq W hW ξ).symm
  let I₀ : (Fin 7 → ℝ) → ℂ := fun W ↦ ∫ ξ : ℝ, gtsFourierIntegrand x₀ W ξ
  have hI₀_hasFDeriv : ∀ W ∈ B,
      HasFDerivAt I₀ (∫ ξ : ℝ, fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W) W := by
    intro W hW
    have hmeas_F : ∀ᶠ W' in 𝓝 W, AEStronglyMeasurable (fun ξ ↦ gtsFourierIntegrand x₀ W' ξ)
        volume := by
      filter_upwards [hB_open.mem_nhds hW] with W' hW'
      exact (hE_int W' hW').aestronglyMeasurable
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hB_open.mem_nhds hW)
      hmeas_F (hE_int W hW) (hcont_F1 W hW).aestronglyMeasurable
      (ae_of_all _ fun ξ W' hW' ↦ hE_fderiv_le W' hW' ξ) hbound₁_int
      (ae_of_all _ fun ξ W' hW' ↦
        (hasFDerivAt_gtsFourierIntegrand x₀ (hB_smooth hW') ξ).congr_fderiv
          (hasFDerivAt_gtsFourierIntegrand x₀ (hB_smooth hW') ξ).fderiv.symm)
  have hI₀_dir_cd : ∀ u₁ : Fin 7 → ℝ, ContDiffOn ℝ 1 (fun W ↦ fderiv ℝ I₀ W u₁) B := by
    intro u₁
    let E₁ : (Fin 7 → ℝ) → ℝ → ℂ := fun W ξ ↦
      fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W u₁
    have hE₁_eq_prod : ∀ W ∈ B, ∀ ξ : ℝ, E₁ W ξ = gtsFourierIntegrand x₀ W ξ *
        fderiv ℝ (fun W' ↦ gtsCharExpRaw (W' 0) (W' 1) (W' 2) (W' 3) (W' 4) (W' 5) (W' 6) ξ)
          W u₁ := by
      intro W hW ξ
      dsimp only [E₁]
      rw [(hasFDerivAt_gtsFourierIntegrand x₀ (hB_smooth hW) ξ).fderiv]
      simp
    let G₁ : (Fin 7 → ℝ) × ℝ → ℂ := fun q ↦ fderiv ℝ G q (u₁, 0)
    have hG₁_cd : ContDiffOn ℝ 1 G₁ (B ×ˢ Set.univ) :=
      (ContinuousLinearMap.apply ℝ ℂ (u₁, (0 : ℝ))).contDiff.comp_contDiffOn hG_fd_cd
    have hE₁_eq_G₁ : ∀ W ∈ B, ∀ ξ : ℝ, E₁ W ξ = G₁ (W, ξ) := by
      intro W hW ξ
      dsimp only [E₁, G₁]
      rw [hfderiv_W_eq W hW ξ]; rfl
    have hfderiv_E₁_eq : ∀ W ∈ B, ∀ ξ : ℝ,
        fderiv ℝ (fun W' ↦ E₁ W' ξ) W = (fderiv ℝ G₁ (W, ξ)).comp inl7 := by
      intro W hW ξ
      have hev : (fun W' ↦ E₁ W' ξ) =ᶠ[𝓝 W] G₁ ∘ fun W' ↦ (W', ξ) := by
        filter_upwards [hB_open.mem_nhds hW] with W' hW'
        exact hE₁_eq_G₁ W' hW' ξ
      have hG₁_at : DifferentiableAt ℝ G₁ (W, ξ) :=
        (hG₁_cd.differentiableOn one_ne_zero (W, ξ) ⟨hW, trivial⟩).differentiableAt
          (hBU_open.mem_nhds ⟨hW, trivial⟩)
      have hslice : HasFDerivAt (fun W' : Fin 7 → ℝ ↦ (W', ξ)) inl7 W :=
        (hasFDerivAt_id W).prodMk (hasFDerivAt_const ξ W)
      exact hev.fderiv_eq.trans (hG₁_at.hasFDerivAt.comp W hslice).fderiv
    have hcont_F2 : ∀ W ∈ B, Continuous (fun ξ : ℝ ↦ fderiv ℝ (fun W' ↦ E₁ W' ξ) W) := by
      intro W hW
      exact (((ContinuousLinearMap.compL ℝ (Fin 7 → ℝ) ((Fin 7 → ℝ) × ℝ) ℂ).flip
        inl7).continuous.comp
        ((hG₁_cd.continuousOn_fderiv_of_isOpen hBU_open le_rfl).comp_continuous
          (continuous_const.prodMk continuous_id) fun ξ ↦ ⟨hW, trivial⟩)).congr
        fun ξ ↦ (hfderiv_E₁_eq W hW ξ).symm
    have hI₀_u₁_eq : ∀ W ∈ B, fderiv ℝ I₀ W u₁ = ∫ ξ : ℝ, E₁ W ξ := by
      intro W hW
      have hfd_int : Integrable (fun ξ : ℝ ↦ fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W) :=
        hbound₁_int.mono' (hcont_F1 W hW).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ hE_fderiv_le W hW ξ)
      rw [(hI₀_hasFDeriv W hW).fderiv]
      exact ((ContinuousLinearMap.apply ℝ ℂ u₁).integral_comp_comm hfd_int).symm
    let bound₂ : ℝ → ℝ := fun ξ ↦
      M₀ * ‖u₁‖ *
        (C₁ ^ 2 * ((1 + |ξ|) ^ 2 * Real.exp (-c₀ * |ξ| ^ b₀)) +
          C₂ * ((1 + |ξ|) * Real.exp (-c₀ * |ξ| ^ b₀)))
    have hbound₂_int : Integrable bound₂ :=
      ((hint2.const_mul (C₁ ^ 2)).add (hint1.const_mul C₂)).const_mul (M₀ * ‖u₁‖)
    have hE₁_diff_at : ∀ W ∈ B, ∀ ξ : ℝ, DifferentiableAt ℝ (fun W' ↦ E₁ W' ξ) W := by
      intro W hW ξ
      have hev : (fun W' ↦ E₁ W' ξ) =ᶠ[𝓝 W] G₁ ∘ fun W' ↦ (W', ξ) := by
        filter_upwards [hB_open.mem_nhds hW] with W' hW'
        exact hE₁_eq_G₁ W' hW' ξ
      have hG₁_at : DifferentiableAt ℝ G₁ (W, ξ) :=
        (hG₁_cd.differentiableOn one_ne_zero (W, ξ) ⟨hW, trivial⟩).differentiableAt
          (hBU_open.mem_nhds ⟨hW, trivial⟩)
      exact (hG₁_at.comp W (differentiableAt_id.prodMk
        (differentiableAt_const ξ))).congr_of_eventuallyEq hev
    have hE₁_fderiv_le : ∀ W ∈ B, ∀ ξ : ℝ, ‖fderiv ℝ (fun W' ↦ E₁ W' ξ) W‖ ≤ bound₂ ξ := by
      intro W hW ξ
      have hev : (fun W' ↦ E₁ W' ξ) =ᶠ[𝓝 W] fun W' ↦ gtsFourierIntegrand x₀ W' ξ *
          fderiv ℝ
            (fun W'' ↦ gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ)
            W' u₁ := by
        filter_upwards [hB_open.mem_nhds hW] with W' hW'
        exact hE₁_eq_prod W' hW' ξ
      have hd_left : DifferentiableAt ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W :=
        (hasFDerivAt_gtsFourierIntegrand x₀ (hB_smooth hW) ξ).differentiableAt
      have hd_right : DifferentiableAt ℝ
          (fun W' ↦ fderiv ℝ
            (fun W'' ↦ gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ)
            W' u₁) W := by
        have hZ_in := toComplexVec_mem_gtsComplexDomain (hB_smooth hW)
        have hdiff_on : DifferentiableOn ℂ (fun Z ↦ gtsCharExpComplex Z ξ) gtsComplexDomain :=
          (contDiffOn_gtsCharExpComplex ξ).differentiableOn two_ne_zero
        let H₁ : (Fin 7 → ℂ) → ℂ := fun Z ↦
          fderiv ℂ (fun Z' ↦ gtsCharExpComplex Z' ξ) Z (toComplexVec u₁)
        have hH₁_diff : DifferentiableOn ℂ H₁ gtsComplexDomain :=
          (ContinuousLinearMap.apply ℂ ℂ (toComplexVec u₁)).differentiable.comp_differentiableOn
            (((contDiffOn_gtsCharExpComplex ξ).fderiv_of_isOpen isOpen_gtsComplexDomain
              le_rfl).differentiableOn one_ne_zero)
        have hH₁_at := (hH₁_diff _ hZ_in).differentiableAt (isOpen_gtsComplexDomain.mem_nhds hZ_in)
        have hev_r : (fun W' : Fin 7 → ℝ ↦ fderiv ℝ
            (fun W'' ↦ gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ)
            W' u₁) =ᶠ[𝓝 W] H₁ ∘ toComplexVec := by
          filter_upwards [hB_open.mem_nhds hW] with W' hW'
          have hZ' := toComplexVec_mem_gtsComplexDomain (hB_smooth hW')
          have h_at' := (hdiff_on _ hZ').differentiableAt (isOpen_gtsComplexDomain.mem_nhds hZ')
          simpa [H₁, Function.comp_def, gtsCharExpComplex_toComplexVec] using
            fderiv_real_comp_toComplexVec h_at' u₁
        exact ((hH₁_at.restrictScalars ℝ).comp W
          toComplexVec.differentiableAt).congr_of_eventuallyEq hev_r
      rw [hev.fderiv_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [bound₂]; positivity) fun u₂ ↦ ?_
      have hmul := DFunLike.congr_fun (hd_left.hasFDerivAt.mul hd_right.hasFDerivAt).fderiv u₂
      change (fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ *
        fderiv ℝ (fun W'' ↦ gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ)
          W' u₁) W) u₂ = _ at hmul
      rw [hmul]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have h1_u₂ : ‖fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W u₂‖ ≤
          M₀ * Real.exp (-c₀ * |ξ| ^ b₀) * (C₁ * (1 + |ξ|) * ‖u₂‖) := by
        rw [(hasFDerivAt_gtsFourierIntegrand x₀ (hB_smooth hW) ξ).fderiv]
        simp only [smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul (hE_bnd W hW ξ) (hΨ_deriv1 W hW ξ u₂) (norm_nonneg _) (by positivity)
      calc ‖gtsFourierIntegrand x₀ W ξ *
              fderiv ℝ (fun W' ↦ fderiv ℝ (fun W'' ↦
                gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ) W' u₁)
                W u₂ +
            fderiv ℝ (fun W'' ↦
                gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ) W u₁ *
              fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W u₂‖
          ≤ ‖gtsFourierIntegrand x₀ W ξ‖ *
              ‖fderiv ℝ (fun W' ↦ fderiv ℝ (fun W'' ↦
                gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ) W' u₁)
                W u₂‖ +
            ‖fderiv ℝ (fun W'' ↦
                gtsCharExpRaw (W'' 0) (W'' 1) (W'' 2) (W'' 3) (W'' 4) (W'' 5) (W'' 6) ξ) W u₁‖ *
              ‖fderiv ℝ (fun W' ↦ gtsFourierIntegrand x₀ W' ξ) W u₂‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        _ ≤ (M₀ * Real.exp (-c₀ * |ξ| ^ b₀)) * (C₂ * (1 + |ξ|) * ‖u₁‖ * ‖u₂‖) +
            (C₁ * (1 + |ξ|) * ‖u₁‖) *
              (M₀ * Real.exp (-c₀ * |ξ| ^ b₀) * (C₁ * (1 + |ξ|) * ‖u₂‖)) :=
            add_le_add
              (mul_le_mul (hE_bnd W hW ξ) (hΨ_deriv2 W hW ξ u₁ u₂) (norm_nonneg _) (by positivity))
              (mul_le_mul (hΨ_deriv1 W hW ξ u₁) h1_u₂ (norm_nonneg _) (by positivity))
        _ = bound₂ ξ * ‖u₂‖ := by dsimp [bound₂]; ring
    have hE₁_int : ∀ W ∈ B, Integrable (E₁ W) := by
      intro W hW
      have hcont_ξ : Continuous (E₁ W) :=
        (hG₁_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun ξ ↦ ⟨hW, trivial⟩).congr fun ξ ↦ (hE₁_eq_G₁ W hW ξ).symm
      refine (hbound₁_int.mul_const ‖u₁‖).mono' hcont_ξ.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      exact (ContinuousLinearMap.le_opNorm _ u₁).trans
        (mul_le_mul_of_nonneg_right (hE_fderiv_le W hW ξ) (norm_nonneg u₁))
    have hI₁_hasFDeriv : ∀ W ∈ B,
        HasFDerivAt (fun W' ↦ ∫ ξ : ℝ, E₁ W' ξ)
          (∫ ξ : ℝ, fderiv ℝ (fun W' ↦ E₁ W' ξ) W) W := by
      intro W hW
      have hmeas_E₁ : ∀ᶠ W' in 𝓝 W, AEStronglyMeasurable (E₁ W') volume := by
        filter_upwards [hB_open.mem_nhds hW] with W' hW'
        exact (hE₁_int W' hW').aestronglyMeasurable
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hB_open.mem_nhds hW)
        hmeas_E₁ (hE₁_int W hW) (hcont_F2 W hW).aestronglyMeasurable
        (ae_of_all _ fun ξ W' hW' ↦ hE₁_fderiv_le W' hW' ξ) hbound₂_int
        (ae_of_all _ fun ξ W' hW' ↦ (hE₁_diff_at W' hW' ξ).hasFDerivAt)
    let I₁ : (Fin 7 → ℝ) → ℂ := fun W ↦ ∫ ξ : ℝ, E₁ W ξ
    suffices hI₁_cd : ContDiffOn ℝ 1 I₁ B from hI₁_cd.congr hI₀_u₁_eq
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_apply hB_open.uniqueDiffOn]
    refine ⟨fun W hW ↦ (hI₁_hasFDeriv W hW).differentiableAt.differentiableWithinAt,
      by simp, fun u₂ ↦ ?_⟩
    rw [contDiffOn_zero]
    have hI₁_u₂_eq : ∀ W ∈ B,
        fderivWithin ℝ I₁ B W u₂ = ∫ ξ : ℝ, fderiv ℝ (fun W' ↦ E₁ W' ξ) W u₂ := by
      intro W hW
      rw [fderivWithin_of_isOpen hB_open hW, (hI₁_hasFDeriv W hW).fderiv]
      have hfd2_int : Integrable (fun ξ : ℝ ↦ fderiv ℝ (fun W' ↦ E₁ W' ξ) W) :=
        hbound₂_int.mono' (hcont_F2 W hW).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ hE₁_fderiv_le W hW ξ)
      exact ((ContinuousLinearMap.apply ℝ ℂ u₂).integral_comp_comm hfd2_int).symm
    refine (MeasureTheory.continuousOn_of_dominated
      (F := fun W ξ ↦ fderiv ℝ (fun W' ↦ E₁ W' ξ) W u₂)
      (bound := fun ξ ↦ bound₂ ξ * ‖u₂‖) ?_ ?_ (hbound₂_int.mul_const ‖u₂‖) ?_).congr hI₁_u₂_eq
    · intro W hW
      exact ((ContinuousLinearMap.apply ℝ ℂ u₂).continuous.comp
        (hcont_F2 W hW)).aestronglyMeasurable
    · intro W hW
      exact ae_of_all _ fun ξ ↦ (ContinuousLinearMap.le_opNorm _ u₂).trans
        (mul_le_mul_of_nonneg_right (hE₁_fderiv_le W hW ξ) (norm_nonneg u₂))
    · refine ae_of_all _ fun ξ ↦ ?_
      have h1 : ContinuousOn (fun W ↦ (fderiv ℝ G₁ (W, ξ)).comp inl7 u₂) B :=
        (ContinuousLinearMap.apply ℝ ℂ u₂).continuous.comp_continuousOn
          (((ContinuousLinearMap.compL ℝ (Fin 7 → ℝ) ((Fin 7 → ℝ) × ℝ) ℂ).flip
            inl7).continuous.comp_continuousOn
            ((hG₁_cd.continuousOn_fderiv_of_isOpen hBU_open le_rfl).comp
              (continuous_id.prodMk continuous_const).continuousOn fun W hW ↦ ⟨hW, trivial⟩))
      exact h1.congr fun W hW ↦ congrFun (congrArg DFunLike.coe (hfderiv_E₁_eq W hW ξ)) u₂
  have hI₀_cd : ContDiffOn ℝ 2 I₀ B := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_apply hB_open.uniqueDiffOn]
    refine ⟨fun W hW ↦ (hI₀_hasFDeriv W hW).differentiableAt.differentiableWithinAt,
      by simp, fun u₁ ↦ ?_⟩
    exact (hI₀_dir_cd u₁).congr fun W hW ↦ by rw [fderivWithin_of_isOpen hB_open hW]
  have hd_eq : ∀ W ∈ B, gtsParamDensity x₀ W = (2 * Real.pi)⁻¹ * (I₀ W).re := by
    intro W hW
    have hWs := mem_gtsSmoothDomain_iff.mp (hB_smooth hW)
    rw [gtsParamDensity_def, gtsDensity_def, Measure.charFunDensity_def]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [charFun_gtsMeasure (W 0) hWs.1.1 hWs.1.2.1 hWs.1.2.2.1.le hWs.1.2.2.2.1.le
      hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2 ξ,
      gtsCharExp_eq_gtsCharExpRaw hWs.1.1 hWs.1.2.1 hWs.2.1 hWs.2.2.1
        hWs.1.2.2.1.le hWs.1.2.2.2.1.le hWs.1.2.2.2.2.1 hWs.1.2.2.2.2.2 ξ]
    rfl
  have hreal_cd : ContDiffOn ℝ 2 (fun W ↦ (2 * Real.pi)⁻¹ * (I₀ W).re) B :=
    contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn hI₀_cd)
  exact (hreal_cd.congr hd_eq).contDiffAt (hB_open.mem_nhds hV_mem)

/-- $C^2$ parameter smoothness of `gtsParamDensity x₀` across `gtsSmoothDomain`. -/
theorem contDiffOn_gtsParamDensity (x₀ : ℝ) :
    ContDiffOn ℝ 2 (gtsParamDensity x₀) gtsSmoothDomain :=
  fun _ hV ↦ (contDiffAt_gtsParamDensity x₀ hV).contDiffWithinAt

/-! ### Discharged GTS Score, Hessian, Symmetry, and Second-Order Optimality -/

/-- First partial derivative of `gtsLogLikelihood` equals `gtsScoreVec` on `gtsSmoothDomain` at
positive sample densities. -/
theorem partialParam_gtsLogLikelihood_eq_gtsScoreVec {m : ℕ} {x : Fin m → ℝ} {V : Fin 7 → ℝ}
    (hV : V ∈ gtsSmoothDomain) (hpos : ∀ i, 0 < gtsParamDensity (x i) V) (j : Fin 7) :
    partialParam (gtsLogLikelihood x) V j = gtsScoreVec x V j := by
  have hll : gtsLogLikelihood x = logLikelihood gtsParamDensity x := funext (gtsLogLikelihood_def x)
  rw [hll, gtsScoreVec_def]
  exact partialParam_logLikelihood_eq_scoreVec
    (fun i ↦ (contDiffAt_gtsParamDensity (x i) hV).differentiableAt two_ne_zero)
    (fun i ↦ (hpos i).ne') j

/-- Second partial derivative of `gtsLogLikelihood` equals `gtsHessianMat` on `gtsSmoothDomain` at
positive sample densities. -/
theorem partialParam_gtsScore_eq_gtsHessianMat {m : ℕ} {x : Fin m → ℝ} {V : Fin 7 → ℝ}
    (hV : V ∈ gtsSmoothDomain) (hpos : ∀ i, 0 < gtsParamDensity (x i) V) (k j : Fin 7) :
    partialParam (fun W ↦ partialParam (gtsLogLikelihood x) W j) V k =
      gtsHessianMat x V k j := by
  have hll : gtsLogLikelihood x = logLikelihood gtsParamDensity x := funext (gtsLogLikelihood_def x)
  rw [hll, gtsHessianMat_def]
  exact partialParam_score_eq_hessianMat (fun i ↦ contDiffAt_gtsParamDensity (x i) hV)
    (fun i ↦ (hpos i).ne') k j

/-- Symmetry of `gtsHessianMat` on `gtsSmoothDomain` at positive sample densities. -/
theorem isSymm_gtsHessianMat {m : ℕ} {x : Fin m → ℝ} {V : Fin 7 → ℝ}
    (hV : V ∈ gtsSmoothDomain) (hpos : ∀ i, 0 < gtsParamDensity (x i) V) :
    (gtsHessianMat x V).IsSymm := by
  rw [gtsHessianMat_def]
  exact isSymm_hessianMat (fun i ↦ contDiffAt_gtsParamDensity (x i) hV) (fun i ↦ (hpos i).ne')

/-- First- and second-order necessary optimality conditions at a local maximizer of
`gtsLogLikelihood` in `gtsSmoothDomain`: $I'(x, V) = 0$ and $U^\top I''(x, V) U \le 0$ for all
$U \in \mathbb{R}^7$. -/
theorem gtsSecondOrderNecessary_of_isLocalMax {m : ℕ} {x : Fin m → ℝ} {V : Fin 7 → ℝ}
    (hV : V ∈ gtsSmoothDomain)
    (hmax : IsLocalMax (gtsLogLikelihood x) V)
    (hpos : ∀ i, 0 < gtsParamDensity (x i) V) :
    gtsScoreVec x V = 0 ∧
      ∀ U : Fin 7 → ℝ, dotProduct U ((gtsHessianMat x V).mulVec U) ≤ 0 := by
  rw [gtsScoreVec_def, gtsHessianMat_def]
  have hmax' : IsLocalMax (logLikelihood gtsParamDensity x) V := by
    rwa [← funext (gtsLogLikelihood_def x)]
  exact second_order_necessary_of_isLocalMax hmax'
    (fun i ↦ contDiffAt_gtsParamDensity (x i) hV) hpos

/-! ### GTS Fractional Fourier Transform Quadrature Convergence -/

/-- Convergence of the symmetric truncated Fourier-inversion integral of
$\exp(\Psi_{\mathrm{GTS}}(\xi))$ on $[-A, A]$ to `gtsDensity` as $A \to \infty$ whenever at
least one side lies in the infinite-activity regime. -/
theorem tendsto_truncatedGtsCharExpIntegral_atTop (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    Tendsto
      (fun A : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ ξ in (-A)..A, (Complex.exp (-(↑ξ * ↑x * Complex.I)) *
          Complex.exp (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ)).re)
      atTop (nhds (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg x)) := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have hint := (hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact).1
  simp_rw [← charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg, gtsDensity_def]
  exact tendsto_truncatedCharFunIntegral_atTop hint x

/-- Two-stage convergence of `frftDensityGrid` on $\xi \mapsto \exp(\Psi_{\mathrm{GTS}}(\xi))$ to
`gtsDensity` for any truncation schedule $A_M \to \infty$ ($A_M \ge 0$), spatial half-width
$B > 0$, and target point $x \in [-B, B]$. -/
theorem exists_frftDensityGrid_tendsto_gtsDensity (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg))
    {A : ℕ → ℝ} (hA_nonneg : ∀ M, 0 ≤ A M) (hA_lim : Tendsto A atTop atTop)
    {B x : ℝ} (hB : 0 < B) (hx : x ∈ Icc (-B) B) :
    ∃ N : ℕ → ℕ, ∃ k : ℕ → ℕ, ∃ hk : ∀ M, k M < N M,
      Tendsto (fun M ↦ frftGridPoint B (N M) ⟨k M, hk M⟩) atTop (nhds x) ∧
      Tendsto
        (fun M ↦ frftDensityGrid
          (fun ξ ↦ Complex.exp (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ))
          (A M) B (N M) ⟨k M, hk M⟩)
        atTop (nhds (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg x)) := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have hint := (hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact).1
  have hcf : (fun ξ ↦ Complex.exp (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ)) =
      charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    funext fun ξ ↦ (charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ).symm
  rw [hcf, gtsDensity_def]
  exact exists_frftDensityGrid_tendsto_charFunDensity hint hA_nonneg hA_lim hB hx

/-- FRFT quadrature grid convergence to `p.density x` for any `p : GTSParams` with at least one
infinite-activity side `(0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)`. -/
theorem GTSParams.exists_frftDensityGrid_tendsto_density (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg))
    {A : ℕ → ℝ} (hA_nonneg : ∀ M, 0 ≤ A M) (hA_lim : Tendsto A atTop atTop)
    {B x : ℝ} (hB : 0 < B) (hx : x ∈ Icc (-B) B) :
    ∃ N : ℕ → ℕ, ∃ k : ℕ → ℕ, ∃ hk : ∀ M, k M < N M,
      Tendsto (fun M ↦ frftGridPoint B (N M) ⟨k M, hk M⟩) atTop (nhds x) ∧
      Tendsto
        (fun M ↦ frftDensityGrid (fun ξ ↦ Complex.exp (p.charExp ξ)) (A M) B (N M) ⟨k M, hk M⟩)
        atTop (nhds (p.density x)) := by
  simp only [GTSParams.charExp_def, GTSParams.density_def]
  exact exists_frftDensityGrid_tendsto_gtsDensity p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg
    p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact hA_nonneg hA_lim hB hx

/-- Closed-form Gamma FRFT quadrature grid convergence to `p.density x` for any `p : GTSParams`
with nonzero stability indices `p.βPos ≠ 0`, `p.βNeg ≠ 0` and at least one infinite-activity
side. -/
theorem GTSParams.exists_frftDensityGrid_charExpRaw_tendsto_density (p : GTSParams)
    (hβPos0 : p.βPos ≠ 0) (hβNeg0 : p.βNeg ≠ 0)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg))
    {A : ℕ → ℝ} (hA_nonneg : ∀ M, 0 ≤ A M) (hA_lim : Tendsto A atTop atTop)
    {B x : ℝ} (hB : 0 < B) (hx : x ∈ Icc (-B) B) :
    ∃ N : ℕ → ℕ, ∃ k : ℕ → ℕ, ∃ hk : ∀ M, k M < N M,
      Tendsto (fun M ↦ frftGridPoint B (N M) ⟨k M, hk M⟩) atTop (nhds x) ∧
      Tendsto
        (fun M ↦ frftDensityGrid (fun ξ ↦ Complex.exp (p.charExpRaw ξ))
          (A M) B (N M) ⟨k M, hk M⟩)
        atTop (nhds (p.density x)) := by
  have hraw : (fun ξ ↦ Complex.exp (p.charExpRaw ξ)) = fun ξ ↦ Complex.exp (p.charExp ξ) :=
    funext fun ξ ↦ congrArg Complex.exp (p.charExp_eq_charExpRaw hβPos0 hβNeg0 ξ).symm
  rw [hraw]
  exact p.exists_frftDensityGrid_tendsto_density hact hA_nonneg hA_lim hB hx

/-- Joint intended-domain non-vacuity witness verifying interior-domain membership, density
continuity, and FRFT quadrature convergence of `fun ξ ↦ Complex.exp (p.charExpRaw ξ)` to
`p.density x` across `GTSParams.symmetricHalf`, `GTSParams.sp500Fit`, `GTSParams.spyFit`, and
`GTSParams.btcFit` on $[-10, 10]$. -/
theorem witness_gts_frft_empirical_fits {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) :
    ∀ p ∈ ([GTSParams.symmetricHalf, GTSParams.sp500Fit,
        GTSParams.spyFit, GTSParams.btcFit] : List GTSParams),
      Continuous p.density ∧ p.toFin7 ∈ gtsInteriorDomain ∧
        ∃ N : ℕ → ℕ, ∃ k : ℕ → ℕ, ∃ hk : ∀ M, k M < N M,
          Tendsto (fun M : ℕ ↦ frftGridPoint 10 (N M) ⟨k M, hk M⟩) atTop (nhds x) ∧
          Tendsto
            (fun M : ℕ ↦ frftDensityGrid (fun ξ ↦ Complex.exp (p.charExpRaw ξ))
              (M : ℝ) 10 (N M) ⟨k M, hk M⟩)
            atTop (nhds (p.density x)) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨hβp, hβn, hαp, hαn, hact⟩ : p.βPos ≠ 0 ∧ p.βNeg ≠ 0 ∧ 0 < p.αPos ∧ 0 < p.αNeg ∧
      ((0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) := by
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨show (1 / 2 : ℝ) ≠ 0 by norm_num, show (1 / 2 : ℝ) ≠ 0 by norm_num,
        zero_lt_one, zero_lt_one, Or.inl ⟨show (0 : ℝ) < 1 / 2 by norm_num, zero_lt_one⟩⟩
    · exact ⟨show (0.5174702 : ℝ) ≠ 0 by norm_num, show (-0.0888191 : ℝ) ≠ 0 by norm_num,
        show (0 : ℝ) < 0.6735391 by norm_num, show (0 : ℝ) < 0.6083026 by norm_num,
        Or.inl ⟨show (0 : ℝ) < 0.5174702 by norm_num, show (0 : ℝ) < 0.6735391 by norm_num⟩⟩
    · exact ⟨show (0.5235145 : ℝ) ≠ 0 by norm_num, show (0.1531474 : ℝ) ≠ 0 by norm_num,
        show (0 : ℝ) < 0.6365290 by norm_num, show (0 : ℝ) < 0.5118005 by norm_num,
        Or.inl ⟨show (0 : ℝ) < 0.5235145 by norm_num, show (0 : ℝ) < 0.6365290 by norm_num⟩⟩
    · exact ⟨show (-0.2560435 : ℝ) ≠ 0 by norm_num, show (0.3863913 : ℝ) ≠ 0 by norm_num,
        show (0 : ℝ) < 1.2868131 by norm_num, show (0 : ℝ) < 0.2771887 by norm_num,
        Or.inr ⟨show (0 : ℝ) < 0.3863913 by norm_num, show (0 : ℝ) < 0.2771887 by norm_num⟩⟩
  exact ⟨(p.hasPDF hact).2.2.1, p.toFin7_mem_gtsInteriorDomain hαp hαn,
    p.exists_frftDensityGrid_charExpRaw_tendsto_density hβp hβn hact Nat.cast_nonneg
      tendsto_natCast_atTop_atTop (by norm_num) hx⟩

/-! ### Strict Positivity of `GTSParams.symmetricHalf.density` and Intended-Domain ML Witness -/

/-- Strict positivity of the canonical symmetric GTS density `GTSParams.symmetricHalf.density`
at the origin. -/
theorem gtsDensity_symmetricHalf_zero_pos :
    0 < GTSParams.symmetricHalf.density 0 := by
  let p := GTSParams.symmetricHalf
  have hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg) :=
    Or.inl ⟨by norm_num [p], by norm_num [p]⟩
  have hint_cf : Integrable (charFun p.measure) := (p.hasPDF hact).1
  have him_zero : ∀ ξ : ℝ, (p.charExp ξ).im = 0 := by
    intro ξ
    rw [GTSParams.charExp_def]
    simp only [p, GTSParams.symmetricHalf_μ, GTSParams.symmetricHalf_βPos,
      GTSParams.symmetricHalf_βNeg, GTSParams.symmetricHalf_αPos, GTSParams.symmetricHalf_αNeg,
      GTSParams.symmetricHalf_lamPos, GTSParams.symmetricHalf_lamNeg]
    rw [gtsCharExp_eq_add (by norm_num) (by norm_num) zero_le_one zero_le_one
      zero_lt_one zero_lt_one ξ]
    let z : ℂ := ∫ y, (Complex.exp (Complex.I * ξ * y) - 1) ∂(oneSidedGTSMeasure (1 / 2) 1 1)
    have hconj : (∫ y, (Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * y) - 1)
        ∂(oneSidedGTSMeasure (1 / 2) 1 1)) = star z := by
      have heq : (fun y : ℝ ↦ Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * (y : ℂ)) - 1) =
          fun y : ℝ ↦ star (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) - 1) := by
        ext y
        simp only [map_sub, map_one, Complex.star_def, ← Complex.exp_conj, map_mul,
          Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
        ring_nf
      rw [heq, Complex.star_def]
      exact integral_conj
    change (Complex.I * ↑(0 : ℝ) * ↑ξ + z +
      ∫ y, (Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * y) - 1)
        ∂(oneSidedGTSMeasure (1 / 2) 1 1)).im = 0
    rw [hconj]
    simp
  have hcf_re : ∀ ξ : ℝ, (charFun p.measure ξ).re = Real.exp (p.charExp ξ).re := by
    intro ξ
    rw [p.charFun_measure ξ]
    have hre_eq : p.charExp ξ = ((p.charExp ξ).re : ℂ) :=
      Complex.ext rfl (by simp [him_zero ξ])
    rw [hre_eq, Complex.exp_ofReal_re, Complex.ofReal_re]
  have hd0 : p.density 0 = (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, Real.exp (p.charExp ξ).re := by
    rw [GTSParams.density_def, gtsDensity_def, Measure.charFunDensity_def, ← GTSParams.measure_def]
    change (2 * Real.pi)⁻¹ *
      (∫ ξ : ℝ, Complex.exp (-(↑ξ * ↑(0 : ℝ) * Complex.I)) * charFun p.measure ξ).re = _
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    have hre_int : (∫ ξ : ℝ, charFun p.measure ξ).re = ∫ ξ : ℝ, (charFun p.measure ξ).re := by
      simpa only [RCLike.re_eq_complex_re] using (integral_re hint_cf).symm
    rw [hre_int]
    congr 1
    exact integral_congr_ae (ae_of_all _ hcf_re)
  have hint_exp : Integrable (fun ξ : ℝ ↦ Real.exp (p.charExp ξ).re) :=
    (Complex.reCLM.integrable_comp hint_cf).congr (ae_of_all _ hcf_re)
  have hint_pos : 0 < ∫ ξ : ℝ, Real.exp (p.charExp ξ).re := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint_exp]
    have hsupp : Function.support (fun ξ : ℝ ↦ Real.exp (p.charExp ξ).re) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne'
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top
  rw [hd0]
  exact mul_pos (inv_pos.mpr Real.two_pi_pos) hint_pos

/-- Neighborhood strict positivity of `gtsParamDensity · GTSParams.symmetricHalf.toFin7` around
the origin. -/
theorem exists_nhds_zero_gtsDensity_symmetricHalf_pos :
    ∃ δ > 0, ∀ y ∈ Ioo (-δ) δ, 0 < gtsParamDensity y GTSParams.symmetricHalf.toFin7 := by
  have hact : (0 < GTSParams.symmetricHalf.βPos ∧ 0 < GTSParams.symmetricHalf.αPos) ∨
      (0 < GTSParams.symmetricHalf.βNeg ∧ 0 < GTSParams.symmetricHalf.αNeg) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hcont : Continuous GTSParams.symmetricHalf.density :=
    (GTSParams.symmetricHalf.hasPDF hact).2.2.1
  have hev : ∀ᶠ y : ℝ in 𝓝 0, 0 < GTSParams.symmetricHalf.density y :=
    hcont.continuousAt.eventually (Ioi_mem_nhds gtsDensity_symmetricHalf_zero_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [gtsParamDensity_toFin7]
  exact hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hy)

/-- Concrete intended-domain maximum-likelihood witness verifying smooth-domain membership and
$C^2$ parameter regularity across `GTSParams.symmetricHalf`, `GTSParams.sp500Fit`,
`GTSParams.spyFit`, and `GTSParams.btcFit`, together with strict sample density positivity,
likelihood exponential recovery, Hessian symmetry, and discharged second-order local optimality
conditions on `Fin (m + 1) → ℝ` at `GTSParams.symmetricHalf.toFin7`. -/
theorem witness_gts_mle_regularity_and_positivity (m : ℕ) :
    (∀ p ∈ ([GTSParams.symmetricHalf, GTSParams.sp500Fit,
        GTSParams.spyFit, GTSParams.btcFit] : List GTSParams),
      p.toFin7 ∈ gtsSmoothDomain ∧
        ∀ x₀ : ℝ, ContDiffAt ℝ 2 (gtsParamDensity x₀) p.toFin7) ∧
    (let V := GTSParams.symmetricHalf.toFin7
     let x : Fin (m + 1) → ℝ := fun _ ↦ 0
     V ∈ gtsSmoothDomain ∧
       (∀ i : Fin (m + 1), ContDiffAt ℝ 2 (gtsParamDensity (x i)) V) ∧
       (∀ i : Fin (m + 1), 0 < gtsParamDensity (x i) V) ∧
       Real.exp (gtsLogLikelihood x V) = gtsLikelihood x V ∧
       (gtsHessianMat x V).IsSymm ∧
       (IsLocalMax (gtsLogLikelihood x) V →
         gtsScoreVec x V = 0 ∧
           ∀ U : Fin 7 → ℝ, dotProduct U ((gtsHessianMat x V).mulVec U) ≤ 0)) := by
  have hbench : ∀ p ∈ ([GTSParams.symmetricHalf, GTSParams.sp500Fit,
      GTSParams.spyFit, GTSParams.btcFit] : List GTSParams),
      p.toFin7 ∈ gtsSmoothDomain := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact GTSParams.toFin7_mem_gtsSmoothDomain (by norm_num) (by norm_num)
        zero_lt_one zero_lt_one (Or.inl (by norm_num))
    · exact GTSParams.toFin7_mem_gtsSmoothDomain
        (show (0.5174702 : ℝ) ≠ 0 by norm_num) (show (-0.0888191 : ℝ) ≠ 0 by norm_num)
        (show (0 : ℝ) < 0.6735391 by norm_num) (show (0 : ℝ) < 0.6083026 by norm_num)
        (Or.inl (show (0 : ℝ) < 0.5174702 by norm_num))
    · exact GTSParams.toFin7_mem_gtsSmoothDomain
        (show (0.5235145 : ℝ) ≠ 0 by norm_num) (show (0.1531474 : ℝ) ≠ 0 by norm_num)
        (show (0 : ℝ) < 0.6365290 by norm_num) (show (0 : ℝ) < 0.5118005 by norm_num)
        (Or.inl (show (0 : ℝ) < 0.5235145 by norm_num))
    · exact GTSParams.toFin7_mem_gtsSmoothDomain
        (show (-0.2560435 : ℝ) ≠ 0 by norm_num) (show (0.3863913 : ℝ) ≠ 0 by norm_num)
        (show (0 : ℝ) < 1.2868131 by norm_num) (show (0 : ℝ) < 0.2771887 by norm_num)
        (Or.inr (show (0 : ℝ) < 0.3863913 by norm_num))
  refine ⟨fun p hp ↦ ⟨hbench p hp, fun x₀ ↦ contDiffAt_gtsParamDensity x₀ (hbench p hp)⟩, ?_⟩
  dsimp only
  have hV : GTSParams.symmetricHalf.toFin7 ∈ gtsSmoothDomain :=
    hbench GTSParams.symmetricHalf (by simp)
  have hpos : ∀ i : Fin (m + 1),
      0 < gtsParamDensity ((fun _ : Fin (m + 1) ↦ (0 : ℝ)) i) GTSParams.symmetricHalf.toFin7 :=
    fun _ ↦ by simpa using gtsDensity_symmetricHalf_zero_pos
  exact ⟨hV, fun _ ↦ contDiffAt_gtsParamDensity _ hV, hpos,
    exp_gtsLogLikelihood hpos, isSymm_gtsHessianMat hV hpos,
    fun hmax ↦ gtsSecondOrderNecessary_of_isLocalMax hV hmax hpos⟩

end Papers.arxiv_2205_00586
