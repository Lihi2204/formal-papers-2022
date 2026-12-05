module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14987.SlopeMalliavin

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Variance Identity and Cross-Correlation Lemmas for the 1D KPZ Equation

Formalization of **Lemma 1** (`\label{Variance}`) and **Lemma 2** (`\label{CrossFor}`) from
`arXiv:2208.14987v1` (*On the two-point function of the one-dimensional KPZ equation* by
Sergio I. López and Leandro P. R. Pimentel).

## Main declarations

* `kpzVarianceAux`: auxiliary annealed polymer endpoint functional $G_t(x)$ from Lemma `1`.
* `variance_kpzHeight_eq`: **Lemma 1** (`\label{Variance}`), proving
  $g_t(x) = \mathbf{Var}[h_t(x)] = \mathbf{Var}[h_t(0)] - \sigma^2 |x| + 2\sigma^2 G_t(x)$.
* `integral_inner_malliavinDeriv_kpzSlope_eq`: **Lemma 2** (first identity, `\label{CrossFor}`),
  proving $\mathbb{E}[\langle DX_t(\phi_2), \phi_1 \rangle] = \sigma \mathbb{E}_{0,t}[(\phi_2 \star
  \phi_1)(Y)]$.
* `integral_abs_inner_malliavinDeriv_kpzSlope_le`: **Lemma 2** (second inequality,
  `\label{CrossFor}`), proving $\mathbb{E}[|\langle DX_t(\phi_2), \phi_1 \rangle|] \le
  \sigma \mathbb{E}_{0,t}[(|\phi'_2| \star |\psi_1|)(Y)]$.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Section `2`, Lemma `1` (`\label{Variance}`, lines `271–295`): `kpzVarianceAux`,
    `variance_kpzHeight_eq`.
  - Section `2`, Lemma `2` (`\label{CrossFor}`, lines `297–325`):
    `integral_inner_malliavinDeriv_kpzSlope_eq`, `integral_abs_inner_malliavinDeriv_kpzSlope_le`.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

section TwoPointLemmas

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

/-! ### 1. Lemma 1: Variance Representation in Terms of the Polymer Endpoint -/

/-- Auxiliary polymer endpoint functional $G_t(x)$ from Lemma `1` (`\label{Variance}`):
$\mathbb{E}_{0,t}[\max(0, \min(x, x + Y))]$ for $x \ge 0$, and
$\mathbb{E}_{0,t}[-\min(0, \max(x, x + Y))]$ for $x < 0$. -/
noncomputable def kpzVarianceAux (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t x : ℝ) : ℝ :=
  if 0 ≤ x then
    annealedExpectation P Z W σ 0 t (fun y ↦ max 0 (min x (x + y)))
  else
    annealedExpectation P Z W σ 0 t (fun y ↦ -min 0 (max x (x + y)))

/-- Definitional expansion of `kpzVarianceAux`. -/
lemma kpzVarianceAux_def (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t x : ℝ) :
    kpzVarianceAux P Z W σ t x =
      if 0 ≤ x then
        annealedExpectation P Z W σ 0 t (fun y ↦ max 0 (min x (x + y)))
      else
        annealedExpectation P Z W σ 0 t (fun y ↦ -min 0 (max x (x + y))) := by
  unfold kpzVarianceAux; rfl

/-- Evaluation of `kpzVarianceAux` for `0 ≤ x`. -/
@[simp] lemma kpzVarianceAux_of_nonneg (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    kpzVarianceAux P Z W σ t x =
      annealedExpectation P Z W σ 0 t (fun y ↦ max 0 (min x (x + y))) := by
  simp [kpzVarianceAux, hx]

/-- Evaluation of `kpzVarianceAux` for `x ≤ 0`. -/
lemma kpzVarianceAux_of_nonpos (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kpzVarianceAux P Z W σ t x =
      annealedExpectation P Z W σ 0 t (fun y ↦ -min 0 (max x (x + y))) := by
  rcases hx.eq_or_lt with rfl | hx_neg
  · simp [kpzVarianceAux, annealedExpectation_def]
  · simp [kpzVarianceAux, not_le.mpr hx_neg]

/-- Evaluation of `kpzVarianceAux` at `x = 0`. -/
lemma kpzVarianceAux_zero (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) :
    kpzVarianceAux P Z W σ t 0 = 0 := by
  simp [kpzVarianceAux, annealedExpectation_def]

private lemma integrable_uncurry_bounded_mul_quenchedDensity
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hC : ∀ y : ℝ, |f y| ≤ C) :
    Integrable (Function.uncurry fun y ω ↦ f y * quenchedDensity Z W σ x t y ω)
      (volume.prod P) := by
  have h0 := hZ.integrable_quenched_exp ht x 0
  have h0' : Integrable (Function.uncurry fun y ω ↦ quenchedDensity Z W σ x t y ω)
      (volume.prod P) := by simpa using h0
  refine (h0'.const_mul (max C 0)).mono'
    ((hf_meas.comp measurable_fst).aestronglyMeasurable.mul h0'.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  dsimp [Function.uncurry]
  rw [abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht x p.1 p.2)]
  exact mul_le_mul_of_nonneg_right ((hC p.1).trans (le_max_left C 0))
    (quenchedDensity_nonneg hZ ht x p.1 p.2)

private lemma aestronglyMeasurable_quenchedExpectation_bounded [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hC : ∀ y : ℝ, |f y| ≤ C) :
    AEStronglyMeasurable (quenchedExpectation Z W σ x t f) P := by
  have hprod := integrable_uncurry_bounded_mul_quenchedDensity hZ ht x hf_meas hC
  exact (Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
    MeasurableEquiv.prodComm.measurableEmbedding |>.mpr
    hprod.aestronglyMeasurable).integral_prod_right'

/-- **Lemma 1** (`\label{Variance}`): for $t > 0$ and $x \in \mathbb{R}$,
$g_t(x) = \mathbf{Var}[h_t(x)] = \mathbf{Var}[h_t(0)] - \sigma^2 |x| + 2\sigma^2 G_t(x)$. -/
theorem variance_kpzHeight_eq
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kpzScaling P Z W σ t x =
      kpzScaling P Z W σ t 0 - σ ^ 2 * |x| + 2 * σ ^ 2 * kpzVarianceAux P Z W σ t x := by
  have := hτ.isonormal.isProbabilityMeasure
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  have := isProbabilityMeasure_annealedMeasure hZ ht x
  let htx : Ω → ℝ := kpzHeight Z W σ t x
  let h0x : Ω → ℝ := kpzHeight Z W σ 0 x
  have hh0_ae : h0x =ᵐ[P] fun ω ↦ σ * I (signedIndicatorLp x) ω := by
    filter_upwards [hZ.wiener_modification x] with ω hω
    dsimp [h0x]; rw [kpzHeight_zero, hω, twoSidedWiener_apply]
  have htx_memLp : MemLp htx 2 P := hZ.memLp_log_partition ht x
  have hh0_memLp : MemLp h0x 2 P :=
    ((hτ.isonormal.memLp (signedIndicatorLp x) ENNReal.ofNat_ne_top).const_mul σ).ae_eq hh0_ae.symm
  have hh0_mean : (∫ ω, h0x ω ∂P) = 0 := by
    rw [integral_congr_ae hh0_ae, integral_const_mul, hτ.isonormal.integral_eq_zero, mul_zero]
  have hh0_var : Var[h0x; P] = σ ^ 2 * |x| := by
    rw [variance_congr hh0_ae, variance_const_mul, hτ.isonormal.variance_eq_norm_sq,
      norm_signedIndicatorLp_sq]
  have hvar_sub : Var[fun ω ↦ htx ω - h0x ω; P] =
      Var[htx; P] - 2 * cov[htx, h0x; P] + Var[h0x; P] :=
    variance_sub htx_memLp hh0_memLp
  have hcov_eq : cov[htx, h0x; P] = ∫ ω, htx ω * h0x ω ∂P := by
    rw [covariance_eq_sub htx_memLp hh0_memLp, hh0_mean, mul_zero, sub_zero]
    rfl
  have hvar_id : Var[htx; P] = Var[kpzHeight Z W σ t 0; P] - σ ^ 2 * |x| +
      2 * ∫ ω, htx ω * h0x ω ∂P := by
    have hstat := variance_kpzHeight_sub_zero hZ ht x
    dsimp [htx, h0x] at hvar_sub hcov_eq hh0_var ⊢
    linarith
  let g_x : ℝ → ℝ := fun y ↦ inner ℝ (signedIndicatorLp y) (signedIndicatorLp x)
  have hg_x_cont : Continuous g_x := continuous_inner_signedIndicatorLp (signedIndicatorLp x)
  have hg_x_eq : g_x = fun y ↦ ∫ u : ℝ, signedIndicator y u * signedIndicator x u := by
    ext y
    dsimp only [g_x]
    rw [inner_signedIndicatorLp_eq]
    refine integral_congr_ae ((coeFn_signedIndicatorLp x).mono fun u hu ↦ ?_)
    dsimp only at hu ⊢; rw [hu]
  have hg_x_bound : ∀ y : ℝ, |g_x y| ≤ |x| := fun y ↦ by
    rw [hg_x_eq]; dsimp only
    rcases le_total 0 x with hx | hx
    · rw [integral_signedIndicator_mul_of_nonneg hx y, abs_of_nonneg (le_max_left _ _),
        abs_of_nonneg hx]
      exact max_le hx (min_le_left x y)
    · rw [integral_signedIndicator_mul_of_nonpos hx y, abs_neg,
        abs_of_nonpos (min_le_left _ _), abs_of_nonpos hx]
      have h1 : -x ≥ 0 := neg_nonneg.mpr hx
      have h2 : x ≤ min 0 (max x y) := le_min hx (le_max_left x y)
      linarith
  have hibp : (∫ ω, htx ω * I (signedIndicatorLp x) ω ∂P) =
      σ * ∫ ω, quenchedExpectation Z W σ x t g_x ω ∂P := by
    let F' : ℝ → Ω → ℝ := fun ε ω ↦
      σ * quenchedExpectation Z W σ x t g_x (τ (ε • signedIndicatorLp x) ω)
    have hF'_0_meas : AEStronglyMeasurable (F' 0) P := by
      have heq : F' 0 = fun ω ↦ σ * quenchedExpectation Z W σ x t g_x ω := funext fun ω ↦ by
        dsimp [F']; rw [zero_smul, quenchedExpectation_shift_zero hZ ht]
      rw [heq]
      exact (aestronglyMeasurable_quenchedExpectation_bounded hZ ht x hg_x_cont.measurable
        hg_x_bound).const_mul σ
    have hq_bound : ∀ ω' : Ω, |quenchedExpectation Z W σ x t g_x ω'| ≤ |x| := fun ω' ↦ by
      rw [quenchedExpectation_def]
      refine abs_integral_le_integral_abs.trans ((integral_mono
        ((integrable_quenchedDensity hZ ht x ω').const_mul |x| |>.mono'
          ((hg_x_cont.measurable.mul
            (measurable_quenchedDensity hZ ht x ω')).aestronglyMeasurable.norm)
          (Eventually.of_forall fun y ↦ by
            dsimp only [Pi.mul_apply]
            rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (quenchedDensity_nonneg hZ ht x y ω')]
            exact mul_le_mul_of_nonneg_right (hg_x_bound y)
              (quenchedDensity_nonneg hZ ht x y ω')))
        ((integrable_quenchedDensity hZ ht x ω').const_mul |x|) fun y ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht x y ω')]
          exact (mul_le_mul_of_nonneg_right (hg_x_bound y)
            (quenchedDensity_nonneg hZ ht x y ω')).trans_eq (by ring)).trans_eq ?_)
      rw [integral_const_mul, integral_quenchedDensity_eq_one hZ ht x ω', mul_one]
    have h1 := integral_mul_isonormal_eq_integral_inner_malliavinDeriv hτ
      htx_memLp.aestronglyMeasurable htx_memLp (signedIndicatorLp x)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (F' := F') hF'_0_meas
      (bound := fun _ ↦ |σ| * |x|)
      (Eventually.of_forall fun ω ε _ ↦ by
        dsimp [F']; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq_bound _) (abs_nonneg _))
      (integrable_const _)
      (Eventually.of_forall fun ω ε _ ↦
        hasDerivAt_kpzHeight_shift hZ ht x ω (signedIndicatorLp x) ε)
      (Eventually.of_forall fun ω ↦ by
        dsimp [F', htx]
        rw [zero_smul, quenchedExpectation_shift_zero hZ ht, malliavinDeriv_kpzHeight hZ ht x ω,
          real_inner_smul_left, inner_quenchedSignedIndicatorLp_eq hZ ht x ω])
    rw [h1]
    simp_rw [htx, malliavinDeriv_kpzHeight hZ ht x, real_inner_smul_left,
      inner_quenchedSignedIndicatorLp_eq hZ ht x]
    rw [integral_const_mul]
  have hcross : (∫ ω, htx ω * h0x ω ∂P) = σ ^ 2 * kpzVarianceAux P Z W σ t x := by
    have hmul_ae : (fun ω ↦ htx ω * h0x ω) =ᵐ[P]
        fun ω ↦ σ * (htx ω * I (signedIndicatorLp x) ω) := by
      filter_upwards [hh0_ae] with ω hω
      rw [hω]; ring
    rw [integral_congr_ae hmul_ae, integral_const_mul, hibp, ← mul_assoc, ← sq]
    congr 1
    have hprod_g : Integrable (Function.uncurry fun y ω ↦ g_x y * quenchedDensity Z W σ x t y ω)
        (volume.prod P) :=
      integrable_uncurry_bounded_mul_quenchedDensity hZ ht x hg_x_cont.measurable hg_x_bound
    rw [← annealedExpectation_eq_integral_quenchedExpectation hZ ht x hprod_g]
    have hg_int : Integrable g_x (annealedMeasure P Z W σ x t) :=
      Integrable.of_bound hg_x_cont.aestronglyMeasurable |x|
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_x_bound y)
    rw [annealedExpectation_eq_add hZ ht x hg_int]
    rcases le_or_gt 0 x with hx | hx
    · rw [kpzVarianceAux_of_nonneg P Z W σ t hx]
      congr 1; ext y
      rw [hg_x_eq]; dsimp only
      rw [integral_signedIndicator_mul_of_nonneg hx (x + y)]
    · rw [kpzVarianceAux_of_nonpos P Z W σ t hx.le]
      congr 1; ext y
      rw [hg_x_eq]; dsimp only
      rw [integral_signedIndicator_mul_of_nonpos hx.le (x + y)]
  rw [kpzScaling_def, kpzScaling_def, hvar_id, hcross]
  ring

/-! ### 2. Lemma 2: Cross-Correlation and Absolute Malliavin Pairing Bounds -/

private lemma abs_primitiveZero_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |primitiveZero φ x| ≤ C := by
  rcases exists_support_bounds_contDiff_one hφ hc with ⟨R, _, hR_pos, _, _, hφ_out, _, _⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn with ⟨M, hM⟩
  refine ⟨max M 0 * (2 * R), by positivity, fun x ↦ ?_⟩
  rw [primitiveZero_def]
  refine abs_integral_le_of_Icc_bound hR_pos.le
    (hφ.continuous.measurable.mul (measurable_signedIndicator x)).aestronglyMeasurable
    (fun u hu ↦ by
      have h0 : φ u = 0 := hφ_out u fun hm ↦ hu ⟨hm.1.le, hm.2.le⟩
      simp [h0])
    (fun u hu ↦ ?_)
  rw [abs_mul]
  exact (mul_le_mul ((hM u hu).trans (le_max_left M 0)) (abs_signedIndicator_le_one x u)
    (abs_nonneg _) (le_max_right M 0)).trans_eq (mul_one _)

private lemma integral_deriv_mul_primitiveZero_add_eq_neg_crossCorrelation
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    (y : ℝ) :
    (∫ z : ℝ, deriv φ₂ z * primitiveZero φ₁ (z + y)) = -crossCorrelation φ₂ φ₁ y := by
  rcases exists_support_bounds_contDiff_one hφ₂ hc₂ with
    ⟨R, _, hR_pos, _, hsupp₂, hφ₂_out, hd₂_out, _⟩
  have hprim_eq : primitiveZero φ₁ = fun x ↦ ∫ u in (0 : ℝ)..x, φ₁ u :=
    funext fun x ↦ integral_signedIndicator_mul_eq_intervalIntegral φ₁ x
  have hprim_cont : Continuous (primitiveZero φ₁) := by
    rw [hprim_eq]
    exact intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₁.continuous.intervalIntegrable _ _) 0
  have hftc : ∀ z : ℝ, HasDerivAt (fun s ↦ primitiveZero φ₁ (s + y)) (φ₁ (z + y)) z := fun z ↦ by
    have hd1 : HasDerivAt (primitiveZero φ₁) (φ₁ (z + y)) (z + y) := by
      rw [hprim_eq]
      exact intervalIntegral.integral_hasDerivAt_right
        (hφ₁.continuous.intervalIntegrable 0 (z + y))
        (hφ₁.continuous.stronglyMeasurableAtFilter _ _) hφ₁.continuous.continuousAt
    exact (hd1.comp z ((hasDerivAt_id z).add_const y)).congr_deriv (mul_one _)
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (f := fun z ↦ φ₂ z * primitiveZero φ₁ (z + y))
    (fun z _ ↦ (hφ₂.differentiable one_ne_zero z).hasDerivAt.mul (hftc z))
    ((((hφ₂.continuous_deriv le_rfl).mul
      (hprim_cont.comp (continuous_id.add (continuous_const (y := y))))).add
      (hφ₂.continuous.mul
        (hφ₁.continuous.comp (continuous_id.add
          (continuous_const (y := y)))))).intervalIntegrable _ _)
  have hadd := intervalIntegral.integral_add (μ := volume)
    (((hφ₂.continuous_deriv le_rfl).mul
      (hprim_cont.comp (continuous_id.add (continuous_const (y := y))))).intervalIntegrable (-R) R)
    ((hφ₂.continuous.mul
      (hφ₁.continuous.comp (continuous_id.add
        (continuous_const (y := y))))).intervalIntegrable (-R) R)
  change (∫ z in -R..R, deriv φ₂ z * primitiveZero φ₁ (z + y) + φ₂ z * φ₁ (z + y)) =
    (∫ z in -R..R, deriv φ₂ z * primitiveZero φ₁ (z + y)) +
      (∫ z in -R..R, φ₂ z * φ₁ (z + y)) at hadd
  rw [hφ₂_out R (by simp), hφ₂_out (-R) (by simp), zero_mul, zero_mul, sub_zero, hadd,
    intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
      simp [hd₂_out z hz]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
      simp [hφ₂_out z fun h ↦ hz ⟨h.1.le, h.2.le⟩])] at h0
  rw [← crossCorrelation_def φ₂ φ₁ y] at h0
  linarith

private lemma measurable_quenchedExpectation_primitiveZero_right
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t)
    {φ₁ : ℝ → ℝ} {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁)
    (ω : Ω) :
    Measurable (fun z : ℝ ↦ quenchedExpectation Z W σ z t (primitiveZero φ₁) ω) := by
  have heq : (fun z : ℝ ↦ quenchedExpectation Z W σ z t (primitiveZero φ₁) ω) =
      fun z ↦ quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) φ₁_lp) ω := by
    ext z; congr 1; funext y
    rw [inner_signedIndicatorLp_eq, primitiveZero_def]
    exact (integral_congr_ae (hφ₁_lp.mono fun u hu ↦ by rw [hu, mul_comm])).symm
  rw [heq]
  exact measurable_quenchedExpectation_inner_right hZ ht φ₁_lp ω

private lemma aestronglyMeasurable_uncurry_quenchedExpectation_primitiveZero
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) {φ₁ : ℝ → ℝ} {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)}
    (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁) :
    AEStronglyMeasurable (Function.uncurry fun z ω ↦
      quenchedExpectation Z W σ z t (primitiveZero φ₁) ω) (volume.prod P) := by
  let g : ℕ → ℝ → Ω → ℝ := fun n z ω ↦
    ((n + 1 : ℝ) / σ) * (kpzHeight Z W σ t z (τ ((1 / (n + 1 : ℝ)) • φ₁_lp) ω) -
      kpzHeight Z W σ t z ω)
  have hprim_eq : ∀ y : ℝ, inner ℝ (signedIndicatorLp y) φ₁_lp = primitiveZero φ₁ y := fun y ↦ by
    rw [inner_signedIndicatorLp_eq, primitiveZero_def]
    exact integral_congr_ae (hφ₁_lp.mono fun u hu ↦ by dsimp; rw [hu, mul_comm])
  have hlim : Tendsto (fun n (p : ℝ × Ω) ↦ g n p.1 p.2) atTop
      (𝓝 (Function.uncurry fun z ω ↦ quenchedExpectation Z W σ z t (primitiveZero φ₁) ω)) := by
    rw [tendsto_pi_nhds]; rintro ⟨z, ω⟩
    dsimp [g, Function.uncurry]
    have hd := hasDerivAt_kpzHeight_shift hZ ht z ω φ₁_lp 0
    rw [zero_smul, quenchedExpectation_shift_zero hZ ht] at hd
    simp_rw [hprim_eq] at hd
    have hmul := (tendsto_const_nhds (x := (1 / σ))).mul ((hd.tendsto_slope_zero).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ (div_pos zero_lt_one (Nat.cast_add_one_pos n)).ne')))
    rw [one_div, inv_mul_cancel_left₀ hZ.sigma_pos.ne'] at hmul
    refine hmul.congr fun n ↦ ?_
    simp only [Function.comp_apply, zero_smul, zero_add, smul_eq_mul, kpzHeight_shift_zero hZ ht]
    field_simp
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
    (Eventually.of_forall fun p ↦ tendsto_pi_nhds.mp hlim p)
  exact aemeasurable_uncurry_of_tendsto_nhdsLT
    (fun z ↦ ((aestronglyMeasurable_shift_comp hτ
      (hZ.memLp_log_partition ht z).aestronglyMeasurable _).sub
      (hZ.memLp_log_partition ht z).aestronglyMeasurable).const_mul _)
    (fun z ω ↦ (((hZ.height_continuous ht _).tendsto z).sub
      ((hZ.height_continuous ht _).tendsto z) |>.const_mul _).mono_left nhdsWithin_le_nhds)

/-- **Lemma 2 (first identity)** (`\label{CrossFor}`): for $t > 0$ and
$\phi_1, \phi_2 \in C_c^1(\mathbb{R})$,
$\mathbb{E}[\langle DX_t(\phi_2), \phi_1 \rangle] =
\sigma \mathbb{E}_{0,t}[(\phi_2 \star \phi_1)(Y)]$. -/
theorem integral_inner_malliavinDeriv_kpzSlope_eq
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁) :
    (∫ ω, inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp ∂P) =
      σ * annealedExpectation P Z W σ 0 t (crossCorrelation φ₂ φ₁) := by
  have := hτ.isonormal.isProbabilityMeasure
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  rcases exists_support_bounds_contDiff_one hφ₂ hc₂ with
    ⟨R, M_φ, hR_pos, hM_φ_nonneg, _, _, hd₂_out, hM_φ_bound⟩
  rcases abs_primitiveZero_le hφ₁ hc₁ with ⟨C₁, hC₁_nn, hC₁_bound⟩
  have hq_bound : ∀ (z : ℝ) (ω : Ω),
      |quenchedExpectation Z W σ z t (primitiveZero φ₁) ω| ≤ C₁ := fun z ω ↦ by
    rw [quenchedExpectation_def]
    refine abs_integral_le_integral_abs.trans ((integral_mono
      ((integrable_quenchedDensity hZ ht z ω).const_mul C₁ |>.mono'
        ((((intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₁.continuous.intervalIntegrable _ _)
          0).congr fun x ↦
          (integral_signedIndicator_mul_eq_intervalIntegral φ₁ x).symm).measurable.mul
          (measurable_quenchedDensity hZ ht z ω)).aestronglyMeasurable.norm)
        (Eventually.of_forall fun y ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
          exact mul_le_mul_of_nonneg_right (hC₁_bound y) (quenchedDensity_nonneg hZ ht z y ω)))
      ((integrable_quenchedDensity hZ ht z ω).const_mul C₁) fun y ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
        exact (mul_le_mul_of_nonneg_right (hC₁_bound y)
          (quenchedDensity_nonneg hZ ht z y ω)).trans_eq (by ring)).trans_eq ?_)
    rw [integral_const_mul, integral_quenchedDensity_eq_one hZ ht z ω, mul_one]
  have hint_zω : Integrable (Function.uncurry fun z ω ↦
      deriv φ₂ z * quenchedExpectation Z W σ z t (primitiveZero φ₁) ω) (volume.prod P) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun z ω ↦
        deriv φ₂ z * quenchedExpectation Z W σ z t (primitiveZero φ₁) ω) (volume.prod P) :=
      ((hφ₂.continuous_deriv le_rfl).measurable.comp measurable_fst).aestronglyMeasurable.mul
        (aestronglyMeasurable_uncurry_quenchedExpectation_primitiveZero hτ hZ ht hφ₁_lp)
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun z ↦ Integrable.of_bound
      ((aestronglyMeasurable_quenchedExpectation_bounded hZ ht z
        ((intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₁.continuous.intervalIntegrable _ _)
          0).congr fun x ↦
          (integral_signedIndicator_mul_eq_intervalIntegral φ₁ x).symm).measurable
        hC₁_bound).const_mul (deriv φ₂ z))
      (|deriv φ₂ z| * C₁) (Eventually.of_forall fun ω ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hq_bound z ω) (abs_nonneg _)),
      integrable_of_Icc_bound R (M_φ * C₁) hm.norm.integral_prod_right'
        (fun z hz ↦ by dsimp [Function.uncurry]; simp [hd₂_out z hz])
        (fun z _ ↦ ?_)⟩
    dsimp only [Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg fun _ : Ω ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ : Ω ↦ norm_nonneg _)
      (integrable_const (M_φ * C₁)) (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM_φ_bound z) (hq_bound z ω) (abs_nonneg _) hM_φ_nonneg)).trans_eq
      (by simp)
  have hprim_cont : Continuous (primitiveZero φ₁) :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₁.continuous.intervalIntegrable _ _)
      0).congr fun x ↦ (integral_signedIndicator_mul_eq_intervalIntegral φ₁ x).symm
  have hswap1 : (∫ ω, inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp ∂P) =
      -σ * ∫ z : ℝ, deriv φ₂ z *
        annealedExpectation P Z W σ 0 t (fun y ↦ primitiveZero φ₁ (z + y)) := by
    simp_rw [inner_malliavinDeriv_kpzSlope_eq hZ ht hφ₂ hc₂ hφ₁_lp]
    rw [integral_const_mul, ← integral_integral_swap hint_zω]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    have := isProbabilityMeasure_annealedMeasure hZ ht z
    have hprod_p : Integrable (Function.uncurry fun y ω ↦
        primitiveZero φ₁ y * quenchedDensity Z W σ z t y ω) (volume.prod P) :=
      integrable_uncurry_bounded_mul_quenchedDensity hZ ht z hprim_cont.measurable hC₁_bound
    have hann_int : Integrable (primitiveZero φ₁) (annealedMeasure P Z W σ z t) :=
      Integrable.of_bound hprim_cont.aestronglyMeasurable C₁
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC₁_bound y)
    rw [← annealedExpectation_eq_integral_quenchedExpectation hZ ht z hprod_p,
      annealedExpectation_eq_add hZ ht z hann_int]
  have hint_zy : Integrable (Function.uncurry fun z y : ℝ ↦
      deriv φ₂ z * primitiveZero φ₁ (z + y))
      (volume.prod (annealedMeasure P Z W σ 0 t)) := by
    have hm : Measurable (Function.uncurry fun z y : ℝ ↦
        deriv φ₂ z * primitiveZero φ₁ (z + y)) :=
      ((hφ₂.continuous_deriv le_rfl).measurable.comp measurable_fst).mul
        (hprim_cont.measurable.comp (measurable_fst.add measurable_snd))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦ Integrable.of_bound
      ((hprim_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable.const_mul
        (deriv φ₂ z))
      (|deriv φ₂ z| * C₁) (ae_of_all _ fun y ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC₁_bound _) (abs_nonneg _)),
      integrable_of_Icc_bound R (M_φ * C₁) hm.aestronglyMeasurable.norm.integral_prod_right'
        (fun z hz ↦ by dsimp [Function.uncurry]; simp [hd₂_out z hz])
        (fun z _ ↦ ?_)⟩
    dsimp only [Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg fun _ : ℝ ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ : ℝ ↦ norm_nonneg _)
      (integrable_const (M_φ * C₁)) (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM_φ_bound z) (hC₁_bound _) (abs_nonneg _) hM_φ_nonneg)).trans_eq
      (by simp)
  rw [hswap1]
  simp_rw [annealedExpectation_def]
  have hswap2 : (∫ z : ℝ, deriv φ₂ z * ∫ y : ℝ, primitiveZero φ₁ (z + y)
      ∂annealedMeasure P Z W σ 0 t) =
      ∫ y : ℝ, (∫ z : ℝ, deriv φ₂ z * primitiveZero φ₁ (z + y))
        ∂annealedMeasure P Z W σ 0 t := by
    have hmul_in : (fun z : ℝ ↦ deriv φ₂ z * ∫ y : ℝ, primitiveZero φ₁ (z + y)
        ∂annealedMeasure P Z W σ 0 t) =
        fun z : ℝ ↦ ∫ y : ℝ, deriv φ₂ z * primitiveZero φ₁ (z + y)
          ∂annealedMeasure P Z W σ 0 t :=
      funext fun z ↦ (integral_const_mul (deriv φ₂ z) _).symm
    rw [hmul_in]
    exact integral_integral_swap (μ := volume) (ν := annealedMeasure P Z W σ 0 t) hint_zy
  rw [hswap2]
  have hint_y : (∫ y : ℝ, (∫ z : ℝ, deriv φ₂ z * primitiveZero φ₁ (z + y))
      ∂annealedMeasure P Z W σ 0 t) =
      ∫ y : ℝ, -crossCorrelation φ₂ φ₁ y ∂annealedMeasure P Z W σ 0 t :=
    integral_congr_ae (ae_of_all (annealedMeasure P Z W σ 0 t) fun y ↦
      integral_deriv_mul_primitiveZero_add_eq_neg_crossCorrelation hφ₁ hφ₂ hc₂ y)
  rw [hint_y, integral_neg]
  ring

/-- **Lemma 2 (second inequality)** (`\label{CrossFor}`): for $t > 0$ and
$\phi_1, \phi_2 \in C_c^1(\mathbb{R})$,
$\mathbb{E}[|\langle D X_t(\phi_2), \phi_1 \rangle|] \le
\sigma \mathbb{E}_{0,t}[(|\phi'_2| \star |\psi_1|)(Y)]$. -/
theorem integral_abs_inner_malliavinDeriv_kpzSlope_le
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁) :
    (∫ ω, |inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp| ∂P) ≤
      σ * annealedExpectation P Z W σ 0 t
        (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)) := by
  have := hτ.isonormal.isProbabilityMeasure
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  rcases exists_support_bounds_contDiff_one hφ₂ hc₂ with
    ⟨R, M_φ, hR_pos, hM_φ_nonneg, _, _, hd₂_out, hM_φ_bound⟩
  rcases abs_primitiveZero_le hφ₁ hc₁ with ⟨C₁, hC₁_nn, hC₁_bound⟩
  have hprim_cont : Continuous (primitiveZero φ₁) :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₁.continuous.intervalIntegrable _ _)
      0).congr fun x ↦ (integral_signedIndicator_mul_eq_intervalIntegral φ₁ x).symm
  have hprim_deriv : ∀ y : ℝ, HasDerivAt (primitiveZero φ₁) (φ₁ y) y := fun y ↦ by
    have heq : primitiveZero φ₁ = fun x ↦ ∫ u in (0 : ℝ)..x, φ₁ u :=
      funext fun x ↦ integral_signedIndicator_mul_eq_intervalIntegral φ₁ x
    rw [heq]
    exact intervalIntegral.integral_hasDerivAt_right
      (hφ₁.continuous.intervalIntegrable 0 y)
      (hφ₁.continuous.stronglyMeasurableAtFilter _ _) hφ₁.continuous.continuousAt
  let r : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ div_pos zero_lt_one (Nat.cast_add_one_pos n)
  let G : ℕ → ℝ → ℝ := fun n y ↦
    Real.sqrt (primitiveZero φ₁ y ^ 2 + r n) - Real.sqrt (r n)
  let G' : ℕ → ℝ → ℝ := fun n y ↦
    (primitiveZero φ₁ y / Real.sqrt (primitiveZero φ₁ y ^ 2 + r n)) * φ₁ y
  have hG_deriv : ∀ (n : ℕ) (y : ℝ), HasDerivAt (G n) (G' n y) y := fun n y ↦ by
    have hpos : 0 < primitiveZero φ₁ y ^ 2 + r n :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (hr_pos n)
    refine (((Real.hasDerivAt_sqrt hpos.ne').comp y
      (((hprim_deriv y).pow 2).add_const (r n))).sub_const (Real.sqrt (r n))).congr_deriv ?_
    dsimp [G']
    have hsq : Real.sqrt (primitiveZero φ₁ y ^ 2 + r n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [pow_one]
    field_simp [hsq]
  have hG'_cont : ∀ n : ℕ, Continuous (G' n) := fun n ↦
    ((hprim_cont.div (Real.continuous_sqrt.comp ((hprim_cont.pow 2).add continuous_const))
      (fun y ↦ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (hr_pos n))).ne')).mul hφ₁.continuous)
  have hG'_mem : ∀ n : ℕ, MemLp (G' n) 2 volume := fun n ↦
    (hG'_cont n).memLp_of_hasCompactSupport hc₁.mul_left
  let h_n : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n ↦ (hG'_mem n).toLp (G' n)
  have hG_inner : ∀ (n : ℕ) (y : ℝ), inner ℝ (signedIndicatorLp y) (h_n n) = G n y :=
    fun n y ↦ by
      rw [inner_signedIndicatorLp_eq,
        integral_congr_ae ((hG'_mem n).coeFn_toLp.mono fun u hu ↦ by
          rw [hu, mul_comm]),
        integral_signedIndicator_mul_eq_intervalIntegral,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG_deriv n u)
          ((hG'_cont n).intervalIntegrable 0 y)]
      have h0 : primitiveZero φ₁ 0 = 0 := by simp [primitiveZero_def]
      simp [G, h0]
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hG_lim : ∀ (z : ℝ) (ω : Ω), Tendsto (fun n ↦ quenchedExpectation Z W σ z t (G n) ω)
      atTop (𝓝 (quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω)) := by
    intro z ω
    simp_rw [quenchedExpectation_def]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ C₁ * quenchedDensity Z W σ z t y ω)
      (fun n ↦ ((Real.continuous_sqrt.comp ((hprim_cont.pow 2).add continuous_const)).sub
        continuous_const).measurable.mul (measurable_quenchedDensity hZ ht z ω)
        |>.aestronglyMeasurable)
      ((integrable_quenchedDensity hZ ht z ω).const_mul C₁)
      (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · have hG_nn : 0 ≤ G n y := sub_nonneg.mpr
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      have hG_le : G n y ≤ |primitiveZero φ₁ y| := by
        have h1 : Real.sqrt (primitiveZero φ₁ y ^ 2 + r n) ≤
            |primitiveZero φ₁ y| + Real.sqrt (r n) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have hsq1 : |primitiveZero φ₁ y| ^ 2 = primitiveZero φ₁ y ^ 2 := sq_abs _
          have hsq2 : Real.sqrt (r n) ^ 2 = r n := Real.sq_sqrt (hr_pos n).le
          have hnn : 0 ≤ |primitiveZero φ₁ y| * Real.sqrt (r n) :=
            mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
          nlinarith
        dsimp [G]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG_nn,
        abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
      exact mul_le_mul_of_nonneg_right (hG_le.trans (hC₁_bound y))
        (quenchedDensity_nonneg hZ ht z y ω)
    · have hlim_y : Tendsto (fun n ↦ G n y) atTop (𝓝 |primitiveZero φ₁ y|) := by
        have h1 : Tendsto (fun n ↦ Real.sqrt (primitiveZero φ₁ y ^ 2 + r n)) atTop
            (𝓝 (Real.sqrt (primitiveZero φ₁ y ^ 2 + 0))) :=
          (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hr_lim)
        rw [add_zero, Real.sqrt_sq_eq_abs] at h1
        have h2 : Tendsto (fun n ↦ Real.sqrt (r n)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hr_lim
        rw [Real.sqrt_zero] at h2
        simpa [G] using h1.sub h2
      exact hlim_y.mul_const _
  have hq_abs_right : ∀ ω : Ω, Measurable (fun z : ℝ ↦
      quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω) := fun ω ↦ by
    refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun z ↦ hG_lim z ω)
    have heq : (fun z : ℝ ↦ quenchedExpectation Z W σ z t (G n) ω) =
        fun z ↦ quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) (h_n n)) ω :=
      funext fun z ↦ congrArg (fun f ↦ quenchedExpectation Z W σ z t f ω)
        (funext fun y ↦ (hG_inner n y).symm)
    rw [heq]
    exact measurable_quenchedExpectation_inner_right hZ ht (h_n n) ω
  have hq_abs_meas : AEStronglyMeasurable (Function.uncurry fun z ω ↦
      quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω) (volume.prod P) := by
    have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (Function.uncurry fun z ω ↦
        quenchedExpectation Z W σ z t (G n) ω) (volume.prod P) := fun n ↦ by
      let g_n : ℕ → ℝ → Ω → ℝ := fun m z ω ↦
        ((m + 1 : ℝ) / σ) * (kpzHeight Z W σ t z (τ ((1 / (m + 1 : ℝ)) • h_n n) ω) -
          kpzHeight Z W σ t z ω)
      have hlim_n : Tendsto (fun m (p : ℝ × Ω) ↦ g_n m p.1 p.2) atTop
          (𝓝 (Function.uncurry fun z ω ↦ quenchedExpectation Z W σ z t (G n) ω)) := by
        rw [tendsto_pi_nhds]; rintro ⟨z, ω⟩
        dsimp [g_n, Function.uncurry]
        have hd := hasDerivAt_kpzHeight_shift hZ ht z ω (h_n n) 0
        rw [zero_smul, quenchedExpectation_shift_zero hZ ht] at hd
        simp_rw [hG_inner n] at hd
        have hmul := (tendsto_const_nhds (x := (1 / σ))).mul ((hd.tendsto_slope_zero).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun m ↦ (div_pos zero_lt_one (Nat.cast_add_one_pos m)).ne')))
        rw [one_div, inv_mul_cancel_left₀ hZ.sigma_pos.ne'] at hmul
        refine hmul.congr fun m ↦ ?_
        simp only [Function.comp_apply, zero_smul, zero_add, smul_eq_mul,
          kpzHeight_shift_zero hZ ht]
        field_simp
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ ?_)
        (Eventually.of_forall fun p ↦ tendsto_pi_nhds.mp hlim_n p)
      exact aemeasurable_uncurry_of_tendsto_nhdsLT
        (fun z ↦ ((aestronglyMeasurable_shift_comp hτ
          (hZ.memLp_log_partition ht z).aestronglyMeasurable _).sub
          (hZ.memLp_log_partition ht z).aestronglyMeasurable).const_mul _)
        (fun z ω ↦ (((hZ.height_continuous ht _).tendsto z).sub
          ((hZ.height_continuous ht _).tendsto z) |>.const_mul _).mono_left
          nhdsWithin_le_nhds)
    exact aestronglyMeasurable_of_tendsto_ae atTop hG_meas
      (Eventually.of_forall fun p ↦ hG_lim p.1 p.2)
  have hpt : ∀ ω : Ω, |inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp| ≤
      σ * ∫ z : ℝ, |deriv φ₂ z| *
        quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω := by
    intro ω
    rw [inner_malliavinDeriv_kpzSlope_eq hZ ht hφ₂ hc₂ hφ₁_lp, abs_mul, abs_neg,
      abs_of_pos hZ.sigma_pos]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono
      (integrable_of_Icc_bound R (M_φ * C₁)
        ((hφ₂.continuous_deriv le_rfl).aestronglyMeasurable.mul
          (measurable_quenchedExpectation_primitiveZero_right hZ ht
            hφ₁_lp ω).aestronglyMeasurable).norm
        (fun z hz ↦ by simp [hd₂_out z hz]) (fun z _ ↦ by
          rw [abs_abs, abs_mul]
          refine mul_le_mul (hM_φ_bound z) ?_ (abs_nonneg _) hM_φ_nonneg
          rw [quenchedExpectation_def]
          exact abs_integral_le_integral_abs.trans ((integral_mono
            ((integrable_quenchedDensity hZ ht z ω).const_mul C₁ |>.mono'
              ((hprim_cont.measurable.mul
                (measurable_quenchedDensity hZ ht z ω)).aestronglyMeasurable.norm)
              (Eventually.of_forall fun y ↦ by
                dsimp only [Pi.mul_apply]
                rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
                exact mul_le_mul_of_nonneg_right (hC₁_bound y)
                  (quenchedDensity_nonneg hZ ht z y ω)))
            ((integrable_quenchedDensity hZ ht z ω).const_mul C₁) fun y ↦ by
              dsimp only [Pi.mul_apply]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
              exact (mul_le_mul_of_nonneg_right (hC₁_bound y)
                (quenchedDensity_nonneg hZ ht z y ω)).trans_eq (by ring)).trans_eq (by
                  rw [integral_const_mul, integral_quenchedDensity_eq_one hZ ht z ω, mul_one]))))
      (integrable_of_Icc_bound R (M_φ * C₁)
        ((hφ₂.continuous_deriv le_rfl).aestronglyMeasurable.norm.mul
          (hq_abs_right ω).aestronglyMeasurable)
        (fun z hz ↦ by simp [hd₂_out z hz]) (fun z _ ↦ by
          have hq_nn : 0 ≤ quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω := by
            rw [quenchedExpectation_def]
            exact integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _)
              (quenchedDensity_nonneg hZ ht z y ω)
          rw [abs_mul, abs_abs, abs_of_nonneg hq_nn]
          refine mul_le_mul (hM_φ_bound z) ?_ hq_nn hM_φ_nonneg
          rw [quenchedExpectation_def]
          exact (integral_mono
            ((integrable_quenchedDensity hZ ht z ω).const_mul C₁ |>.mono'
              ((hprim_cont.norm.measurable.mul
                (measurable_quenchedDensity hZ ht z ω)).aestronglyMeasurable)
              (Eventually.of_forall fun y ↦ by
                dsimp only [Pi.mul_apply]
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs,
                  abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
                exact mul_le_mul_of_nonneg_right (hC₁_bound y)
                  (quenchedDensity_nonneg hZ ht z y ω)))
            ((integrable_quenchedDensity hZ ht z ω).const_mul C₁) fun y ↦ by
              dsimp only [Pi.mul_apply]
              exact (mul_le_mul_of_nonneg_right (hC₁_bound y)
                (quenchedDensity_nonneg hZ ht z y ω)).trans_eq (by ring)).trans_eq (by
                  rw [integral_const_mul, integral_quenchedDensity_eq_one hZ ht z ω, mul_one])))
      fun z ↦ ?_)) hZ.sigma_pos.le
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [quenchedExpectation_def, quenchedExpectation_def]
    refine abs_integral_le_integral_abs.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      |>.le)
    rw [abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
  have hint_abs_zω : Integrable (Function.uncurry fun z ω ↦
      |deriv φ₂ z| * quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω)
      (volume.prod P) := by
    have hq_abs_bound : ∀ (z : ℝ) (ω : Ω),
        |quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω| ≤ C₁ := fun z ω ↦ by
      rw [quenchedExpectation_def, abs_of_nonneg (integral_nonneg fun y ↦
        mul_nonneg (abs_nonneg _) (quenchedDensity_nonneg hZ ht z y ω))]
      exact (integral_mono
        ((integrable_quenchedDensity hZ ht z ω).const_mul C₁ |>.mono'
          ((hprim_cont.norm.measurable.mul
            (measurable_quenchedDensity hZ ht z ω)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            dsimp only [Pi.mul_apply]
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs,
              abs_of_nonneg (quenchedDensity_nonneg hZ ht z y ω)]
            exact mul_le_mul_of_nonneg_right (hC₁_bound y)
              (quenchedDensity_nonneg hZ ht z y ω)))
        ((integrable_quenchedDensity hZ ht z ω).const_mul C₁) fun y ↦ by
          dsimp only [Pi.mul_apply]
          exact (mul_le_mul_of_nonneg_right (hC₁_bound y)
            (quenchedDensity_nonneg hZ ht z y ω)).trans_eq (by ring)).trans_eq (by
              rw [integral_const_mul, integral_quenchedDensity_eq_one hZ ht z ω, mul_one])
    have hm : AEStronglyMeasurable (Function.uncurry fun z ω ↦
        |deriv φ₂ z| * quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω)
        (volume.prod P) :=
      ((hφ₂.continuous_deriv le_rfl).measurable.norm.comp measurable_fst).aestronglyMeasurable.mul
        hq_abs_meas
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun z ↦ Integrable.of_bound
      ((aestronglyMeasurable_quenchedExpectation_bounded hZ ht z hprim_cont.norm.measurable
        (fun y ↦ by simpa using hC₁_bound y)).const_mul |deriv φ₂ z|)
      (|deriv φ₂ z| * C₁) (Eventually.of_forall fun ω ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        exact mul_le_mul_of_nonneg_left (hq_abs_bound z ω) (abs_nonneg _)),
      integrable_of_Icc_bound R (M_φ * C₁) hm.norm.integral_prod_right'
        (fun z hz ↦ by dsimp [Function.uncurry]; simp [hd₂_out z hz])
        (fun z _ ↦ ?_)⟩
    dsimp only [Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg fun _ : Ω ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ : Ω ↦ norm_nonneg _)
      (integrable_const (M_φ * C₁)) (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_abs]
        exact mul_le_mul (hM_φ_bound z) (hq_abs_bound z ω) (abs_nonneg _) hM_φ_nonneg)).trans_eq
      (by simp)
  have hint_abs_zy : Integrable (Function.uncurry fun z y : ℝ ↦
      |deriv φ₂ z| * |primitiveZero φ₁ (z + y)|)
      (volume.prod (annealedMeasure P Z W σ 0 t)) := by
    have hm : Measurable (Function.uncurry fun z y : ℝ ↦
        |deriv φ₂ z| * |primitiveZero φ₁ (z + y)|) :=
      ((hφ₂.continuous_deriv le_rfl).measurable.norm.comp measurable_fst).mul
        (hprim_cont.norm.measurable.comp (measurable_fst.add measurable_snd))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦ Integrable.of_bound
      ((hprim_cont.norm.comp (continuous_const.add continuous_id)).aestronglyMeasurable.const_mul
        |deriv φ₂ z|)
      (|deriv φ₂ z| * C₁) (ae_of_all _ fun y ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul_of_nonneg_left (hC₁_bound _) (abs_nonneg _)),
      integrable_of_Icc_bound R (M_φ * C₁) hm.aestronglyMeasurable.norm.integral_prod_right'
        (fun z hz ↦ by dsimp [Function.uncurry]; simp [hd₂_out z hz])
        (fun z _ ↦ ?_)⟩
    dsimp only [Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg fun _ : ℝ ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ : ℝ ↦ norm_nonneg _)
      (integrable_const (M_φ * C₁)) (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul (hM_φ_bound z) (hC₁_bound _) (abs_nonneg _) hM_φ_nonneg)).trans_eq
      (by simp)
  have hswap_abs : (∫ ω, (∫ z : ℝ, |deriv φ₂ z| *
      quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω) ∂P) =
      ∫ z : ℝ, |deriv φ₂ z| *
        annealedExpectation P Z W σ 0 t (fun y ↦ |primitiveZero φ₁ (z + y)|) := by
    rw [← integral_integral_swap hint_abs_zω]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    have := isProbabilityMeasure_annealedMeasure hZ ht z
    have hprod_p : Integrable (Function.uncurry fun y ω ↦
        |primitiveZero φ₁ y| * quenchedDensity Z W σ z t y ω) (volume.prod P) :=
      integrable_uncurry_bounded_mul_quenchedDensity hZ ht z hprim_cont.norm.measurable
        (fun y ↦ by simpa using hC₁_bound y)
    have hann_int : Integrable (fun y ↦ |primitiveZero φ₁ y|) (annealedMeasure P Z W σ z t) :=
      Integrable.of_bound hprim_cont.norm.aestronglyMeasurable C₁
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC₁_bound y)
    rw [← annealedExpectation_eq_integral_quenchedExpectation hZ ht z hprod_p,
      annealedExpectation_eq_add hZ ht z hann_int]
  calc (∫ ω, |inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp| ∂P)
      ≤ ∫ ω, (σ * ∫ z : ℝ, |deriv φ₂ z| *
          quenchedExpectation Z W σ z t (fun u ↦ |primitiveZero φ₁ u|) ω) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hint_abs_zω.integral_prod_right.const_mul σ) (Eventually.of_forall hpt)
    _ = σ * ∫ z : ℝ, |deriv φ₂ z| *
          annealedExpectation P Z W σ 0 t (fun y ↦ |primitiveZero φ₁ (z + y)|) := by
        rw [integral_const_mul, hswap_abs]
    _ = σ * annealedExpectation P Z W σ 0 t
          (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)) := by
        simp_rw [annealedExpectation_def]
        have hswap2_abs : (∫ z : ℝ, |deriv φ₂ z| * ∫ y : ℝ, |primitiveZero φ₁ (z + y)|
            ∂annealedMeasure P Z W σ 0 t) =
            ∫ y : ℝ, (∫ z : ℝ, |deriv φ₂ z| * |primitiveZero φ₁ (z + y)|)
              ∂annealedMeasure P Z W σ 0 t := by
          have hmul_in : (fun z : ℝ ↦ |deriv φ₂ z| * ∫ y : ℝ, |primitiveZero φ₁ (z + y)|
              ∂annealedMeasure P Z W σ 0 t) =
              fun z : ℝ ↦ ∫ y : ℝ, |deriv φ₂ z| * |primitiveZero φ₁ (z + y)|
                ∂annealedMeasure P Z W σ 0 t :=
            funext fun z ↦ (integral_const_mul |deriv φ₂ z| _).symm
          rw [hmul_in]
          exact integral_integral_swap (μ := volume) (ν := annealedMeasure P Z W σ 0 t) hint_abs_zy
        rw [hswap2_abs]
        exact congrArg (σ * ·)
          (integral_congr_ae (ae_of_all (annealedMeasure P Z W σ 0 t) fun y ↦
            (crossCorrelation_def (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|) y).symm))

end TwoPointLemmas

end Papers.arxiv_2208_14987
