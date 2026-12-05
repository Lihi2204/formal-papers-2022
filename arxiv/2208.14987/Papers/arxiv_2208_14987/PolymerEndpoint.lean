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

public import Papers.arxiv_2208_14987.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.IdentDistrib

/-!
# Polymer Endpoint Measure, Symmetry, and Spatial Stationarity

Positivity and normalization of the stochastic heat equation partition function $Z_t(x)$,
quenched and annealed polymer endpoint laws (`Eqs. (1.3)–(1.5)`), reflection symmetry at the
origin, spatial translation stationarity, and distributional invariance of $h_t(x) - h_0(x)$ for
`arXiv:2208.14987v1` (*On the two-point function of the one-dimensional KPZ equation* by
Sergio I. López and Leandro P. R. Pimentel).

## Main declarations

* `integrable_shePartition_integrand`, `shePartition_pos`: integrability and strict positivity of
  the Cole–Hopf partition function $Z_t(x) > 0$.
* `quenchedDensity_pos`, `quenchedDensity_nonneg`, `integrable_quenchedDensity`,
  `integral_quenchedDensity_eq_one`, `quenchedExpectation_const`: positivity, integrability, and
  unit normalization of the quenched polymer endpoint density $p_{x,t}(y)$ (`Eq. (1.3)`).
* `annealedDensity_nonneg`, `integrable_annealedDensity`, `integral_annealedDensity_eq_one`,
  `isProbabilityMeasure_annealedMeasure`, `noAtoms_annealedMeasure`, `annealedMeasure_apply`,
  `annealedExpectation_eq_integral_quenchedExpectation`: probability measure structure,
  atomlessness, and Fubini identities for the annealed endpoint law $\mathbb{P}_{x,t}$
  (`Eq. (1.4)`).
* `annealedDensity_neg_eq`, `annealedMeasure_map_neg`, `annealedMeasure_Ioi_neg_eq_Iic`,
  `annealedMeasure_Iic_zero_eq_half`: spatial reflection symmetry of $\mathbb{P}_{0,t}$ around
  $0$.
* `annealedDensity_add_eq`, `annealedMeasure_eq_map_add`, `annealedExpectation_eq_add`: spatial
  translation stationarity $\mathbb{P}_{x,t}[Y \in A] = \mathbb{P}_{0,t}[x + Y \in A]$
  (`Eq. (1.5)`).
* `identDistrib_kpzHeight_sub_zero`, `variance_kpzHeight_sub_zero`: distributional identity
  $h_t(x) - h_0(x) \stackrel{d}{=} h_t(0)$ and variance equality (`Lemma 1`, line 281).

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Eq. `(1.2)` (`\label{GreenSHE}`): `shePartition_pos`.
  - Eq. `(1.3)` (`\label{quenched}`): `quenchedDensity_pos`, `integral_quenchedDensity_eq_one`.
  - Eq. `(1.4)` (`\label{end-point}`): `isProbabilityMeasure_annealedMeasure`,
    `annealedMeasure_apply`, `annealedExpectation_eq_integral_quenchedExpectation`.
  - Eq. `(1.5)` (`\label{stat}`): `annealedMeasure_map_neg`, `annealedMeasure_eq_map_add`,
    `annealedExpectation_eq_add`.
  - Lemma `1` (`\label{Variance}`, line 281): `identDistrib_kpzHeight_sub_zero`,
    `variance_kpzHeight_sub_zero`.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Partition Function and Quenched Polymer Endpoint Density -/

section QuenchedEndpoint

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

/-- Integrability of the Cole–Hopf integrand $y \mapsto Z_t(x,y) e^{\sigma W(y)}$ against
Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_shePartition_integrand (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    Integrable (fun y : ℝ ↦ Z t x y ω * Real.exp (σ * W y ω)) volume := by
  obtain ⟨C, hC⟩ := hZ.wiener_sublinear ω
  have hcont : Continuous (fun y : ℝ ↦ Z t x y ω * Real.exp (σ * W y ω)) :=
    (hZ.kernel_continuous ht x ω).mul
      (Real.continuous_exp.comp (continuous_const.mul (hZ.wiener_continuous ω)))
  have hdom : Integrable (fun y : ℝ ↦ Real.exp (σ * C) * (Real.exp (σ * |y|) * Z t x y ω))
      volume :=
    (hZ.integrable_kernel_exp ht x σ ω).const_mul (Real.exp (σ * C))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have hk : 0 < Z t x y ω := hZ.kernel_pos ht x y ω
  have hw : σ * W y ω ≤ σ * C + σ * |y| := by
    have h1 : W y ω ≤ C + |y| := (le_abs_self (W y ω)).trans (hC y)
    nlinarith [hZ.sigma_pos]
  rw [Real.norm_of_nonneg (mul_nonneg hk.le (Real.exp_nonneg _))]
  calc Z t x y ω * Real.exp (σ * W y ω)
      ≤ Z t x y ω * Real.exp (σ * C + σ * |y|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hk.le
    _ = Real.exp (σ * C) * (Real.exp (σ * |y|) * Z t x y ω) := by
        rw [Real.exp_add]
        ring

/-- Strict positivity of the SHE partition function $Z_t(x) > 0$ for $t > 0$. -/
theorem shePartition_pos (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    0 < shePartition Z W σ t x ω := by
  rw [shePartition_def, integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦
      mul_nonneg (hZ.kernel_pos ht x y ω).le (Real.exp_nonneg _))
    (integrable_shePartition_integrand hZ ht x ω)]
  have hsupp : Function.support (fun y : ℝ ↦ Z t x y ω * Real.exp (σ * W y ω)) = Set.univ := by
    ext y
    simp [(hZ.kernel_pos ht x y ω).ne']
  rw [hsupp]
  simp

/-- Strict positivity of the quenched polymer endpoint density $p_{x,t}(y) > 0$. -/
theorem quenchedDensity_pos (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) (ω : Ω) :
    0 < quenchedDensity Z W σ x t y ω := by
  rw [quenchedDensity_def]
  exact div_pos (mul_pos (hZ.kernel_pos ht x y ω) (Real.exp_pos _)) (shePartition_pos hZ ht x ω)

/-- Nonnegativity of the quenched polymer endpoint density $p_{x,t}(y) \ge 0$. -/
theorem quenchedDensity_nonneg (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) (ω : Ω) :
    0 ≤ quenchedDensity Z W σ x t y ω :=
  (quenchedDensity_pos hZ ht x y ω).le

/-- Lebesgue integrability of the quenched polymer endpoint density $y \mapsto p_{x,t}(y)$. -/
theorem integrable_quenchedDensity (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    Integrable (fun y : ℝ ↦ quenchedDensity Z W σ x t y ω) volume := by
  simp_rw [quenchedDensity_def]
  exact (integrable_shePartition_integrand hZ ht x ω).div_const _

/-- Unit total mass $\int_{\mathbb{R}} p_{x,t}(y)\,\mathrm{d}y = 1$ of the quenched polymer
endpoint density (`Eq. (1.3)`). -/
theorem integral_quenchedDensity_eq_one (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    (∫ y : ℝ, quenchedDensity Z W σ x t y ω) = 1 := by
  simp_rw [quenchedDensity_def]
  rw [integral_div, ← shePartition_def, div_self (shePartition_pos hZ ht x ω).ne']

/-- Quenched expectation of a constant function equals that constant. -/
theorem quenchedExpectation_const (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x c : ℝ) (ω : Ω) :
    quenchedExpectation Z W σ x t (fun _ ↦ c) ω = c := by
  rw [quenchedExpectation_def, integral_const_mul, integral_quenchedDensity_eq_one hZ ht x ω,
    mul_one]

end QuenchedEndpoint

/-! ### 2. Annealed Polymer Endpoint Law and Fubini Identities -/

section AnnealedEndpoint

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

/-- Nonnegativity of the annealed polymer endpoint density $\mathbf{E}[p_{x,t}(y)] \ge 0$. -/
theorem annealedDensity_nonneg (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 ≤ annealedDensity P Z W σ x t y := by
  rw [annealedDensity_def]
  exact integral_nonneg fun ω ↦ quenchedDensity_nonneg hZ ht x y ω

/-- Lebesgue integrability of the annealed polymer endpoint density
$y \mapsto \mathbf{E}[p_{x,t}(y)]$. -/
theorem integrable_annealedDensity (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ annealedDensity P Z W σ x t y) volume := by
  simpa using hZ.integrable_annealed_exp ht x 0

/-- Unit total mass $\int_{\mathbb{R}} \mathbf{E}[p_{x,t}(y)]\,\mathrm{d}y = 1$ of the annealed
polymer endpoint density. -/
theorem integral_annealedDensity_eq_one [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, annealedDensity P Z W σ x t y) = 1 := by
  have hprod : Integrable (Function.uncurry (fun y ω ↦ quenchedDensity Z W σ x t y ω))
      (volume.prod P) := by
    simpa using hZ.integrable_quenched_exp ht x 0
  simp_rw [annealedDensity_def]
  rw [integral_integral_swap hprod]
  simp_rw [integral_quenchedDensity_eq_one hZ ht x]
  simp

/-- The annealed polymer endpoint measure $\mathbb{P}_{x,t}$ is a probability measure on
$\mathbb{R}$ (`Eq. (1.4)`). -/
theorem isProbabilityMeasure_annealedMeasure [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IsProbabilityMeasure (annealedMeasure P Z W σ x t) := by
  refine ⟨?_⟩
  rw [annealedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_annealedDensity hZ ht x)
      (Filter.Eventually.of_forall fun y ↦ annealedDensity_nonneg hZ ht x y),
    integral_annealedDensity_eq_one hZ ht x, ENNReal.ofReal_one]

/-- The annealed polymer endpoint measure $\mathbb{P}_{x,t}$ is atomless. -/
theorem noAtoms_annealedMeasure (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t : ℝ) :
    NullSingletonClass (annealedMeasure P Z W σ x t) := by
  rw [annealedMeasure_def]
  exact ⟨fun y ↦ withDensity_absolutelyContinuous _ _ (measure_singleton y)⟩

/-- Tonelli representation $\mathbb{P}_{x,t}[Y \in A] = \mathbf{E}\bigl[\int_A p_{x,t}(y)\,
\mathrm{d}y\bigr]$ of the annealed polymer endpoint measure (`Eq. (1.4)`). -/
theorem annealedMeasure_apply [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    annealedMeasure P Z W σ x t A =
      ∫⁻ ω, ∫⁻ y in A, ENNReal.ofReal (quenchedDensity Z W σ x t y ω) ∂volume ∂P := by
  have hprod : Integrable (Function.uncurry (fun y ω ↦ quenchedDensity Z W σ x t y ω))
      (volume.prod P) := by
    simpa using hZ.integrable_quenched_exp ht x 0
  have hae : ∀ᵐ y ∂volume,
      ENNReal.ofReal (annealedDensity P Z W σ x t y) =
        ∫⁻ ω, ENNReal.ofReal (quenchedDensity Z W σ x t y ω) ∂P := by
    filter_upwards [hprod.prod_right_ae] with y hy
    dsimp only [Function.uncurry] at hy
    rw [annealedDensity_def, ofReal_integral_eq_lintegral_ofReal hy
      (Filter.Eventually.of_forall fun ω ↦ quenchedDensity_nonneg hZ ht x y ω)]
  rw [annealedMeasure_def, withDensity_apply _ hA, lintegral_congr_ae (ae_restrict_of_ae hae)]
  have hmeas : AEMeasurable
      (Function.uncurry (fun y ω ↦ ENNReal.ofReal (quenchedDensity Z W σ x t y ω)))
      ((volume.restrict A).prod P) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hprod.aemeasurable).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact lintegral_lintegral_swap hmeas

/-- Representation of the annealed polymer endpoint expectation as a Lebesgue integral against
`annealedDensity`. -/
theorem annealedExpectation_eq_integral_mul (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ) :
    annealedExpectation P Z W σ x t f = ∫ y : ℝ, f y * annealedDensity P Z W σ x t y := by
  have hae : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (annealedDensity P Z W σ x t y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (integrable_annealedDensity hZ ht x).aemeasurable
  rw [annealedExpectation_def, annealedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hae
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (annealedDensity_nonneg hZ ht x y), smul_eq_mul, mul_comm]

/-- Fubini identity $\mathbb{E}_{x,t}[f(Y)] = \mathbf{E}[E_{x,t}[f(Y)]]$ (`Eq. (1.4)`). -/
theorem annealedExpectation_eq_integral_quenchedExpectation [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) (x : ℝ) {f : ℝ → ℝ}
    (hf : Integrable (Function.uncurry (fun y ω ↦ f y * quenchedDensity Z W σ x t y ω))
      (volume.prod P)) :
    annealedExpectation P Z W σ x t f = ∫ ω, quenchedExpectation Z W σ x t f ω ∂P := by
  rw [annealedExpectation_eq_integral_mul hZ ht x f]
  simp_rw [annealedDensity_def, ← integral_const_mul, quenchedExpectation_def]
  exact integral_integral_swap hf

end AnnealedEndpoint

/-! ### 3. Spatial Reflection Symmetry and Translation Stationarity -/

section SymmetryAndStationarity

private lemma measurable_pathIntegral (σ : ℝ) :
    Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ ∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u)) := by
  have heval : Continuous
      (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × ℝ ↦ q.1.1 q.2 * Real.exp (σ * q.1.2 q.2)) :=
    (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))))
  exact heval.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_pathDensity (σ y : ℝ) :
    Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦
      p.1 y * Real.exp (σ * p.2 y) / ∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u)) := by
  have heval_y : Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ p.1 y * Real.exp (σ * p.2 y)) :=
    ((continuous_eval.comp (continuous_fst.prodMk continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_eval.comp (continuous_snd.prodMk continuous_const))))).measurable
  exact heval_y.div (measurable_pathIntegral σ)

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

/-- Spatial reflection symmetry $\mathbf{E}[p_{0,t}(-y)] = \mathbf{E}[p_{0,t}(y)]$ of the
annealed polymer endpoint density at $x = 0$. -/
theorem annealedDensity_neg_eq (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    annealedDensity P Z W σ 0 t (-y) = annealedDensity P Z W σ 0 t y := by
  have hid := (hZ.reflection_law_zero ht).comp (measurable_pathDensity σ y)
  have hL : (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦
        p.1 y * Real.exp (σ * p.2 y) / ∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u)) ∘
      (fun ω ↦ ((⟨fun u : ℝ ↦ Z t 0 (-u) ω,
          (hZ.kernel_continuous ht 0 ω).comp continuous_neg⟩ : C(ℝ, ℝ)),
        (⟨fun u : ℝ ↦ W (-u) ω, (hZ.wiener_continuous ω).comp continuous_neg⟩ : C(ℝ, ℝ)))) =
      fun ω ↦ quenchedDensity Z W σ 0 t (-y) ω := by
    ext ω
    simp only [Function.comp_apply, ContinuousMap.coe_mk, quenchedDensity_def, shePartition_def]
    congr 1
    exact (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg ℝ)
      (fun u : ℝ ↦ Z t 0 u ω * Real.exp (σ * W u ω))
  have hR : (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦
        p.1 y * Real.exp (σ * p.2 y) / ∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u)) ∘
      (fun ω ↦ ((⟨fun u : ℝ ↦ Z t 0 u ω, hZ.kernel_continuous ht 0 ω⟩ : C(ℝ, ℝ)),
        (⟨fun u : ℝ ↦ W u ω, hZ.wiener_continuous ω⟩ : C(ℝ, ℝ)))) =
      fun ω ↦ quenchedDensity Z W σ 0 t y ω := by
    ext ω
    simp [quenchedDensity_def, shePartition_def]
  rw [hL, hR] at hid
  simpa only [annealedDensity_def] using hid.integral_eq

/-- Reflection invariance of the annealed polymer endpoint measure $\mathbb{P}_{0,t}$ under
$y \mapsto -y$. -/
theorem annealedMeasure_map_neg (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) :
    (annealedMeasure P Z W σ 0 t).map Neg.neg = annealedMeasure P Z W σ 0 t := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, annealedMeasure_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hpt : (Neg.neg ⁻¹' s).indicator
        (fun y ↦ ENNReal.ofReal (annealedDensity P Z W σ 0 t y)) =
      fun y ↦ s.indicator (fun z ↦ ENNReal.ofReal (annealedDensity P Z W σ 0 t z)) (-y) := by
    ext y
    by_cases hy : -y ∈ s <;> simp [hy, annealedDensity_neg_eq hZ ht y]
  rw [hpt]
  exact (Measure.measurePreserving_neg volume).lintegral_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (s.indicator fun z ↦ ENNReal.ofReal (annealedDensity P Z W σ 0 t z))

/-- Symmetry identity $\mathbb{P}_{0,t}(Y > -x) = \mathbb{P}_{0,t}(Y \le x)$. -/
theorem annealedMeasure_Ioi_neg_eq_Iic (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    annealedMeasure P Z W σ 0 t (Set.Ioi (-x)) = annealedMeasure P Z W σ 0 t (Set.Iic x) := by
  have := noAtoms_annealedMeasure P Z W σ 0 t
  have hpre : Neg.neg ⁻¹' Set.Iic x = Set.Ici (-x) := by
    ext y
    simp
  have hunion : Set.Ici (-x) = {-x} ∪ Set.Ioi (-x) := by
    ext y
    simp [le_iff_eq_or_lt, eq_comm]
  conv_rhs =>
    rw [← annealedMeasure_map_neg hZ ht, Measure.map_apply measurable_neg measurableSet_Iic,
      hpre, hunion, measure_union (by simp) measurableSet_Ioi, measure_singleton, zero_add]

/-- At the origin $y = 0$, the annealed polymer endpoint CDF satisfies
$\mathbb{P}_{0,t}(Y \le 0) = 1/2$. -/
theorem annealedMeasure_Iic_zero_eq_half [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) :
    annealedMeasure P Z W σ 0 t (Set.Iic 0) = 1 / 2 := by
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  have hsym : annealedMeasure P Z W σ 0 t (Set.Ioi 0) =
      annealedMeasure P Z W σ 0 t (Set.Iic 0) := by
    simpa using annealedMeasure_Ioi_neg_eq_Iic hZ ht 0
  have htot : annealedMeasure P Z W σ 0 t (Set.Iic 0) +
      annealedMeasure P Z W σ 0 t (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Iic_union_Ioi, measure_univ]
  rw [hsym, ← two_mul] at htot
  calc annealedMeasure P Z W σ 0 t (Set.Iic 0)
      = 2⁻¹ * (2 * annealedMeasure P Z W σ 0 t (Set.Iic 0)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 2⁻¹ * 1 := by rw [htot]
    _ = 1 / 2 := by rw [mul_one, one_div]

/-- Spatial translation stationarity $\mathbf{E}[p_{x,t}(x+y)] = \mathbf{E}[p_{0,t}(y)]$ of the
annealed polymer endpoint density. -/
theorem annealedDensity_add_eq (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    annealedDensity P Z W σ x t (x + y) = annealedDensity P Z W σ 0 t y := by
  have hid := (hZ.spatial_shift_law ht x).comp (measurable_pathDensity σ y)
  have hL : (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦
        p.1 y * Real.exp (σ * p.2 y) / ∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u)) ∘
      (fun ω ↦ ((⟨fun u : ℝ ↦ Z t x (x + u) ω,
          (hZ.kernel_continuous ht x ω).comp (continuous_const.add continuous_id)⟩ : C(ℝ, ℝ)),
        (⟨fun u : ℝ ↦ W (x + u) ω - W x ω,
          ((hZ.wiener_continuous ω).comp (continuous_const.add continuous_id)).sub
            continuous_const⟩ : C(ℝ, ℝ)))) =
      fun ω ↦ quenchedDensity Z W σ x t (x + y) ω := by
    ext ω
    simp only [Function.comp_apply, ContinuousMap.coe_mk, quenchedDensity_def, shePartition_def]
    have hnum : Z t x (x + y) ω * Real.exp (σ * (W (x + y) ω - W x ω)) =
        (Z t x (x + y) ω * Real.exp (σ * W (x + y) ω)) * Real.exp (-σ * W x ω) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]
      ring
    have hden : (∫ u : ℝ, Z t x (x + u) ω * Real.exp (σ * (W (x + u) ω - W x ω))) =
        (∫ u : ℝ, Z t x u ω * Real.exp (σ * W u ω)) * Real.exp (-σ * W x ω) := by
      have h1 : (fun u : ℝ ↦ Z t x (x + u) ω * Real.exp (σ * (W (x + u) ω - W x ω))) =
          fun u : ℝ ↦ (Z t x (x + u) ω * Real.exp (σ * W (x + u) ω)) * Real.exp (-σ * W x ω) := by
        ext u
        rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]
        ring
      rw [h1, integral_mul_const]
      congr 1
      exact (measurePreserving_add_left volume x).integral_comp' (f := MeasurableEquiv.addLeft x)
        (fun u : ℝ ↦ Z t x u ω * Real.exp (σ * W u ω))
    rw [hnum, hden, mul_div_mul_right _ _ (Real.exp_ne_zero _)]
  have hR : (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦
        p.1 y * Real.exp (σ * p.2 y) / ∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u)) ∘
      (fun ω ↦ ((⟨fun u : ℝ ↦ Z t 0 u ω, hZ.kernel_continuous ht 0 ω⟩ : C(ℝ, ℝ)),
        (⟨fun u : ℝ ↦ W u ω, hZ.wiener_continuous ω⟩ : C(ℝ, ℝ)))) =
      fun ω ↦ quenchedDensity Z W σ 0 t y ω := by
    ext ω
    simp [quenchedDensity_def, shePartition_def]
  rw [hL, hR] at hid
  simpa only [annealedDensity_def] using hid.integral_eq

/-- Spatial translation stationarity $\mathbb{P}_{x,t} = (y \mapsto x + y)_* \mathbb{P}_{0,t}$
of the annealed polymer endpoint measure (`Eq. (1.5)`). -/
theorem annealedMeasure_eq_map_add (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    annealedMeasure P Z W σ x t = (annealedMeasure P Z W σ 0 t).map (fun y ↦ x + y) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add x) hs, annealedMeasure_def, annealedMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ (measurable_const_add x hs),
    ← lintegral_indicator hs, ← lintegral_indicator (measurable_const_add x hs)]
  have hpt : ((fun y : ℝ ↦ x + y) ⁻¹' s).indicator
        (fun y ↦ ENNReal.ofReal (annealedDensity P Z W σ 0 t y)) =
      fun y ↦ s.indicator (fun z ↦ ENNReal.ofReal (annealedDensity P Z W σ x t z)) (x + y) := by
    ext y
    by_cases hy : x + y ∈ s <;> simp [hy, annealedDensity_add_eq hZ ht x y]
  rw [hpt]
  exact ((measurePreserving_add_left volume x).lintegral_comp_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding
    (s.indicator fun z ↦ ENNReal.ofReal (annealedDensity P Z W σ x t z))).symm

/-- Spatial translation stationarity $\mathbb{E}_{x,t}[f(Y)] = \mathbb{E}_{0,t}[f(x + Y)]$ of
annealed polymer endpoint expectations (`Eq. (1.5)`). -/
theorem annealedExpectation_eq_add (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f (annealedMeasure P Z W σ x t)) :
    annealedExpectation P Z W σ x t f = annealedExpectation P Z W σ 0 t (fun y ↦ f (x + y)) := by
  rw [annealedMeasure_eq_map_add hZ ht x] at hf
  rw [annealedExpectation_def, annealedExpectation_def, annealedMeasure_eq_map_add hZ ht x]
  exact integral_map (measurable_const_add x).aemeasurable hf.aestronglyMeasurable

/-- Distributional stationarity $h_t(x) - h_0(x) \stackrel{d}{=} h_t(0)$ of the KPZ height
increment (`Lemma 1`, line 281). -/
theorem identDistrib_kpzHeight_sub_zero (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IdentDistrib (fun ω ↦ kpzHeight Z W σ t x ω - kpzHeight Z W σ 0 x ω)
      (kpzHeight Z W σ t 0) P P := by
  let Ψ : C(ℝ, ℝ) × C(ℝ, ℝ) → ℝ :=
    fun p ↦ Real.log (∫ u : ℝ, p.1 u * Real.exp (σ * p.2 u))
  have hΨ : Measurable Ψ := Real.measurable_log.comp (measurable_pathIntegral σ)
  have hid := (hZ.spatial_shift_law ht x).comp hΨ
  have hL : Ψ ∘
      (fun ω ↦ ((⟨fun u : ℝ ↦ Z t x (x + u) ω,
          (hZ.kernel_continuous ht x ω).comp (continuous_const.add continuous_id)⟩ : C(ℝ, ℝ)),
        (⟨fun u : ℝ ↦ W (x + u) ω - W x ω,
          ((hZ.wiener_continuous ω).comp (continuous_const.add continuous_id)).sub
            continuous_const⟩ : C(ℝ, ℝ)))) =
      fun ω ↦ kpzHeight Z W σ t x ω - kpzHeight Z W σ 0 x ω := by
    ext ω
    simp only [Ψ, Function.comp_apply, ContinuousMap.coe_mk, kpzHeight_of_pos Z W σ ht,
      kpzHeight_zero]
    have hden : (∫ u : ℝ, Z t x (x + u) ω * Real.exp (σ * (W (x + u) ω - W x ω))) =
        shePartition Z W σ t x ω * Real.exp (-σ * W x ω) := by
      have h1 : (fun u : ℝ ↦ Z t x (x + u) ω * Real.exp (σ * (W (x + u) ω - W x ω))) =
          fun u : ℝ ↦ (Z t x (x + u) ω * Real.exp (σ * W (x + u) ω)) * Real.exp (-σ * W x ω) := by
        ext u
        rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]
        ring
      rw [h1, integral_mul_const, shePartition_def]
      congr 1
      exact (measurePreserving_add_left volume x).integral_comp' (f := MeasurableEquiv.addLeft x)
        (fun u : ℝ ↦ Z t x u ω * Real.exp (σ * W u ω))
    rw [hden, Real.log_mul (shePartition_pos hZ ht x ω).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hR : Ψ ∘
      (fun ω ↦ ((⟨fun u : ℝ ↦ Z t 0 u ω, hZ.kernel_continuous ht 0 ω⟩ : C(ℝ, ℝ)),
        (⟨fun u : ℝ ↦ W u ω, hZ.wiener_continuous ω⟩ : C(ℝ, ℝ)))) =
      kpzHeight Z W σ t 0 := by
    ext ω
    simp [Ψ, kpzHeight_of_pos Z W σ ht, shePartition_def]
  rw [hL, hR] at hid
  exact hid

/-- Variance equality $\mathbf{Var}[h_t(x) - h_0(x)] = \mathbf{Var}[h_t(0)]$ (`Lemma 1`,
line 281). -/
theorem variance_kpzHeight_sub_zero (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Var[fun ω ↦ kpzHeight Z W σ t x ω - kpzHeight Z W σ 0 x ω; P] =
      Var[kpzHeight Z W σ t 0; P] :=
  (identDistrib_kpzHeight_sub_zero hZ ht x).variance_eq

end SymmetryAndStationarity

end Papers.arxiv_2208_14987
