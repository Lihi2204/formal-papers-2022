module

public import Papers.arxiv_2211_06585.MixedDistribution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The New Mixed T-G Family

Formalizes Section 4 of Therar Kadri and Amina Halat, *"The New Mixed Hypoexponential-G Family"*
(`arXiv:2211.06585v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **General $C^1$ change-of-variables pushforward on $D \to U$**:
   `map_withDensity_eq_withDensity_of_hasDerivAt_set` (and its $(0, \infty) \to U$ corollary
   `map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set`), showing that pushing forward a density
   $f$ supported a.e. on a measurable domain $D \subseteq \mathbb{R}$ along a measurable bijection
   $g : D \to U$ with differentiable inverse $w : U \to D$ yields
   `pushforwardDensityU U f w w' y = if y ∈ U then f (w y) * |w' y| else 0`, together with
   measurability (`measurable_pushforwardDensityU`).
2. **Validity of the New Mixed $T$-$G$ PDF** (Section 4.1, Theorem 8, lines 735–824):
   - Continuous case: single-branch and multi-branch Jacobian factorizations
     $\sum_{i \in I} A_i \sum_j f_{X_i}(w_j(y)) |w_j'(y)| = \sum_j f_Z(w_j(y)) |w_j'(y)|$
     (`mixedTG_density_eq_parent_mul_abs_deriv`, `mixedTG_multiBranch_eq_parent_sum`) yielding
     pointwise nonnegativity (`mixedTG_density_nonneg`, `mixedTG_multiBranch_nonneg`),
     normalization $\int_{\mathbb{R}} \sum_{i \in I} A_i f_{g(X_i)}(y)\,dy = 1$
     (`integral_mixedTG_density_eq_one`), and pushforward identification
     `signedMixedMeasure_map_eq_mixedTGMeasure`.
   - Discrete case: factoring $\sum_{i \in I} A_i p_{g(X_i)}(y) = \sum_{g(x)=y} p_Z(x)$
     (`discrete_mixedTG_pmf_nonneg`, `sum_discrete_mixedTG_pmf_eq_one`).
3. **Distributional properties of the New Mixed $T$-$G$ family** (Section 4.2, lines 840–866):
   closed-form expressions for the continuous and discrete CDF, reliability (`survivalFun`),
   hazard rate, MGF, and $k$-th raw moment of any Mixed $T$-$G$ distribution, plus a concrete
   non-degenerate negative-weight witness (`exists_nondegenerate_mixedTG`).

## Main declarations

* `Papers.«arxiv-2211.06585».pushforwardDensityU`,
  `Papers.«arxiv-2211.06585».measurable_pushforwardDensityU`,
  `Papers.«arxiv-2211.06585».map_withDensity_eq_withDensity_of_hasDerivAt_set`,
  `Papers.«arxiv-2211.06585».map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set`,
  `Papers.«arxiv-2211.06585».integrable_and_integral_pushforwardDensityU_eq_one`.
* `Papers.«arxiv-2211.06585».multiBranchPushforwardDensity`,
  `Papers.«arxiv-2211.06585».mixedTG_multiBranch_eq_parent_sum`,
  `Papers.«arxiv-2211.06585».mixedTG_multiBranch_nonneg`.
* `Papers.«arxiv-2211.06585».mixedTG_density_eq_parent_mul_abs_deriv`,
  `Papers.«arxiv-2211.06585».mixedTG_density_nonneg`,
  `Papers.«arxiv-2211.06585».integral_mixedTG_density_eq_one`,
  `Papers.«arxiv-2211.06585».isProbabilityMeasure_mixedTGMeasure`,
  `Papers.«arxiv-2211.06585».signedMixedMeasure_map_eq_mixedTGMeasure`.
* `Papers.«arxiv-2211.06585».discretePushforwardPMF`,
  `Papers.«arxiv-2211.06585».discrete_mixedTG_pmf_eq_sum_parent`,
  `Papers.«arxiv-2211.06585».discrete_mixedTG_pmf_nonneg`,
  `Papers.«arxiv-2211.06585».sum_discrete_mixedTG_pmf_eq_one`.
* `cdf_mixedTGMeasure`, `survivalFun_mixedTGMeasure`, `hazard_mixedTGMeasure`,
  `hazardRate_mixedTGMeasure`, `mgf_mixedTGMeasure`, `moment_mixedTGMeasure`,
  `discrete_cdf_mixedTG`, `discrete_survivalFun_mixedTG`, `discrete_mgf_mixedTG`,
  `discrete_moment_mixedTG`.
* `exists_nondegenerate_mixedTG`.

## Source correspondence

* `Amina.tex`, Section 4 (Theorem on lines 735–824, Definition on
  lines 826–838, and Section 4.1 properties on lines 840–866).

## Formalization Notes

* None in Section 4.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2211_06585

/-! ### Section 4.1: General Change-of-Variables Density Pushforward -/

section Pushforward

/-- The transformed density $f_{g(X)}(y) = f_X(w(y)) |w'(y)|$ on a measurable image set $U$
(and $0$ outside $U$). -/
def pushforwardDensityU (U : Set ℝ) (f w w' : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ U then f (w y) * |w' y| else 0

/-- Definitional unfolding of `pushforwardDensityU`. -/
theorem pushforwardDensityU_def (U : Set ℝ) (f w w' : ℝ → ℝ) (y : ℝ) :
    pushforwardDensityU U f w w' y =
      @ite ℝ (y ∈ U) (Classical.propDecidable _) (f (w y) * |w' y|) 0 := rfl

/-- On $U$, `pushforwardDensityU` evaluates to `f (w y) * |w' y|`. -/
@[simp]
theorem pushforwardDensityU_of_mem {U : Set ℝ} {y : ℝ} (hy : y ∈ U) (f w w' : ℝ → ℝ) :
    pushforwardDensityU U f w w' y = f (w y) * |w' y| := by
  classical
  rw [pushforwardDensityU_def, ite_eq_left hy]

/-- Outside $U$, `pushforwardDensityU` vanishes. -/
@[simp]
theorem pushforwardDensityU_of_notMem {U : Set ℝ} {y : ℝ} (hy : y ∉ U) (f w w' : ℝ → ℝ) :
    pushforwardDensityU U f w w' y = 0 := by
  classical
  rw [pushforwardDensityU_def, ite_eq_right hy]

/-- `pushforwardDensityU` is nonnegative whenever `f` is nonnegative on `w '' U`. -/
theorem pushforwardDensityU_nonneg {U : Set ℝ} {f w w' : ℝ → ℝ}
    (hf : ∀ y ∈ U, 0 ≤ f (w y)) (y : ℝ) :
    0 ≤ pushforwardDensityU U f w w' y := by
  by_cases hy : y ∈ U
  · rw [pushforwardDensityU_of_mem hy]
    exact mul_nonneg (hf y hy) (abs_nonneg _)
  · rw [pushforwardDensityU_of_notMem hy]

/-- `pushforwardDensityU` is measurable whenever `U`, `f`, `w`, and `w'` are measurable. -/
@[fun_prop]
theorem measurable_pushforwardDensityU {U : Set ℝ} (hU : MeasurableSet U) {f w w' : ℝ → ℝ}
    (hf : Measurable f) (hw : Measurable w) (hw' : Measurable w') :
    Measurable (pushforwardDensityU U f w w') := by
  classical
  exact Measurable.ite hU ((hf.comp hw).mul (continuous_abs.measurable.comp hw')) measurable_const

private lemma image_inv_inter_set {D U : Set ℝ} {g w : ℝ → ℝ}
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (s : Set ℝ) :
    w '' (s ∩ U) = g ⁻¹' s ∩ D := by
  ext x
  constructor
  · rintro ⟨y, ⟨hys, hyU⟩, rfl⟩
    exact ⟨by simpa [(hw_inv y hyU).2] using hys, (hw_inv y hyU).1⟩
  · rintro ⟨hxs, hxD⟩
    exact ⟨g x, ⟨hxs, (hg_inv x hxD).1⟩, (hg_inv x hxD).2⟩

private lemma injOn_of_right_inv {D U : Set ℝ} {g w : ℝ → ℝ}
    (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y) : InjOn w U := by
  intro y₁ hy₁ y₂ hy₂ hEq
  have := congrArg g hEq
  rwa [(hw_inv y₁ hy₁).2, (hw_inv y₂ hy₂).2] at this

private lemma lintegral_split_set {s U : Set ℝ} (hs : MeasurableSet s) (hU : MeasurableSet U)
    {F : ℝ → ℝ≥0∞} (hzero : ∫⁻ x in s \ U, F x = 0) :
    ∫⁻ x in s, F x = ∫⁻ x in s ∩ U, F x := by
  have hunion : (s ∩ U) ∪ (s \ U) = s := by
    ext x
    by_cases hx : x ∈ U <;> simp
  nth_rw 1 [← hunion]
  rw [lintegral_union (hs.diff hU) (disjoint_sdiff_self_right.mono_left Set.inter_subset_right),
    hzero, add_zero]

/-- **General change-of-variables pushforward for densities supported a.e. on $D$**:
If $f(x) = 0$ for a.e. $x \notin D$ and $g : D \to U$ is a measurable bijection between measurable
sets $D, U \subseteq \mathbb{R}$ with differentiable inverse $w : U \to D$ having derivative $w'$,
then pushing forward `volume.withDensity (ENNReal.ofReal ∘ f)` by $g$ yields
`volume.withDensity (ENNReal.ofReal ∘ pushforwardDensityU U f w w')`. -/
theorem map_withDensity_eq_withDensity_of_hasDerivAt_set
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) {f g w w' : ℝ → ℝ}
    (hf_zero : ∀ᵐ x ∂volume, x ∉ D → f x = 0) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (pushforwardDensityU U f w w' y)) := by
  have hres : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      (volume.restrict D).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
    refine lintegral_split_set hs hD ?_
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_mem (hs.diff hD), ae_restrict_of_ae hf_zero] with x hx hf0
    simp [hf0 hx.2]
  rw [hres]
  ext s hs
  rw [Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hg_meas hs), ← image_inv_inter_set hg_inv hw_inv s,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter hU)
      (fun y hy ↦ (hw_deriv y hy.2).hasDerivWithinAt)
      ((injOn_of_right_inv hw_inv).mono Set.inter_subset_right),
    lintegral_split_set hs hU (setLIntegral_eq_zero (hs.diff hU) fun y hy ↦ by
      simp [hy.2])]
  exact setLIntegral_congr_fun (hs.inter hU) fun y hy ↦ by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |w' y|, pushforwardDensityU_of_mem hy.2]

/-- **Change-of-variables pushforward for densities supported on $(0, \infty)$**:
If $f(x) = 0$ for $x < 0$ and $g : (0, \infty) \to U$ is a measurable bijection onto a measurable
set $U \subseteq \mathbb{R}$ with differentiable inverse $w : U \to (0, \infty)$ having derivative
$w'$, then pushing forward `volume.withDensity (ENNReal.ofReal ∘ f)` by $g$ yields
`volume.withDensity (ENNReal.ofReal ∘ pushforwardDensityU U f w w')`. -/
theorem map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set
    {U : Set ℝ} (hU : MeasurableSet U) {f g w w' : ℝ → ℝ}
    (hf_neg : ∀ x < 0, f x = 0) (hg_meas : Measurable g)
    (hg_inv : ∀ x > 0, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, 0 < w y ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (pushforwardDensityU U f w w' y)) :=
  map_withDensity_eq_withDensity_of_hasDerivAt_set measurableSet_Ioi hU
    (by
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with x hx0 hx
      exact hf_neg x (lt_of_le_of_ne (not_lt.mp hx) hx0))
    hg_meas hg_inv hw_inv hw_deriv

/-- Integrability and unit-integral preservation under `pushforwardDensityU` when `f` is
nonnegative, integrable, supported a.e. on `D`, and integrates to `1`. -/
theorem integrable_and_integral_pushforwardDensityU_eq_one
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) {f g w w' : ℝ → ℝ}
    (hf_int : Integrable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_zero : ∀ᵐ x ∂volume, x ∉ D → f x = 0)
    (hf_one : ∫ x, f x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : Measurable (pushforwardDensityU U f w w')) :
    Integrable (pushforwardDensityU U f w w') ∧
      ∫ y, pushforwardDensityU U f w w' y = 1 := by
  have hpX : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg),
      hf_one, ENNReal.ofReal_one]
  have hmap := map_withDensity_eq_withDensity_of_hasDerivAt_set
    hD hU hf_zero hg_meas hg_inv hw_inv hw_deriv
  have hpY : IsProbabilityMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (pushforwardDensityU U f w w' y)) := by
    rw [← hmap]
    exact ⟨by
      rw [Measure.map_apply hg_meas MeasurableSet.univ, Set.preimage_univ, hpX.measure_univ]⟩
  have hlin : ∫⁻ y, ENNReal.ofReal (pushforwardDensityU U f w w' y) = 1 := by
    have h1 := hpY.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hpush_nn : ∀ y, 0 ≤ pushforwardDensityU U f w w' y :=
    pushforwardDensityU_nonneg fun y _ ↦ hf_nonneg (w y)
  have hint : Integrable (pushforwardDensityU U f w w') := by
    refine integrable_of_integral_eq_one ?_
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpush_nn)
        hpush_meas.aestronglyMeasurable,
      hlin, ENNReal.toReal_one]
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpush_nn)
      hpush_meas.aestronglyMeasurable,
    hlin, ENNReal.toReal_one]

end Pushforward

/-! ### Section 4.1–4.2: Validity and Properties of the New Mixed T-G Distribution -/

section MixedTG

variable {ι : Type*}

/-- **Theorem 8 (algebraic factorization, line 766 of `Amina.tex`)**:
The linear combination of transformed densities $\sum_{i \in I} A_i f_{g(X_i)}(y)$ factors on $U$
as $f_Z(w(y)) |w'(y)|$, where $f_Z(x) = \sum_{i \in I} A_i f_{X_i}(x)$ is the parent mixed PDF. -/
theorem mixedTG_density_eq_parent_mul_abs_deriv
    (U : Set ℝ) (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) (w w' : ℝ → ℝ) (y : ℝ) :
    signedMixedDensity s A (fun i ↦ pushforwardDensityU U (f i) w w') y =
      @ite ℝ (y ∈ U) (Classical.propDecidable _) (signedMixedDensity s A f (w y) * |w' y|) 0 := by
  classical
  simp only [signedMixedDensity_def]
  by_cases hy : y ∈ U
  · rw [ite_eq_left hy, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [pushforwardDensityU_of_mem hy, mul_assoc]
  · rw [ite_eq_right hy]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [pushforwardDensityU_of_notMem hy, mul_zero]

/-- **Theorem 8 (pointwise nonnegativity, line 768 of `Amina.tex`)**:
Because the parent mixed density $f_Z(x) \ge 0$ and $|w'(y)| \ge 0$, the New Mixed $T$-$G$
density is nonnegative everywhere (even when individual weights $A_i$ are negative). -/
theorem mixedTG_density_nonneg
    {U : Set ℝ} (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) (w w' : ℝ → ℝ)
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) (y : ℝ) :
    0 ≤ signedMixedDensity s A (fun i ↦ pushforwardDensityU U (f i) w w') y := by
  classical
  rw [mixedTG_density_eq_parent_mul_abs_deriv]
  split_ifs with hy
  · exact mul_nonneg (hparent_nn y hy) (abs_nonneg _)
  · exact le_rfl

/-- Multi-branch transformed density
$f_{g(X)}(y) = \sum_{j \in \text{branches}} f_X(w_j(y)) |w_j'(y)|$ for a piecewise-invertible
transformation with inverse branches $w_j$ and Jacobians $w_j'$. -/
def multiBranchPushforwardDensity {κ : Type*} (branches : Finset κ)
    (w w' : κ → ℝ → ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ branches, f (w j y) * |w' j y|

/-- Multi-branch Jacobian factorization:
$\sum_{i \in s} A_i \sum_{j \in \text{branches}} f_{X_i}(w_j(y)) |w_j'(y)| =
\sum_{j \in \text{branches}} f_Z(w_j(y)) |w_j'(y)|$. -/
theorem mixedTG_multiBranch_eq_parent_sum {κ : Type*} (branches : Finset κ) (s : Finset ι)
    (A : ι → ℝ) (f : ι → ℝ → ℝ) (w w' : κ → ℝ → ℝ) (y : ℝ) :
    signedMixedDensity s A (fun i ↦ multiBranchPushforwardDensity branches w w' (f i)) y =
      ∑ j ∈ branches, signedMixedDensity s A f (w j y) * |w' j y| := by
  simp only [signedMixedDensity_def, multiBranchPushforwardDensity]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- Multi-branch pointwise nonnegativity: whenever the parent mixed density $f_Z$ is nonnegative
at every inverse branch point $w_j(y)$, the multi-branch Mixed $T$-$G$ density is nonnegative. -/
theorem mixedTG_multiBranch_nonneg {κ : Type*} (branches : Finset κ) (s : Finset ι)
    (A : ι → ℝ) (f : ι → ℝ → ℝ) (w w' : κ → ℝ → ℝ) {y : ℝ}
    (hparent_nn : ∀ j ∈ branches, 0 ≤ signedMixedDensity s A f (w j y)) :
    0 ≤ signedMixedDensity s A (fun i ↦ multiBranchPushforwardDensity branches w w' (f i)) y := by
  rw [mixedTG_multiBranch_eq_parent_sum]
  exact sum_nonneg fun j hj ↦ mul_nonneg (hparent_nn j hj) (abs_nonneg _)

/-- **Theorem 8 (normalization to 1, lines 775–802 of `Amina.tex`)**:
For a New Mixed Distribution $T$ with $\sum_{i \in I} A_i = 1$ and component densities $f_{X_i}$
supported a.e. on $D$ integrating to $1$, the transformed New Mixed $T$-$G$ density
$\sum_{i \in I} A_i f_{g(X_i)}(y)$ integrates to $1$ over $\mathbb{R}$. -/
theorem integral_mixedTG_density_eq_one
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    {A : ι → ℝ} {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w')) :
    ∫ y, signedMixedDensity s A (fun i ↦ pushforwardDensityU U (f i) w w') y = 1 := by
  have hcomp (i : ι) (hi : i ∈ s) :=
    integrable_and_integral_pushforwardDensityU_eq_one hD hU (hf_int i hi) (hf_nonneg i hi)
      (hf_zero i hi) (hf_one i hi) hg_meas hg_inv hw_inv hw_deriv (hpush_meas i hi)
  exact integral_signedMixedDensity_eq_one s hA
    (fun i hi ↦ (hcomp i hi).1) (fun i hi ↦ (hcomp i hi).2)

/-- **Theorem 8 & Definition 8 (valid PDF and pushforward law of the Mixed $T$-$G$ distribution)**:
The Mixed $T$-$G$ measure `signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')`
is a probability measure on $\mathbb{R}$ and equals `(signedMixedMeasure s A f).map g`. -/
theorem isProbabilityMeasure_mixedTGMeasure
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    {A : ι → ℝ} {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) :
    IsProbabilityMeasure
      (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) := by
  have hcomp (i : ι) (hi : i ∈ s) :=
    integrable_and_integral_pushforwardDensityU_eq_one hD hU (hf_int i hi) (hf_nonneg i hi)
      (hf_zero i hi) (hf_one i hi) hg_meas hg_inv hw_inv hw_deriv (hpush_meas i hi)
  exact isProbabilityMeasure_signedMixedMeasure s hA
    (fun i hi ↦ (hcomp i hi).1) (fun i hi ↦ (hcomp i hi).2)
    (mixedTG_density_nonneg s A f w w' hparent_nn)

private lemma signedMixedDensity_zero_of_ae {D : Set ℝ} (s : Finset ι) (A : ι → ℝ)
    {f : ι → ℝ → ℝ} (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0) :
    ∀ᵐ x ∂volume, x ∉ D → signedMixedDensity s A f x = 0 := by
  filter_upwards [(Filter.eventually_all_finset s).mpr hf_zero] with x hx hxD
  rw [signedMixedDensity_def]
  exact sum_eq_zero fun i hi ↦ by rw [hx i hi hxD, mul_zero]

/-- Pushforward measure identity
`(signedMixedMeasure s A f).map g = signedMixedMeasure s A f_{g(X)}`. -/
theorem signedMixedMeasure_map_eq_mixedTGMeasure
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    (A : ι → ℝ) {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ}
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y) :
    (signedMixedMeasure s A f).map g =
      signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w') := by
  classical
  rw [signedMixedMeasure_def,
    map_withDensity_eq_withDensity_of_hasDerivAt_set
      hD hU (signedMixedDensity_zero_of_ae s A hf_zero) hg_meas hg_inv hw_inv hw_deriv,
    signedMixedMeasure_def]
  congr 1
  funext y
  rw [mixedTG_density_eq_parent_mul_abs_deriv, pushforwardDensityU_def]

/-- Discrete pushforward PMF $p_{g(X)}(y) = \sum_{g(x) = y} p_X(x)$ on finite sample spaces. -/
def discretePushforwardPMF {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ univ with g x = y, p x

/-- **Theorem 8 (discrete case, line 812 of `Amina.tex`)**:
$\sum_{i \in I} A_i p_{g(X_i)}(y) = \sum_{g(x) = y} p_Z(x)$. -/
theorem discrete_mixedTG_pmf_eq_sum_parent {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (y : β) :
    discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y =
      ∑ x ∈ univ with g x = y, discreteSignedMixedPMF s A p x := by
  simp_rw [discreteSignedMixedPMF_def]
  unfold discretePushforwardPMF
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Theorem 8 (discrete nonnegativity, line 814 of `Amina.tex`)**:
Nonnegativity of the parent discrete mixed PMF implies nonnegativity of the discrete Mixed
$T$-$G$ PMF. -/
theorem discrete_mixedTG_pmf_nonneg {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ)
    (hparent_nn : ∀ x : α, 0 ≤ discreteSignedMixedPMF s A p x) (y : β) :
    0 ≤ discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y := by
  rw [discrete_mixedTG_pmf_eq_sum_parent]
  exact sum_nonneg fun x _ ↦ hparent_nn x

/-- **Theorem 8 (discrete normalization to 1, lines 817–822 of `Amina.tex`)**:
The discrete Mixed $T$-$G$ PMF sums to $1$ over all $y$. -/
theorem sum_discrete_mixedTG_pmf_eq_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (s : Finset ι) {A : ι → ℝ} {p : ι → α → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hp_one : ∀ i ∈ s, ∑ x : α, p i x = 1) :
    ∑ y : β, discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y = 1 := by
  have hcomp_one (i : ι) (hi : i ∈ s) : ∑ y : β, discretePushforwardPMF g (p i) y = 1 := by
    unfold discretePushforwardPMF
    exact (Finset.sum_fiberwise_of_maps_to (g := g) (t := univ) (s := univ)
      (fun _ _ ↦ mem_univ _) (p i)).trans (hp_one i hi)
  exact sum_discreteSignedMixedPMF_eq_one s hA hcomp_one

/-- **Section 4.1 (CDF of Mixed $T$-$G$, line 848)**:
$F_{T\text{-}G}(y) = \sum_{i \in I} A_i F_{g(X_i)}(y)$. -/
theorem cdf_mixedTGMeasure
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    {A : ι → ℝ} {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) (y : ℝ) :
    cdf (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) y =
      ∑ i ∈ s, A i *
        cdf (volume.withDensity fun t ↦ ENNReal.ofReal (pushforwardDensityU U (f i) w w' t)) y := by
  have hcomp (i : ι) (hi : i ∈ s) :=
    integrable_and_integral_pushforwardDensityU_eq_one hD hU (hf_int i hi) (hf_nonneg i hi)
      (hf_zero i hi) (hf_one i hi) hg_meas hg_inv hw_inv hw_deriv (hpush_meas i hi)
  exact cdf_signedMixedMeasure s hA hpush_meas
    (fun i hi ↦ (hcomp i hi).1)
    (fun i hi t ↦ pushforwardDensityU_nonneg (fun z _ ↦ hf_nonneg i hi (w z)) t)
    (fun i hi ↦ (hcomp i hi).2)
    (mixedTG_density_nonneg s A f w w' hparent_nn) y

/-- **Section 4.1 (Reliability function of Mixed $T$-$G$, line 852)**:
$R_{T\text{-}G}(y) = \sum_{i \in I} A_i R_{g(X_i)}(y)$. -/
theorem survivalFun_mixedTGMeasure
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    {A : ι → ℝ} {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) (y : ℝ) :
    survivalFun (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) y =
      ∑ i ∈ s, A i *
        survivalFun
          (volume.withDensity fun t ↦ ENNReal.ofReal (pushforwardDensityU U (f i) w w' t)) y := by
  have hcomp (i : ι) (hi : i ∈ s) :=
    integrable_and_integral_pushforwardDensityU_eq_one hD hU (hf_int i hi) (hf_nonneg i hi)
      (hf_zero i hi) (hf_one i hi) hg_meas hg_inv hw_inv hw_deriv (hpush_meas i hi)
  exact survivalFun_signedMixedMeasure s hA hpush_meas
    (fun i hi ↦ (hcomp i hi).1)
    (fun i hi t ↦ pushforwardDensityU_nonneg (fun z _ ↦ hf_nonneg i hi (w z)) t)
    (fun i hi ↦ (hcomp i hi).2)
    (mixedTG_density_nonneg s A f w w' hparent_nn) y

/-- **Section 4.1 (Hazard rate function of Mixed $T$-$G$, line 856)**:
$h_{T\text{-}G}(t) = (\sum_{i \in I} A_i f_{g(X_i)}(t)) / (\sum_{i \in I} A_i R_{g(X_i)}(t))$. -/
theorem hazard_mixedTGMeasure
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    {A : ι → ℝ} {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) (t : ℝ) :
    signedMixedDensity s A (fun i ↦ pushforwardDensityU U (f i) w w') t /
      survivalFun (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) t =
    (∑ i ∈ s, A i * pushforwardDensityU U (f i) w w' t) /
      (∑ i ∈ s, A i *
        survivalFun
          (volume.withDensity fun x ↦ ENNReal.ofReal (pushforwardDensityU U (f i) w w' x)) t) := by
  have hcomp (i : ι) (hi : i ∈ s) :=
    integrable_and_integral_pushforwardDensityU_eq_one hD hU (hf_int i hi) (hf_nonneg i hi)
      (hf_zero i hi) (hf_one i hi) hg_meas hg_inv hw_inv hw_deriv (hpush_meas i hi)
  exact hazard_signedMixedMeasure s hA hpush_meas
    (fun i hi ↦ (hcomp i hi).1)
    (fun i hi x ↦ pushforwardDensityU_nonneg (fun z _ ↦ hf_nonneg i hi (w z)) x)
    (fun i hi ↦ (hcomp i hi).2)
    (mixedTG_density_nonneg s A f w w' hparent_nn) t

/-- **Section 4.1 (Canonical `ProbabilityTheory.hazardRate` of Mixed $T$-$G$, line 856)**:
Under continuity of the Mixed $T$-$G$ density at `t` and positive survival
`survivalFun (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) t`, the
canonical `PaperLib` hazard rate equals
$(\sum_{i \in I} A_i f_{g(X_i)}(t)) / (\sum_{i \in I} A_i R_{g(X_i)}(t))$. -/
theorem hazardRate_mixedTGMeasure
    {D U : Set ℝ} (hD : MeasurableSet D) (hU : MeasurableSet U) (s : Finset ι)
    {A : ι → ℝ} {f : ι → ℝ → ℝ} {g w w' : ℝ → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_zero : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ D → f i x = 0)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1) (hg_meas : Measurable g)
    (hg_inv : ∀ x ∈ D, g x ∈ U ∧ w (g x) = x) (hw_inv : ∀ y ∈ U, w y ∈ D ∧ g (w y) = y)
    (hw_deriv : ∀ y ∈ U, HasDerivAt w (w' y) y)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) {t : ℝ}
    (hcont : ContinuousAt (signedMixedDensity s A (fun i ↦ pushforwardDensityU U (f i) w w')) t)
    (hsurv : 0 < survivalFun
      (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) t) :
    ProbabilityTheory.hazardRate
        (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) t =
      (∑ i ∈ s, A i * pushforwardDensityU U (f i) w w' t) /
        (∑ i ∈ s, A i *
          survivalFun
            (volume.withDensity fun x ↦ ENNReal.ofReal (pushforwardDensityU U (f i) w w' x)) t)
              := by
  have hcomp (i : ι) (hi : i ∈ s) :=
    integrable_and_integral_pushforwardDensityU_eq_one hD hU (hf_int i hi) (hf_nonneg i hi)
      (hf_zero i hi) (hf_one i hi) hg_meas hg_inv hw_inv hw_deriv (hpush_meas i hi)
  exact hazardRate_signedMixedMeasure s hA hpush_meas
    (fun i hi ↦ (hcomp i hi).1)
    (fun i hi x ↦ pushforwardDensityU_nonneg (fun z _ ↦ hf_nonneg i hi (w z)) x)
    (fun i hi ↦ (hcomp i hi).2)
    (mixedTG_density_nonneg s A f w w' hparent_nn) hcont hsurv

/-- **Section 4.1 (MGF of Mixed $T$-$G$, line 861)**:
$\Phi_{T\text{-}G}(t) = \sum_{i \in I} A_i \Phi_{g(X_i)}(t)$. -/
theorem mgf_mixedTGMeasure
    {U : Set ℝ} (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ} {w w' : ℝ → ℝ}
    (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) (t : ℝ)
    (hint : ∀ i ∈ s, Integrable (fun y ↦ Real.exp (t * y) * pushforwardDensityU U (f i) w w' y)) :
    mgf id (signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w')) t =
      ∑ i ∈ s, A i *
        mgf id (volume.withDensity fun y ↦ ENNReal.ofReal (pushforwardDensityU U (f i) w w' y)) t :=
  mgf_signedMixedMeasure s A hpush_meas
    (fun i hi y ↦ pushforwardDensityU_nonneg (fun z _ ↦ hf_nonneg i hi (w z)) y)
    (mixedTG_density_nonneg s A f w w' hparent_nn) t hint

/-- **Section 4.1 ($k$-th moment of Mixed $T$-$G$, line 865)**:
$E[Y^k] = \sum_{i \in I} A_i E[g(X_i)^k]$. -/
theorem moment_mixedTGMeasure
    {U : Set ℝ} (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ} {w w' : ℝ → ℝ}
    (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hpush_meas : ∀ i ∈ s, Measurable (pushforwardDensityU U (f i) w w'))
    (hparent_nn : ∀ y ∈ U, 0 ≤ signedMixedDensity s A f (w y)) (k : ℕ)
    (hint : ∀ i ∈ s, Integrable (fun y ↦ y ^ k * pushforwardDensityU U (f i) w w' y)) :
    ∫ y, y ^ k ∂signedMixedMeasure s A (fun i ↦ pushforwardDensityU U (f i) w w') =
      ∑ i ∈ s, A i *
        ∫ y, y ^ k ∂volume.withDensity
          fun y ↦ ENNReal.ofReal (pushforwardDensityU U (f i) w w' y) :=
  moment_signedMixedMeasure s A hpush_meas
    (fun i hi y ↦ pushforwardDensityU_nonneg (fun z _ ↦ hf_nonneg i hi (w z)) y)
    (mixedTG_density_nonneg s A f w w' hparent_nn) k hint

/-- Discrete CDF of a Mixed $T$-$G$ distribution:
$F_{T\text{-}G}(t) = \sum_{i \in s} A_i F_{g(X_i)}(t)$. -/
theorem discrete_cdf_mixedTG {α β : Type*} [Fintype α] [LinearOrder β] (J : Finset β)
    (g : α → β) (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (t : β) :
    ∑ y ∈ J with y ≤ t, discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y =
      ∑ i ∈ s, A i * ∑ y ∈ J with y ≤ t, discretePushforwardPMF g (p i) y :=
  discrete_cdf_signedMixed J s A (fun i ↦ discretePushforwardPMF g (p i)) t

/-- Discrete reliability function of a Mixed $T$-$G$ distribution:
$R_{T\text{-}G}(t) = \sum_{i \in s} A_i R_{g(X_i)}(t)$. -/
theorem discrete_survivalFun_mixedTG {α β : Type*} [Fintype α] [LinearOrder β] (J : Finset β)
    (g : α → β) (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (t : β) :
    ∑ y ∈ J with t < y, discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y =
      ∑ i ∈ s, A i * ∑ y ∈ J with t < y, discretePushforwardPMF g (p i) y :=
  discrete_survivalFun_signedMixed J s A (fun i ↦ discretePushforwardPMF g (p i)) t

/-- Discrete MGF of a Mixed $T$-$G$ distribution:
$\Phi_{T\text{-}G}(t) = \sum_{i \in s} A_i \Phi_{g(X_i)}(t)$. -/
theorem discrete_mgf_mixedTG {α β : Type*} [Fintype α] [DecidableEq β] (J : Finset β)
    (val : β → ℝ) (g : α → β) (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (t : ℝ) :
    ∑ y ∈ J, Real.exp (t * val y) *
        discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y =
      ∑ i ∈ s, A i * ∑ y ∈ J, Real.exp (t * val y) * discretePushforwardPMF g (p i) y :=
  discrete_mgf_signedMixed J val s A (fun i ↦ discretePushforwardPMF g (p i)) t

/-- Discrete $k$-th raw moment of a Mixed $T$-$G$ distribution:
$E[Y^k] = \sum_{i \in s} A_i E[g(X_i)^k]$. -/
theorem discrete_moment_mixedTG {α β : Type*} [Fintype α] [DecidableEq β] (J : Finset β)
    (val : β → ℝ) (g : α → β) (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (k : ℕ) :
    ∑ y ∈ J, (val y) ^ k *
        discreteSignedMixedPMF s A (fun i ↦ discretePushforwardPMF g (p i)) y =
      ∑ i ∈ s, A i * ∑ y ∈ J, (val y) ^ k * discretePushforwardPMF g (p i) y :=
  discrete_moment_signedMixed J val s A (fun i ↦ discretePushforwardPMF g (p i)) k

end MixedTG

section NonVacuity

private lemma exp_ite_integrable_and_integral_one {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ if 0 < x then a * Real.exp (-a * x) else 0) ∧
      ∫ x : ℝ, (if 0 < x then a * Real.exp (-a * x) else 0) = 1 := by
  have hfun : (fun x : ℝ ↦ if 0 < x then a * Real.exp (-a * x) else 0) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ a * Real.exp (-a * x)) := by
    ext x; simp [Set.indicator]
  rw [hfun, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul a, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ha.ne']

/-- Concrete non-degenerate continuous Mixed $T$-$G$ witness with negative weight `A 1 = -1 < 0`,
exponential parent densities `f 0 x = exp (-x)` and `f 1 x = 2 * exp (-2 * x)` on `(0, ∞)`, and
scaling `g x = 2 * x` (`U = Ioi 0`, `w y = y / 2`, `w' y = 1 / 2`). -/
theorem exists_nondegenerate_mixedTG :
    ∃ (A : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) (w w' : ℝ → ℝ),
      A 1 < 0 ∧
      IsProbabilityMeasure
        (signedMixedMeasure (univ : Finset (Fin 2)) A
          (fun i ↦ pushforwardDensityU (Ioi 0) (f i) w w')) := by
  let A : Fin 2 → ℝ := ![2, -1]
  let f : Fin 2 → ℝ → ℝ :=
    ![fun x ↦ if 0 < x then Real.exp (-x) else 0,
      fun x ↦ if 0 < x then 2 * Real.exp (-2 * x) else 0]
  let g : ℝ → ℝ := fun x ↦ 2 * x
  let w : ℝ → ℝ := fun y ↦ y / 2
  let w' : ℝ → ℝ := fun _ ↦ 1 / 2
  have h_int : ∀ i : Fin 2, Integrable (f i) ∧ ∫ x, f i x = 1
    | 0 => by
        simpa only [f, Matrix.cons_val_zero, one_mul, neg_mul] using
          exp_ite_integrable_and_integral_one zero_lt_one
    | 1 => exp_ite_integrable_and_integral_one (by norm_num : (0 : ℝ) < 2)
  refine ⟨A, f, w, w', by norm_num [A], ?_⟩
  refine isProbabilityMeasure_mixedTGMeasure (D := Ioi 0) (g := g)
    measurableSet_Ioi measurableSet_Ioi univ
    (by simp [A, Fin.sum_univ_two]; norm_num) (fun i _ ↦ (h_int i).1)
    (fun i _ x ↦ by fin_cases i <;> dsimp [f] <;> split_ifs <;> positivity)
    (fun i _ ↦ Filter.Eventually.of_forall fun x hx ↦ by
      fin_cases i <;> simp [f, mem_Ioi.not.mp hx])
    (fun i _ ↦ (h_int i).2) (measurable_const.mul measurable_id)
    (fun x hx ↦ ⟨mem_Ioi.mpr (by dsimp [g]; linarith [mem_Ioi.mp hx]), by dsimp [g, w]; ring⟩)
    (fun y hy ↦ ⟨mem_Ioi.mpr (by dsimp [w]; linarith [mem_Ioi.mp hy]), by dsimp [g, w]; ring⟩)
    (fun y _ ↦ (hasDerivAt_id y).div_const 2) ?_ ?_
  · intro i _
    refine measurable_pushforwardDensityU measurableSet_Ioi ?_
      (measurable_id.div_const 2) measurable_const
    fin_cases i
    · exact Measurable.ite measurableSet_Ioi measurable_id.neg.exp measurable_const
    · exact Measurable.ite measurableSet_Ioi
        (measurable_const.mul (measurable_const.mul measurable_id).exp) measurable_const
  · intro y hy
    have hwy : 0 < w y := by dsimp [w]; linarith [mem_Ioi.mp hy]
    simp only [signedMixedDensity_def, Fin.sum_univ_two, A, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, hwy, ↓reduceIte]
    linarith [Real.exp_le_exp.mpr (show -2 * w y ≤ -w y by linarith)]

end NonVacuity

end Papers.arxiv_2211_06585
