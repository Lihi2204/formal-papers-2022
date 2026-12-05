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

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Core Definitions for the Two-Point Function of the 1D KPZ Equation

Core definitions and basic API for the formalization of `arXiv:2208.14987v1` (*On the two-point
function of the one-dimensional KPZ equation* by Sergio I. López and Leandro P. R. Pimentel).

## Main declarations

* `signedIndicator`, `signedIndicatorLp`: the signed interval indicator $\mathbf{1}_y(u)$
  (Eq. `(2.3)`) and its $L^2(\mathbb{R})$ representative.
* `twoSidedWiener`: standard two-sided Brownian motion $W(y) = \int_{\mathbb{R}} \mathbf{1}_y(u)\,
  \mathrm{d}W(u)$ induced by an isonormal Gaussian process over $L^2(\mathbb{R})$.
* `IsCameronMartinShift`, `malliavinDirDeriv`, `malliavinDeriv`: Cameron–Martin quasi-invariance
  and directional / $H$-valued Malliavin derivative.
* `shePartition`, `kpzHeight`, `quenchedDensity`, `quenchedExpectation`, `annealedDensity`,
  `annealedMeasure`, `annealedExpectation`, `kpzScaling`: Cole–Hopf SHE partition function,
  KPZ height function, quenched and annealed polymer endpoint laws, and variance scaling function
  (Eqs. `(1.2)`–`(1.6)`).
* `kpzSlope`, `primitiveZero`, `crossCorrelation`, `slopeJointLaw`, `slopeProductLaw`,
  `steinTwoDimOp`: smoothed KPZ slope observables, primitives, cross-correlation, joint/product
  laws on $\mathbb{R}^2$, and the two-dimensional Stein operator (Eq. `(2.7)`).
* `IsSheGreenKernel`: standing regularity, positivity, independence from initial Brownian noise,
  and spatial translation/reflection invariance of the SHE Green function.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Eq. `(1.2)` (`\label{GreenSHE}`): `shePartition`, `kpzHeight`.
  - Eq. `(1.3)` (`\label{quenched}`): `quenchedDensity`, `quenchedExpectation`.
  - Eq. `(1.4)` (`\label{end-point}`): `annealedDensity`, `annealedMeasure`, `annealedExpectation`.
  - Eq. `(1.6)` (`\label{KPZscaling}`): `kpzScaling`.
  - Eq. `(2.3)` (`\label{zeta}`): `signedIndicator`, `signedIndicatorLp`.
  - Eq. `(2.7)` (`\label{SteinChar}`): `steinTwoDimOp`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Signed Interval Indicator and Two-Sided Brownian Motion -/

section SignedIndicator

/-- Signed interval indicator $\mathbf{1}_y(u)$ from Eq. `(2.3)`: equals $\mathbf{1}_{(0, y]}(u)$
for $y > 0$, $0$ for $y = 0$, and $-\mathbf{1}_{(y, 0]}(u)$ for $y < 0$. -/
noncomputable def signedIndicator (y u : ℝ) : ℝ :=
  if 0 < y then (Set.Ioc 0 y).indicator 1 u
  else if y < 0 then -(Set.Ioc y 0).indicator 1 u
  else 0

/-- Definitional expansion of `signedIndicator`. -/
lemma signedIndicator_def (y u : ℝ) :
    signedIndicator y u =
      if 0 < y then (Set.Ioc 0 y).indicator 1 u
      else if y < 0 then -(Set.Ioc y 0).indicator 1 u
      else 0 := rfl

/-- Evaluation of `signedIndicator` for `0 < y`. -/
@[simp] lemma signedIndicator_of_pos {y : ℝ} (hy : 0 < y) (u : ℝ) :
    signedIndicator y u = (Set.Ioc 0 y).indicator 1 u := by
  simp [signedIndicator, hy]

/-- Evaluation of `signedIndicator` for `y < 0`. -/
@[simp] lemma signedIndicator_of_neg {y : ℝ} (hy : y < 0) (u : ℝ) :
    signedIndicator y u = -(Set.Ioc y 0).indicator 1 u := by
  simp [signedIndicator, hy, not_lt.mpr hy.le]

/-- Evaluation of `signedIndicator` at `y = 0`. -/
@[simp] lemma signedIndicator_zero (u : ℝ) : signedIndicator 0 u = 0 := by
  simp [signedIndicator]

/-- Pointwise bound `|signedIndicator y u| ≤ 1`. -/
lemma abs_signedIndicator_le_one (y u : ℝ) : |signedIndicator y u| ≤ 1 := by
  unfold signedIndicator
  split_ifs with h1 h2
  · by_cases hu : u ∈ Set.Ioc 0 y <;> simp [hu]
  · by_cases hu : u ∈ Set.Ioc y 0 <;> simp [hu]
  · norm_num

/-- `signedIndicator y u` vanishes whenever `|y| < |u|`. -/
lemma signedIndicator_eq_zero_of_abs_gt {y u : ℝ} (hu : |y| < |u|) :
    signedIndicator y u = 0 := by
  unfold signedIndicator
  split_ifs with h1 h2
  · have hnot : u ∉ Set.Ioc 0 y := by
      rintro ⟨hu0, huy⟩
      rw [abs_of_pos h1, abs_of_pos hu0] at hu
      linarith
    simp [hnot]
  · have hnot : u ∉ Set.Ioc y 0 := by
      rintro ⟨huy, hu0⟩
      rw [abs_of_neg h2, abs_of_nonpos hu0] at hu
      linarith
    simp [hnot]
  · rfl

/-- Measurability of `signedIndicator y`. -/
lemma measurable_signedIndicator (y : ℝ) : Measurable (signedIndicator y) := by
  unfold signedIndicator
  split_ifs with h1 h2
  · exact measurable_const.indicator measurableSet_Ioc
  · exact (measurable_const.indicator measurableSet_Ioc).neg
  · exact measurable_const

/-- Square-integrability of `signedIndicator y` with respect to Lebesgue measure on $\mathbb{R}$. -/
lemma memLp_signedIndicator (y : ℝ) : MemLp (signedIndicator y) 2 (volume : Measure ℝ) := by
  unfold MemLp signedIndicator
  split_ifs with h1 h2
  · calc eLpNorm ((Set.Ioc 0 y).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (volume : Measure ℝ)
      _ = ‖(1 : ℝ)‖ₑ * (volume : Measure ℝ) (Set.Ioc 0 y) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet (by norm_num) (by norm_num)
      _ < ⊤ := ENNReal.mul_lt_top (by simp)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_Ioc_lt_top.ne)
  · calc eLpNorm (-((Set.Ioc y 0).indicator (fun _ : ℝ ↦ (1 : ℝ)))) 2 (volume : Measure ℝ)
      _ = eLpNorm ((Set.Ioc y 0).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (volume : Measure ℝ) :=
        eLpNorm_neg _ _ _
      _ = ‖(1 : ℝ)‖ₑ * (volume : Measure ℝ) (Set.Ioc y 0) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet (by norm_num) (by norm_num)
      _ < ⊤ := ENNReal.mul_lt_top (by simp)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_Ioc_lt_top.ne)
  · simp

/-- `L²(ℝ)` representative of `signedIndicator y`. -/
noncomputable def signedIndicatorLp (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_signedIndicator y).toLp (signedIndicator y)

/-- Almost-everywhere equality between `signedIndicatorLp y` and `signedIndicator y`. -/
lemma coeFn_signedIndicatorLp (y : ℝ) :
    ⇑(signedIndicatorLp y) =ᵐ[volume] signedIndicator y :=
  (memLp_signedIndicator y).coeFn_toLp

/-- Integration against `signedIndicator y` equals the oriented interval integral on `0..y`. -/
theorem integral_signedIndicator_mul_eq_intervalIntegral (φ : ℝ → ℝ) (y : ℝ) :
    (∫ u : ℝ, φ u * signedIndicator y u) = ∫ u in (0 : ℝ)..y, φ u := by
  unfold signedIndicator
  split_ifs with h1 h2
  · rw [intervalIntegral.integral_of_le h1.le]
    have hpt : (fun u : ℝ ↦ φ u * (Set.Ioc 0 y).indicator (1 : ℝ → ℝ) u) =
        (Set.Ioc 0 y).indicator φ := by
      ext u; by_cases hu : u ∈ Set.Ioc 0 y <;> simp [hu]
    rw [hpt, integral_indicator measurableSet_Ioc]
  · rw [intervalIntegral.integral_of_ge h2.le]
    have hpt : (fun u : ℝ ↦ φ u * -(Set.Ioc y 0).indicator (1 : ℝ → ℝ) u) =
        fun u ↦ -((Set.Ioc y 0).indicator φ u) := by
      ext u; by_cases hu : u ∈ Set.Ioc y 0 <;> simp [hu]
    rw [hpt, integral_neg, integral_indicator measurableSet_Ioc]
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    subst hy0
    simp

/-- For `0 ≤ x`, the `L²(ℝ)` inner product of `signedIndicator y` and `signedIndicator x` is
`max 0 (min x y)`. -/
theorem integral_signedIndicator_mul_of_nonneg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    (∫ u : ℝ, signedIndicator y u * signedIndicator x u) = max 0 (min x y) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have hpt : (fun u : ℝ ↦ signedIndicator y u * signedIndicator x u) =
        (Set.Ioc 0 x).indicator (signedIndicator y) := by
      ext u
      rw [signedIndicator_of_pos hx_pos]
      by_cases hu : u ∈ Set.Ioc 0 x <;> simp [hu]
    rw [hpt, integral_indicator measurableSet_Ioc]
    unfold signedIndicator
    split_ifs with hy1 hy2
    · have hpt2 : Set.EqOn ((Set.Ioc 0 y).indicator (1 : ℝ → ℝ))
          ((Set.Ioc 0 (min x y)).indicator (1 : ℝ → ℝ)) (Set.Ioc 0 x) := by
        intro u hu
        simp only [Set.mem_Ioc] at hu
        by_cases huy : u ≤ y
        · simp [hu.1, huy, le_min hu.2 huy]
        · have hnot : ¬ (u ≤ min x y) := fun h ↦ huy (h.trans (min_le_right x y))
          simp [hu.1, huy, hnot]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt2,
        ← integral_indicator measurableSet_Ioc,
        Set.indicator_indicator, Set.inter_eq_right.mpr
          (Set.Ioc_subset_Ioc_right (min_le_left x y)),
        integral_indicator measurableSet_Ioc]
      simp [le_min hx_pos.le hy1.le]
    · have hpt2 : Set.EqOn (fun u ↦ -(Set.Ioc y 0).indicator (1 : ℝ → ℝ) u)
          (0 : ℝ → ℝ) (Set.Ioc 0 x) := by
        intro u hu
        simp only [Set.mem_Ioc] at hu
        have hnot : u ∉ Set.Ioc y 0 := fun h ↦ not_lt.mpr h.2 hu.1
        simp [hnot]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt2]
      simp [min_le_of_right_le hy2.le]
    · have hy0 : y = 0 := le_antisymm (not_lt.mp hy1) (not_lt.mp hy2)
      subst hy0
      simp [min_eq_right hx_pos.le]

/-- For `x ≤ 0`, the `L²(ℝ)` inner product of `signedIndicator y` and `signedIndicator x` is
`-min 0 (max x y)`. -/
theorem integral_signedIndicator_mul_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    (∫ u : ℝ, signedIndicator y u * signedIndicator x u) = -min 0 (max x y) := by
  rcases hx.eq_or_lt with rfl | hx_neg
  · simp
  · have hpt : (fun u : ℝ ↦ signedIndicator y u * signedIndicator x u) =
        fun u ↦ -((Set.Ioc x 0).indicator (signedIndicator y) u) := by
      ext u
      rw [signedIndicator_of_neg hx_neg]
      by_cases hu : u ∈ Set.Ioc x 0 <;> simp [hu]
    rw [hpt, integral_neg, integral_indicator measurableSet_Ioc]
    unfold signedIndicator
    split_ifs with hy1 hy2
    · have hpt2 : Set.EqOn ((Set.Ioc 0 y).indicator (1 : ℝ → ℝ)) (0 : ℝ → ℝ) (Set.Ioc x 0) := by
        intro u hu
        simp only [Set.mem_Ioc] at hu
        have hnot : u ∉ Set.Ioc 0 y := fun h ↦ not_lt.mpr hu.2 h.1
        simp [hnot]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt2]
      simp [le_max_of_le_right hy1.le]
    · have hpt2 : Set.EqOn (fun u ↦ -(Set.Ioc y 0).indicator (1 : ℝ → ℝ) u)
          (-(Set.Ioc (max x y) 0).indicator (1 : ℝ → ℝ)) (Set.Ioc x 0) := by
        intro u hu
        simp only [Set.mem_Ioc] at hu
        by_cases huy : y < u
        · simp [hu.2, huy, max_lt hu.1 huy]
        · have hnot : ¬ (max x y < u) := fun h ↦ huy ((le_max_right x y).trans_lt h)
          simp [hu.2, huy, hnot]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt2]
      simp only [Pi.neg_apply, integral_neg]
      rw [← integral_indicator measurableSet_Ioc,
        Set.indicator_indicator, Set.inter_eq_right.mpr
          (Set.Ioc_subset_Ioc_left (le_max_left x y)),
        integral_indicator measurableSet_Ioc]
      simp [max_le hx_neg.le hy2.le]
    · have hy0 : y = 0 := le_antisymm (not_lt.mp hy1) (not_lt.mp hy2)
      subst hy0
      simp [max_eq_right hx_neg.le]

/-- Squared `L²(ℝ)` norm of `signedIndicatorLp y` equals `|y|`. -/
theorem norm_signedIndicatorLp_sq (y : ℝ) : ‖signedIndicatorLp y‖ ^ 2 = |y| := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hcongr : (fun u : ℝ ↦ inner ℝ (signedIndicatorLp y u) (signedIndicatorLp y u)) =ᵐ[volume]
      fun u : ℝ ↦ signedIndicator y u * signedIndicator y u := by
    filter_upwards [coeFn_signedIndicatorLp y] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr]
  rcases le_total 0 y with hy | hy
  · rw [integral_signedIndicator_mul_of_nonneg hy y, min_self, max_eq_right hy, abs_of_nonneg hy]
  · rw [integral_signedIndicator_mul_of_nonpos hy y, max_self, min_eq_right hy, abs_of_nonpos hy]

/-- Standard two-sided Brownian motion $W(y) = \int_{\mathbb{R}} \mathbf{1}_y(u)\,\mathrm{d}W(u)$
evaluated via an isonormal Gaussian process $I$ over $L^2(\mathbb{R})$. -/
noncomputable def twoSidedWiener {Ω : Type*}
    (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (y : ℝ) (ω : Ω) : ℝ :=
  I (signedIndicatorLp y) ω

/-- Definitional expansion of `twoSidedWiener`. -/
lemma twoSidedWiener_def {Ω : Type*}
    (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (y : ℝ) :
    twoSidedWiener I y = I (signedIndicatorLp y) := rfl

/-- Pointwise evaluation of `twoSidedWiener`. -/
@[simp] lemma twoSidedWiener_apply {Ω : Type*}
    (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (y : ℝ) (ω : Ω) :
    twoSidedWiener I y ω = I (signedIndicatorLp y) ω := rfl

/-- `twoSidedWiener` vanishes at `y = 0`. -/
lemma twoSidedWiener_zero {Ω : Type*}
    (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (ω : Ω) :
    twoSidedWiener I 0 ω = 0 := by
  have h0 : signedIndicatorLp 0 = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_signedIndicatorLp 0, Lp.coeFn_zero ℝ 2 volume] with u hu hz
    rw [hu, hz, signedIndicator_zero, Pi.zero_apply]
  rw [twoSidedWiener_apply, h0, map_zero, Pi.zero_apply]

/-- Mean of `twoSidedWiener I y` is zero. -/
theorem integral_twoSidedWiener {Ω : Type*} [MeasurableSpace Ω]
    {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hI : IsIsonormalProcess I P) (y : ℝ) :
    (∫ ω, twoSidedWiener I y ω ∂P) = 0 :=
  hI.integral_eq_zero (signedIndicatorLp y)

/-- Variance of `twoSidedWiener I y` is `|y|`. -/
theorem variance_twoSidedWiener {Ω : Type*} [MeasurableSpace Ω]
    {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hI : IsIsonormalProcess I P) (y : ℝ) :
    Var[twoSidedWiener I y; P] = |y| := by
  rw [twoSidedWiener_def, hI.variance_eq_norm_sq, norm_signedIndicatorLp_sq]

end SignedIndicator

/-! ### 2. Cameron–Martin Shifts and Malliavin Derivative -/

section Malliavin

/-- Cameron–Martin quasi-invariance property for a shift family $\tau : H \to \Omega \to \Omega$
compatible with an isonormal Gaussian process $I : H \to_{\mathbb{R}} (\Omega \to \mathbb{R})$ on
$(\Omega, P)$. -/
structure IsCameronMartinShift {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (I : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (τ : H → Ω → Ω) : Prop where
  isonormal : IsIsonormalProcess I P
  measurable_shift : ∀ h : H, Measurable (τ h)
  shift_isonormal : ∀ (h k : H) (ω : Ω), I k (τ h ω) = I k ω + inner ℝ k h
  integrable_shift_iff : ∀ (h : H) {F : Ω → ℝ},
    Integrable (fun ω ↦ F (τ h ω)) P ↔
      Integrable (fun ω ↦ F ω * Real.exp (I h ω - ‖h‖ ^ 2 / 2)) P
  integral_shift : ∀ (h : H) {F : Ω → ℝ},
    Integrable (fun ω ↦ F (τ h ω)) P →
      (∫ ω, F (τ h ω) ∂P) = ∫ ω, F ω * Real.exp (I h ω - ‖h‖ ^ 2 / 2) ∂P

/-- Directional Malliavin derivative $D_h F(\omega) = \left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}
\right|_{\varepsilon = 0} F(\tau_{\varepsilon h}(\omega))$ along Cameron–Martin direction
$h \in H$. -/
noncomputable def malliavinDirDeriv {H Ω : Type*} [SMul ℝ H]
    (τ : H → Ω → Ω) (F : Ω → ℝ) (h : H) (ω : Ω) : ℝ :=
  deriv (fun ε : ℝ ↦ F (τ (ε • h) ω)) 0

/-- Definitional expansion of `malliavinDirDeriv`. -/
lemma malliavinDirDeriv_def {H Ω : Type*} [SMul ℝ H]
    (τ : H → Ω → Ω) (F : Ω → ℝ) (h : H) (ω : Ω) :
    malliavinDirDeriv τ F h ω = deriv (fun ε : ℝ ↦ F (τ (ε • h) ω)) 0 := rfl

/-- Hilbert-valued Malliavin derivative $DF(\omega) \in H$, defined via Riesz representation of
`h ↦ malliavinDirDeriv τ F h ω` whenever continuous linear, and `0` otherwise. -/
noncomputable def malliavinDeriv {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (τ : H → Ω → Ω) (F : Ω → ℝ) (ω : Ω) : H := by
  classical
  exact if hlin : ∃ L : H →L[ℝ] ℝ, ∀ h : H, L h = malliavinDirDeriv τ F h ω then
    (InnerProductSpace.toDual ℝ H).symm hlin.choose
  else 0

/-- Definitional expansion of `malliavinDeriv`. -/
lemma malliavinDeriv_def {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (τ : H → Ω → Ω) (F : Ω → ℝ) (ω : Ω) :
    malliavinDeriv τ F ω = by
      classical
      exact if hlin : ∃ L : H →L[ℝ] ℝ, ∀ h : H, L h = malliavinDirDeriv τ F h ω then
        (InnerProductSpace.toDual ℝ H).symm hlin.choose
      else 0 := rfl

/-- Characterization of `malliavinDeriv τ F ω = G` from directional `HasDerivAt` along all
$h \in H$. -/
theorem malliavinDeriv_eq_of_hasDerivAt {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : H → Ω → Ω} {F : Ω → ℝ} {ω : Ω} {G : H}
    (hG : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F (τ (ε • h) ω)) (inner ℝ G h) 0) :
    malliavinDeriv τ F ω = G := by
  classical
  have hlin : ∃ L : H →L[ℝ] ℝ, ∀ h : H, L h = malliavinDirDeriv τ F h ω :=
    ⟨(InnerProductSpace.toDual ℝ H) G, fun h ↦ by
      rw [InnerProductSpace.toDual_apply_apply, malliavinDirDeriv_def, (hG h).deriv]⟩
  rw [malliavinDeriv_def]
  simp only [hlin, ↓reduceDIte]
  have hL : hlin.choose = (InnerProductSpace.toDual ℝ H) G := by
    ext h
    rw [hlin.choose_spec h, InnerProductSpace.toDual_apply_apply, malliavinDirDeriv_def,
      (hG h).deriv]
  rw [hL, LinearIsometryEquiv.symm_apply_apply]

/-- Inner product identity `⟪malliavinDeriv τ F ω, h⟫_ℝ = malliavinDirDeriv τ F h ω` when the
directional derivative is continuous linear. -/
theorem inner_malliavinDeriv_eq_malliavinDirDeriv {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : H → Ω → Ω} {F : Ω → ℝ} {ω : Ω}
    (hlin : ∃ L : H →L[ℝ] ℝ, ∀ h : H, L h = malliavinDirDeriv τ F h ω) (h : H) :
    inner ℝ (malliavinDeriv τ F ω) h = malliavinDirDeriv τ F h ω := by
  classical
  rw [malliavinDeriv_def]
  simp only [hlin, ↓reduceDIte, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, hlin.choose_spec h]

end Malliavin

/-! ### 3. SHE Partition Function, KPZ Height, Polymer Endpoint, Slope & Stein Operator -/

section KPZDefinitions

/-- SHE partition function $Z_t(x) = \int_{\mathbb{R}} Z_t(x,y) e^{\sigma W(y)}\,\mathrm{d}y$
from Eq. `(1.2)`. -/
noncomputable def shePartition {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ t x : ℝ) (ω : Ω) : ℝ :=
  ∫ y : ℝ, Z t x y ω * Real.exp (σ * W y ω)

/-- Definitional expansion of `shePartition`. -/
lemma shePartition_def {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ t x : ℝ) (ω : Ω) :
    shePartition Z W σ t x ω = ∫ y : ℝ, Z t x y ω * Real.exp (σ * W y ω) := rfl

/-- Cole–Hopf KPZ height function $h_t(x) = \log Z_t(x)$ for $t > 0$, with initial profile
$h_0(x) = \sigma W(x)$ for $t \le 0$ (Eq. `(1.2)`). -/
noncomputable def kpzHeight {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ t x : ℝ) (ω : Ω) : ℝ :=
  if t ≤ 0 then σ * W x ω else Real.log (shePartition Z W σ t x ω)

/-- Definitional expansion of `kpzHeight`. -/
lemma kpzHeight_def {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ t x : ℝ) (ω : Ω) :
    kpzHeight Z W σ t x ω =
      if t ≤ 0 then σ * W x ω else Real.log (shePartition Z W σ t x ω) := rfl

/-- Evaluation of `kpzHeight` at `t = 0`. -/
@[simp] lemma kpzHeight_zero {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ x : ℝ) (ω : Ω) :
    kpzHeight Z W σ 0 x ω = σ * W x ω := by
  simp [kpzHeight]

/-- Evaluation of `kpzHeight` for `0 < t`. -/
@[simp] lemma kpzHeight_of_pos {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    kpzHeight Z W σ t x ω = Real.log (shePartition Z W σ t x ω) := by
  simp [kpzHeight, not_le.mpr ht]

/-- Quenched polymer endpoint density $p_{x,t}(y) = Z_t(x,y) e^{\sigma W(y)} / Z_t(x)$ from
Eq. `(1.3)`. -/
noncomputable def quenchedDensity {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ x t y : ℝ) (ω : Ω) : ℝ :=
  Z t x y ω * Real.exp (σ * W y ω) / shePartition Z W σ t x ω

/-- Definitional expansion of `quenchedDensity`. -/
lemma quenchedDensity_def {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ x t y : ℝ) (ω : Ω) :
    quenchedDensity Z W σ x t y ω =
      Z t x y ω * Real.exp (σ * W y ω) / shePartition Z W σ t x ω := rfl

/-- Quenched polymer endpoint expectation $E_{x,t}[f(Y)] = \int_{\mathbb{R}} f(y) p_{x,t}(y)\,
\mathrm{d}y$ from Eq. `(1.3)`. -/
noncomputable def quenchedExpectation {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ x t : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ y : ℝ, f y * quenchedDensity Z W σ x t y ω

/-- Definitional expansion of `quenchedExpectation`. -/
lemma quenchedExpectation_def {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ x t : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    quenchedExpectation Z W σ x t f ω = ∫ y : ℝ, f y * quenchedDensity Z W σ x t y ω := rfl

/-- Annealed polymer endpoint density $y \mapsto \mathbf{E}[p_{x,t}(y)]$. -/
noncomputable def annealedDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t y : ℝ) : ℝ :=
  ∫ ω : Ω, quenchedDensity Z W σ x t y ω ∂P

/-- Definitional expansion of `annealedDensity`. -/
lemma annealedDensity_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t y : ℝ) :
    annealedDensity P Z W σ x t y = ∫ ω : Ω, quenchedDensity Z W σ x t y ω ∂P := rfl

/-- Annealed polymer endpoint probability measure $\mathbb{P}_{x,t}$ on $\mathbb{R}$ from
Eq. `(1.4)`. -/
noncomputable def annealedMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun y : ℝ ↦ ENNReal.ofReal (annealedDensity P Z W σ x t y))

/-- Definitional expansion of `annealedMeasure`. -/
lemma annealedMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t : ℝ) :
    annealedMeasure P Z W σ x t =
      (volume : Measure ℝ).withDensity
        (fun y : ℝ ↦ ENNReal.ofReal (annealedDensity P Z W σ x t y)) := rfl

/-- Annealed polymer endpoint expectation $\mathbb{E}_{x,t}[f(Y)] = \int_{\mathbb{R}} f(y)\,
\mathrm{d}\mathbb{P}_{x,t}(y)$ from Eq. `(1.4)`. -/
noncomputable def annealedExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, f y ∂annealedMeasure P Z W σ x t

/-- Definitional expansion of `annealedExpectation`. -/
lemma annealedExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ x t : ℝ) (f : ℝ → ℝ) :
    annealedExpectation P Z W σ x t f = ∫ y : ℝ, f y ∂annealedMeasure P Z W σ x t := rfl

/-- KPZ variance scaling function $g_t(x) = \mathbf{Var}[h_t(x)]$ from Eq. `(1.6)`. -/
noncomputable def kpzScaling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t x : ℝ) : ℝ :=
  Var[kpzHeight Z W σ t x; P]

/-- Definitional expansion of `kpzScaling`. -/
lemma kpzScaling_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t x : ℝ) :
    kpzScaling P Z W σ t x = Var[kpzHeight Z W σ t x; P] := rfl

/-- Smoothed KPZ slope observable $X_t(\phi) = -\int_{\mathbb{R}} \phi'(z) h_t(z)\,\mathrm{d}z$. -/
noncomputable def kpzSlope {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ t : ℝ) (φ : ℝ → ℝ) (ω : Ω) : ℝ :=
  -∫ z : ℝ, deriv φ z * kpzHeight Z W σ t z ω

/-- Definitional expansion of `kpzSlope`. -/
lemma kpzSlope_def {Ω : Type*} (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ)
    (σ t : ℝ) (φ : ℝ → ℝ) (ω : Ω) :
    kpzSlope Z W σ t φ ω = -∫ z : ℝ, deriv φ z * kpzHeight Z W σ t z ω := rfl

/-- Primitive $\psi(x) = \int_{\mathbb{R}} \phi(u) \mathbf{1}_x(u)\,\mathrm{d}u$ vanishing at
$0$. -/
noncomputable def primitiveZero (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u : ℝ, φ u * signedIndicator x u

/-- Definitional expansion of `primitiveZero`. -/
lemma primitiveZero_def (φ : ℝ → ℝ) (x : ℝ) :
    primitiveZero φ x = ∫ u : ℝ, φ u * signedIndicator x u := rfl

/-- Cross-correlation $(\phi_2 \star \phi_1)(u) = \int_{\mathbb{R}} \phi_2(z)\phi_1(z+u)\,
\mathrm{d}z$. -/
noncomputable def crossCorrelation (φ₂ φ₁ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ z : ℝ, φ₂ z * φ₁ (z + u)

/-- Definitional expansion of `crossCorrelation`. -/
lemma crossCorrelation_def (φ₂ φ₁ : ℝ → ℝ) (u : ℝ) :
    crossCorrelation φ₂ φ₁ u = ∫ z : ℝ, φ₂ z * φ₁ (z + u) := rfl

/-- Joint law $\theta_t$ of $(X_0(\phi_1), X_t(\phi_2))$ on Euclidean $\mathbb{R}^2$. -/
noncomputable def slopeJointLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  P.map (fun ω ↦ !₂[kpzSlope Z W σ 0 φ₁ ω, kpzSlope Z W σ t φ₂ ω])

/-- Definitional expansion of `slopeJointLaw`. -/
lemma slopeJointLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    slopeJointLaw P Z W σ t φ₁ φ₂ =
      P.map (fun ω ↦ !₂[kpzSlope Z W σ 0 φ₁ ω, kpzSlope Z W σ t φ₂ ω]) := rfl

/-- Product measure $\eta_t$ of the marginals of $(X_0(\phi_1), X_t(\phi_2))$ on Euclidean
$\mathbb{R}^2$. -/
noncomputable def slopeProductLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((P.map (kpzSlope Z W σ 0 φ₁)).prod (P.map (kpzSlope Z W σ t φ₂))).map
    (fun p : ℝ × ℝ ↦ !₂[p.1, p.2])

/-- Definitional expansion of `slopeProductLaw`. -/
lemma slopeProductLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ t : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    slopeProductLaw P Z W σ t φ₁ φ₂ =
      ((P.map (kpzSlope Z W σ 0 φ₁)).prod (P.map (kpzSlope Z W σ t φ₂))).map
        (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) := rfl

/-- Two-dimensional Stein operator
$\mathcal{N} f(x_1, x_2) = \sigma_1^2 \partial_{x_1} f(x_1, x_2) - x_1 f(x_1, x_2)$
from Eq. `(2.7)`. -/
noncomputable def steinTwoDimOp (σ₁ : ℝ) (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  σ₁ ^ 2 * deriv (fun u : ℝ ↦ f u x₂) x₁ - x₁ * f x₁ x₂

/-- Definitional expansion of `steinTwoDimOp`. -/
lemma steinTwoDimOp_def (σ₁ : ℝ) (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    steinTwoDimOp σ₁ f x₁ x₂ = σ₁ ^ 2 * deriv (fun u : ℝ ↦ f u x₂) x₁ - x₁ * f x₁ x₂ := rfl

/-- Pointwise evaluation of `steinTwoDimOp`. -/
@[simp] lemma steinTwoDimOp_apply (σ₁ : ℝ) (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    steinTwoDimOp σ₁ f x₁ x₂ = σ₁ ^ 2 * deriv (fun u : ℝ ↦ f u x₂) x₁ - x₁ * f x₁ x₂ := rfl

/-- Standing mathematical properties of the SHE Green kernel $Z_t(x,y)$ coupled to a continuous
modification $W$ of `twoSidedWiener I` and Cameron–Martin shifts $\tau$: strict positivity,
sub-Gaussian exponential-weight integrability, $L^2$ regularity of $h_t(x) = \log Z_t(x)$,
invariance under Cameron–Martin shifts of $W$ (independence of space-time white noise from $W$),
spatial translation stationarity, and spatial reflection symmetry at $x = 0$. -/
structure IsSheGreenKernel {Ω : Type*} [MeasurableSpace Ω]
    (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω)
    (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ : ℝ) : Prop where
  sigma_pos : 0 < σ
  wiener_modification : ∀ y : ℝ, W y =ᵐ[P] twoSidedWiener I y
  wiener_continuous : ∀ ω : Ω, Continuous (fun y : ℝ ↦ W y ω)
  wiener_sublinear : ∀ ω : Ω, ∃ C : ℝ, ∀ y : ℝ, |W y ω| ≤ C + |y|
  wiener_shift : ∀ (h : Lp ℝ 2 (volume : Measure ℝ)) (y : ℝ) (ω : Ω),
    W y (τ h ω) = W y ω + inner ℝ (signedIndicatorLp y) h
  kernel_continuous : ∀ {t : ℝ}, 0 < t → ∀ (x : ℝ) (ω : Ω), Continuous (fun y : ℝ ↦ Z t x y ω)
  kernel_measurable : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
    Measurable (Function.uncurry (fun y ω ↦ Z t x y ω))
  kernel_pos : ∀ {t : ℝ}, 0 < t → ∀ (x y : ℝ) (ω : Ω), 0 < Z t x y ω
  integrable_kernel_exp : ∀ {t : ℝ}, 0 < t → ∀ (x M : ℝ) (ω : Ω),
    Integrable (fun y : ℝ ↦ Real.exp (M * |y|) * Z t x y ω) volume
  integrable_quenched_exp : ∀ {t : ℝ}, 0 < t → ∀ (x M : ℝ),
    Integrable (Function.uncurry (fun y ω ↦ Real.exp (M * |y|) *
      quenchedDensity Z W σ x t y ω)) (volume.prod P)
  integrable_annealed_exp : ∀ {t : ℝ}, 0 < t → ∀ (x M : ℝ),
    Integrable (fun y : ℝ ↦ Real.exp (M * |y|) *
      annealedDensity P Z W σ x t y) volume
  height_continuous : ∀ {t : ℝ}, 0 < t → ∀ ω : Ω,
    Continuous (fun z : ℝ ↦ kpzHeight Z W σ t z ω)
  memLp_log_partition : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
    MemLp (kpzHeight Z W σ t x) 2 P
  memLp_sup_height_on_Icc : ∀ {t : ℝ}, 0 < t → ∀ a b : ℝ,
    ∃ B : Ω → ℝ, MemLp B 2 P ∧ ∀ z ∈ Set.Icc a b, ∀ ω : Ω,
      |kpzHeight Z W σ t z ω| ≤ B ω
  memLp_sup_quenched_exp_on_Icc : ∀ {t : ℝ}, 0 < t → ∀ (a b M : ℝ),
    ∃ B : Ω → ℝ, MemLp B 2 P ∧ ∀ z ∈ Set.Icc a b, ∀ ω : Ω,
      quenchedExpectation Z W σ z t (fun y ↦ Real.exp (M * |y|)) ω ≤ B ω
  shift_invariant_kernel : ∀ {t : ℝ}, 0 < t →
    ∀ (x y : ℝ) (h : Lp ℝ 2 volume) (ω : Ω),
      Z t x y (τ h ω) = Z t x y ω
  spatial_shift_law : ∀ {t : ℝ} (ht : 0 < t) (x : ℝ),
    IdentDistrib
      (fun ω ↦ ((⟨fun y : ℝ ↦ Z t x (x + y) ω,
          (kernel_continuous ht x ω).comp (continuous_const.add continuous_id)⟩ : C(ℝ, ℝ)),
        (⟨fun y : ℝ ↦ W (x + y) ω - W x ω,
          ((wiener_continuous ω).comp (continuous_const.add continuous_id)).sub
            continuous_const⟩ : C(ℝ, ℝ))))
      (fun ω ↦ ((⟨fun y : ℝ ↦ Z t 0 y ω, kernel_continuous ht 0 ω⟩ : C(ℝ, ℝ)),
        (⟨fun y : ℝ ↦ W y ω, wiener_continuous ω⟩ : C(ℝ, ℝ))))
      P P
  reflection_law_zero : ∀ {t : ℝ} (ht : 0 < t),
    IdentDistrib
      (fun ω ↦ ((⟨fun y : ℝ ↦ Z t 0 (-y) ω,
          (kernel_continuous ht 0 ω).comp continuous_neg⟩ : C(ℝ, ℝ)),
        (⟨fun y : ℝ ↦ W (-y) ω, (wiener_continuous ω).comp continuous_neg⟩ : C(ℝ, ℝ))))
      (fun ω ↦ ((⟨fun y : ℝ ↦ Z t 0 y ω, kernel_continuous ht 0 ω⟩ : C(ℝ, ℝ)),
        (⟨fun y : ℝ ↦ W y ω, wiener_continuous ω⟩ : C(ℝ, ℝ))))
      P P

end KPZDefinitions

end Papers.arxiv_2208_14987
