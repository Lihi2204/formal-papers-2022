module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernandez-Hernandez, Simon Cancela,
   Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J.
   Winkel, A. Dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas,
   "Semi-Assisted Signal Authentication Based on Galileo ACAS", arXiv:2204.14026v1,
   https://arxiv.org/abs/2204.14026. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2204_14026.SignalModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Position Authentication Verification, Gaussian Residual Law, and Variance Refutations

Formalizes Section "Position Authentication Check based on E6 Measurements" (Equations (22)–(25))
and the statistical variance model in Annex A of *Semi-Assisted Signal Authentication Based on
Galileo ACAS* (`arXiv:2204.14026v1`), built on Mathlib's `ProbabilityTheory.gaussianReal`,
`HasGaussianLaw`, `iIndepFun`, and `variance`.

## Main definitions

* `measAuthIndicator`, `positionAuthProduct`: per-satellite authentication indicator `ξ_j^k`
  (Eq. (22)) and multi-satellite position authentication product `∏_{k=1}^κ ξ_j^k` (Eq. (23)).
* `authThreshold`: confidence threshold `γ_auth = K * σ_auth` (Eq. (24)).
* `repairedAuthVariance`, `repairedAuthVarianceNNReal`: exact variance formula with squared
  ionospheric dispersion factor `(f_1^2 / f_6^2 - 1)^2` repairing Equation (25) and Annex A.
* `paperEq25AuthVariance`, `paperAnnexAGenAuthVariance`: literal Equation (25) and Annex A
  generalized variance expressions for formal counterexample comparison.
* `residualCoeffs`, `residualRV`: the seven-term pseudorange error residual from Annex A.

## Main results

* `positionAuthProduct_eq_one_iff`, `positionAuthProduct_mono_threshold`: exact equivalence of
  Eq. (23) with universal per-satellite threshold satisfaction and monotonicity in `γ_auth`.
* `variance_residualRV_eq_repaired`: exact variance of `residualRV` under pairwise-independent
  square-integrable error components (yielding `(f_1^2 / f_6^2 - 1)^2 * Var[ε_{I,E1}]`).
* `residualRV_hasLaw_gaussianReal`: exact zero-mean Gaussian law `N(0, σ_auth,corr^2)` of the
  signed residual under mutually independent zero-mean Gaussian error components.
* `counterexample_eq25_variance_galileo`, `eq25_negative_for_lower_freq`: compiling standard-axiom
  counterexamples on a concrete 7-Gaussian product probability space refuting literal Eq. (25) and
  the unsquared `|f_a^2 / f_b^2 - 1|` Annex A generalization.
* `abs_not_hasLaw_gaussianReal_of_pos`, `counterexample_line287_abs_not_gaussian`: compiling
  refutation of the literal claim in the prose before Equation (25) that `|τ_{E6} - τ̂_{E6}|`
  follows `N(0, σ^2)`.
* `prob_abs_ge_le_chebyshev`, `gaussianReal_abs_ge_le_komatu`, `gaussian_confidence_K2_gt_95pct`,
  `gaussian_confidence_K3_gt_997pct`, `prob_position_not_authenticated_le_sum`: Chebyshev and
  Komatu Gaussian tail bounds rigorously proving the paper's 95% (`K = 2`) and 99.7% (`K = 3`)
  confidence intervals (Equation (24)) and the multi-satellite false-rejection union bound.
-/

public section

namespace Papers.arxiv_2204_14026

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### Equations (22)–(23): Per-satellite and multi-satellite authentication decision logic -/

/-- **Equation (22)**: per-satellite authentication indicator `ξ_j^k ∈ {0, 1}`, equal to `1` if
`|τ_{j,E6}^k - τ̂_{j,E6}^k| ≤ γ_auth` and `0` otherwise. -/
noncomputable def measAuthIndicator (τE6 τE6Hat γAuth : ℝ) : ℕ :=
  Set.indicator {x : ℝ | |x| ≤ γAuth} (fun _ => 1) (τE6 - τE6Hat)

/-- Per-satellite measurement is authenticated (`ξ_j^k = 1`) iff the residual is within `γ_auth`. -/
theorem measAuthIndicator_eq_one_iff (τE6 τE6Hat γAuth : ℝ) :
    measAuthIndicator τE6 τE6Hat γAuth = 1 ↔ |τE6 - τE6Hat| ≤ γAuth := by
  by_cases h : |τE6 - τE6Hat| ≤ γAuth
  · simp [measAuthIndicator, Set.indicator_of_mem, h]
  · simp [measAuthIndicator, Set.indicator_of_notMem, h]

/-- Per-satellite measurement is not authenticated (`ξ_j^k = 0`) iff the residual exceeds `γ_auth`.
-/
theorem measAuthIndicator_eq_zero_iff (τE6 τE6Hat γAuth : ℝ) :
    measAuthIndicator τE6 τE6Hat γAuth = 0 ↔ γAuth < |τE6 - τE6Hat| := by
  by_cases h : |τE6 - τE6Hat| ≤ γAuth
  · simp [measAuthIndicator, Set.indicator_of_mem, h]
  · simp [measAuthIndicator, Set.indicator_of_notMem, h, not_le.mp h]

/-- Every per-satellite indicator takes values in `{0, 1}`. -/
theorem measAuthIndicator_le_one (τE6 τE6Hat γAuth : ℝ) :
    measAuthIndicator τE6 τE6Hat γAuth ≤ 1 := by
  by_cases h : |τE6 - τE6Hat| ≤ γAuth
  · simp [measAuthIndicator, Set.indicator_of_mem, h]
  · simp [measAuthIndicator, Set.indicator_of_notMem, h]

/-- **Equation (23)**: multi-satellite position authentication product `∏_{k=1}^κ ξ_j^k`. -/
noncomputable def positionAuthProduct {κ : ℕ} (τE6 τE6Hat : Fin κ → ℝ) (γAuth : ℝ) : ℕ :=
  ∏ k : Fin κ, measAuthIndicator (τE6 k) (τE6Hat k) γAuth

/-- The multi-satellite position authentication product takes values in `{0, 1}`. -/
theorem positionAuthProduct_le_one {κ : ℕ} (τE6 τE6Hat : Fin κ → ℝ) (γAuth : ℝ) :
    positionAuthProduct τE6 τE6Hat γAuth ≤ 1 := by
  unfold positionAuthProduct
  exact Finset.prod_le_one fun k _ => measAuthIndicator_le_one _ _ _

/-- **Equation (23)** characterization: the position is authenticated (`∏_{k=1}^κ ξ_j^k = 1`) if
and only if every satellite `k` passes its pseudorange consistency check. -/
theorem positionAuthProduct_eq_one_iff {κ : ℕ} (τE6 τE6Hat : Fin κ → ℝ) (γAuth : ℝ) :
    positionAuthProduct τE6 τE6Hat γAuth = 1 ↔ ∀ k : Fin κ, |τE6 k - τE6Hat k| ≤ γAuth := by
  unfold positionAuthProduct
  rw [Finset.prod_eq_one_iff_of_le_one (fun k _ => measAuthIndicator_le_one _ _ _)]
  simp [measAuthIndicator_eq_one_iff]

/-- The position fails authentication (`∏_{k=1}^κ ξ_j^k = 0`) if and only if at least one
satellite exceeds the threshold `γ_auth`. -/
theorem positionAuthProduct_eq_zero_iff {κ : ℕ} (τE6 τE6Hat : Fin κ → ℝ) (γAuth : ℝ) :
    positionAuthProduct τE6 τE6Hat γAuth = 0 ↔ ∃ k : Fin κ, γAuth < |τE6 k - τE6Hat k| := by
  have hle := positionAuthProduct_le_one τE6 τE6Hat γAuth
  have hiff : positionAuthProduct τE6 τE6Hat γAuth = 0 ↔
      positionAuthProduct τE6 τE6Hat γAuth ≠ 1 := by omega
  rw [hiff, ne_eq, positionAuthProduct_eq_one_iff]
  push Not
  rfl

/-- Increasing the authentication threshold `γ_auth` can only increase `positionAuthProduct`. -/
@[gcongr]
theorem positionAuthProduct_mono_threshold {κ : ℕ} (τE6 τE6Hat : Fin κ → ℝ)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    positionAuthProduct τE6 τE6Hat γ₁ ≤ positionAuthProduct τE6 τE6Hat γ₂ := by
  unfold positionAuthProduct
  refine Finset.prod_le_prod fun k _ => ?_
  by_cases h₁ : |τE6 k - τE6Hat k| ≤ γ₁
  · have h₂ : |τE6 k - τE6Hat k| ≤ γ₂ := le_trans h₁ hγ
    simp [measAuthIndicator, Set.indicator_of_mem, h₁, h₂]
  · simp [measAuthIndicator, Set.indicator_of_notMem, h₁]

/-! ### Equations (24)–(25) & Annex A: Threshold, variance formulas, and 7-component residual -/

/-- **Equation (24)**: authentication threshold `γ_auth = K * σ_auth`. -/
@[expose] def authThreshold (K σAuth : ℝ) : ℝ :=
  K * σAuth

/-- Repaired authentication variance formula (Equation (25) and Annex A), with the ionospheric
dispersion factor properly squared:
`σ_HWB^2 + σ_BGD^2 + σ_{I,E1}^2 * (f_1^2 / f_6^2 - 1)^2 + σ_{MP,E6}^2 + σ_{MP,E1}^2 +
σ_{n,E6}^2 + σ_{n,E1}^2`. -/
@[expose] noncomputable def repairedAuthVariance
    (f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq : ℝ) : ℝ :=
  σHWB_sq + σBGD_sq + σIE1_sq * ionoDispersionFactor f₁ f₆ ^ 2 +
    σMPE6_sq + σMPE1_sq + σnE6_sq + σnE1_sq

/-- Nonnegative-real (`ℝ≥0`) version of `repairedAuthVariance` indexed by `v : Fin 7 → ℝ≥0`
representing `(σ_HWB^2, σ_BGD^2, σ_{I,E1}^2, σ_{MP,E6}^2, σ_{MP,E1}^2, σ_{n,E6}^2, σ_{n,E1}^2)`. -/
noncomputable def repairedAuthVarianceNNReal (f₁ f₆ : ℝ) (v : Fin 7 → ℝ≥0) : ℝ≥0 :=
  v 0 + v 1 + ⟨ionoDispersionFactor f₁ f₆ ^ 2, sq_nonneg _⟩ * v 2 + v 3 + v 4 + v 5 + v 6

/-- Real coercion of `repairedAuthVarianceNNReal` equals `repairedAuthVariance`. -/
theorem coe_repairedAuthVarianceNNReal (f₁ f₆ : ℝ) (v : Fin 7 → ℝ≥0) :
    (repairedAuthVarianceNNReal f₁ f₆ v : ℝ) =
      repairedAuthVariance f₁ f₆ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  unfold repairedAuthVarianceNNReal repairedAuthVariance
  change (v 0 : ℝ) + (v 1 : ℝ) + ionoDispersionFactor f₁ f₆ ^ 2 * (v 2 : ℝ) +
      (v 3 : ℝ) + (v 4 : ℝ) + (v 5 : ℝ) + (v 6 : ℝ) = _
  ring

/-- If the hardware-bias error variance `v 0` is strictly positive, the total repaired
authentication variance is strictly positive (nonzero). -/
theorem repairedAuthVarianceNNReal_ne_zero_of_pos_zero {f₁ f₆ : ℝ} {v : Fin 7 → ℝ≥0}
    (hv0 : 0 < v 0) : repairedAuthVarianceNNReal f₁ f₆ v ≠ 0 := by
  intro h
  have hle : v 0 ≤ repairedAuthVarianceNNReal f₁ f₆ v := by
    unfold repairedAuthVarianceNNReal
    exact le_add_of_le_left (le_add_of_le_left (le_add_of_le_left
      (le_add_of_le_left (le_add_of_le_left (le_self_add)))))
  rw [h] at hle
  exact not_lt_of_ge hle hv0

/-- The repaired authentication variance is always nonnegative for nonnegative component variances,
for arbitrary frequencies `f_1, f_6` (without needing `|·|` as in Annex A). -/
theorem repairedAuthVariance_nonneg
    {f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq : ℝ}
    (h0 : 0 ≤ σHWB_sq) (h1 : 0 ≤ σBGD_sq) (h2 : 0 ≤ σIE1_sq) (h3 : 0 ≤ σMPE6_sq)
    (h4 : 0 ≤ σMPE1_sq) (h5 : 0 ≤ σnE6_sq) (h6 : 0 ≤ σnE1_sq) :
    0 ≤ repairedAuthVariance f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq := by
  unfold repairedAuthVariance
  positivity

/-- Literal **Equation (25)** with unsquared `(f_1^2 / f_6^2 - 1)` factor. -/
@[expose] noncomputable def paperEq25AuthVariance
    (f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq : ℝ) : ℝ :=
  σHWB_sq + σBGD_sq + σIE1_sq * ionoDispersionFactor f₁ f₆ +
    σMPE6_sq + σMPE1_sq + σnE6_sq + σnE1_sq

/-- Literal Annex A generalization with unsquared `|f_a^2 / f_b^2 - 1|` factor. -/
@[expose] noncomputable def paperAnnexAGenAuthVariance
    (fₐ f_b σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq : ℝ) : ℝ :=
  σHWB_sq + σBGD_sq + σIE1_sq * |ionoDispersionFactor fₐ f_b| +
    σMPE6_sq + σMPE1_sq + σnE6_sq + σnE1_sq

/-- Exact algebraic discrepancy between literal Equation (25) and the repaired variance formula. -/
theorem paperEq25AuthVariance_sub_repaired
    (f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq : ℝ) :
    paperEq25AuthVariance f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq -
      repairedAuthVariance f₁ f₆ σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq =
      σIE1_sq * (ionoDispersionFactor f₁ f₆ - ionoDispersionFactor f₁ f₆ ^ 2) := by
  unfold paperEq25AuthVariance repairedAuthVariance
  ring

/-- Exact algebraic discrepancy between the Annex A `|f_a^2 / f_b^2 - 1|` variance formula and the
repaired variance formula. -/
theorem paperAnnexAGenAuthVariance_sub_repaired
    (fₐ f_b σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq : ℝ) :
    paperAnnexAGenAuthVariance fₐ f_b σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq -
      repairedAuthVariance fₐ f_b σHWB_sq σBGD_sq σIE1_sq σMPE6_sq σMPE1_sq σnE6_sq σnE1_sq =
      σIE1_sq * (|ionoDispersionFactor fₐ f_b| - ionoDispersionFactor fₐ f_b ^ 2) := by
  unfold paperAnnexAGenAuthVariance repairedAuthVariance
  ring

/-- Linear coefficients of the seven error terms in Annex A:
`(1, 1, f_1^2 / f_6^2 - 1, 1, -1, 1, -1)`. -/
@[expose] noncomputable def residualCoeffs (f₁ f₆ : ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => ionoDispersionFactor f₁ f₆
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => -1

/-- The seven-term signed pseudorange error residual from Annex A:
`ε_HWB + ε_BGD + (f_1^2 / f_6^2 - 1) * ε_{I,E1} + ε_{MP,E6} - ε_{MP,E1} + ε_{n,E6} - ε_{n,E1}`. -/
noncomputable def residualRV {Ω : Type*} (f₁ f₆ : ℝ) (ε : Fin 7 → Ω → ℝ) (ω : Ω) : ℝ :=
  ε 0 ω + ε 1 ω + ionoDispersionFactor f₁ f₆ * ε 2 ω + ε 3 ω - ε 4 ω + ε 5 ω - ε 6 ω

/-- `residualRV` expressed as a finite linear combination over `Fin 7`. -/
theorem residualRV_eq_sum {Ω : Type*} (f₁ f₆ : ℝ) (ε : Fin 7 → Ω → ℝ) (ω : Ω) :
    residualRV f₁ f₆ ε ω = ∑ i : Fin 7, residualCoeffs f₁ f₆ i * ε i ω := by
  rw [Fin.sum_univ_seven]
  unfold residualRV residualCoeffs
  ring

/-- Zero-mean property: if each error component has expectation `0`, the residual has mean `0`. -/
theorem integral_residualRV_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f₁ f₆ : ℝ) {ε : Fin 7 → Ω → ℝ}
    (hint : ∀ i : Fin 7, Integrable (ε i) P) (hmean : ∀ i : Fin 7, ∫ ω, ε i ω ∂P = 0) :
    ∫ ω, residualRV f₁ f₆ ε ω ∂P = 0 := by
  have hfun : residualRV f₁ f₆ ε = fun ω => ∑ i : Fin 7, residualCoeffs f₁ f₆ i * ε i ω := by
    ext ω
    exact residualRV_eq_sum f₁ f₆ ε ω
  rw [hfun, integral_finsetSum _ fun i _ => (hint i).const_mul (residualCoeffs f₁ f₆ i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, hmean i, mul_zero]

/-- **Exact variance theorem (repair of Eq. (25) and Annex A)**: for any pairwise-independent
square-integrable error components `ε : Fin 7 → Ω → ℝ`, the variance of `residualRV f₁ f₆ ε`
equals `repairedAuthVariance`, with the squared ionospheric dispersion factor
`(f_1^2 / f_6^2 - 1)^2`. -/
theorem variance_residualRV_eq_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f₁ f₆ : ℝ) {ε : Fin 7 → Ω → ℝ}
    (hLp : ∀ i : Fin 7, MemLp (ε i) 2 P)
    (hind : Set.Pairwise (Set.univ : Set (Fin 7)) fun i j => IndepFun (ε i) (ε j) P) :
    Var[residualRV f₁ f₆ ε; P] =
      repairedAuthVariance f₁ f₆
        Var[ε 0; P] Var[ε 1; P] Var[ε 2; P] Var[ε 3; P] Var[ε 4; P] Var[ε 5; P] Var[ε 6; P] := by
  let Y : Fin 7 → Ω → ℝ := fun i ω => residualCoeffs f₁ f₆ i * ε i ω
  have hfun : residualRV f₁ f₆ ε = ∑ i : Fin 7, Y i := by
    ext ω
    simp only [Finset.sum_apply, Y]
    exact residualRV_eq_sum f₁ f₆ ε ω
  have hYLp : ∀ i ∈ (Finset.univ : Finset (Fin 7)), MemLp (Y i) 2 P := fun i _ =>
    (hLp i).const_mul (residualCoeffs f₁ f₆ i)
  have hYind : Set.Pairwise (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7))
      fun i j => IndepFun (Y i) (Y j) P := by
    intro i _ j _ hij
    exact (hind (Set.mem_univ i) (Set.mem_univ j) hij).comp
      (measurable_const_mul (residualCoeffs f₁ f₆ i))
      (measurable_const_mul (residualCoeffs f₁ f₆ j))
  rw [hfun, IndepFun.variance_sum hYLp hYind]
  have hvarY : ∀ i : Fin 7, Var[Y i; P] = residualCoeffs f₁ f₆ i ^ 2 * Var[ε i; P] :=
    fun i => variance_const_mul (residualCoeffs f₁ f₆ i) (ε i) P
  simp_rw [hvarY, Fin.sum_univ_seven]
  unfold residualCoeffs repairedAuthVariance
  ring

/-- **Main Gaussian Law Theorem (repair of Equation (25) & Annex A)**: if the seven error
components are mutually independent zero-mean Gaussian random variables `ε_i ~ N(0, v_i)`, then
the signed pseudorange residual `τ_{E6}^k - τ̂_{E6}^k` follows `N(0, σ_{auth,corr}^2)` with
variance `repairedAuthVarianceNNReal f₁ f₆ v`. -/
theorem residualRV_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f₁ f₆ : ℝ) {ε : Fin 7 → Ω → ℝ} {v : Fin 7 → ℝ≥0}
    (hind : iIndepFun ε P)
    (hgauss : ∀ i : Fin 7, HasLaw (ε i) (gaussianReal 0 (v i)) P) :
    HasLaw (residualRV f₁ f₆ ε) (gaussianReal 0 (repairedAuthVarianceNNReal f₁ f₆ v)) P := by
  have hG : ∀ i : Fin 7, HasGaussianLaw (ε i) P := fun i => (hgauss i).hasGaussianLaw
  have hjoint : HasGaussianLaw (fun ω => (ε · ω)) P := hind.hasGaussianLaw hG
  let L : (Fin 7 → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin 7, residualCoeffs f₁ f₆ i • ContinuousLinearMap.proj (R := ℝ) i
  have hcomp : L ∘ (fun ω => (ε · ω)) = residualRV f₁ f₆ ε := by
    ext ω
    simp only [Function.comp_apply, L, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact (residualRV_eq_sum f₁ f₆ ε ω).symm
  have hresG : HasGaussianLaw (residualRV f₁ f₆ ε) P := by
    rw [← hcomp]
    exact hjoint.map L
  have hmean_i : ∀ i : Fin 7, ∫ ω, ε i ω ∂P = 0 := fun i => by
    have h : ∫ ω, ε i ω ∂P = ∫ x, x ∂(P.map (ε i)) :=
      (integral_map (hgauss i).aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [h, (hgauss i).map_eq, integral_id_gaussianReal]
  have hmean : ∫ ω, residualRV f₁ f₆ ε ω ∂P = 0 :=
    integral_residualRV_eq_zero f₁ f₆ (fun i => (hG i).integrable) hmean_i
  have hvar_i : ∀ i : Fin 7, Var[ε i; P] = (v i : ℝ) := fun i => by
    rw [← variance_id_map (hgauss i).aemeasurable, (hgauss i).map_eq, variance_id_gaussianReal]
  have hvar : Var[residualRV f₁ f₆ ε; P] = (repairedAuthVarianceNNReal f₁ f₆ v : ℝ) := by
    rw [variance_residualRV_eq_repaired f₁ f₆ (fun i => (hG i).memLp_two)
        (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [hvar_i]
    exact (coe_repairedAuthVarianceNNReal f₁ f₆ v).symm
  refine ⟨hresG.aemeasurable, ?_⟩
  rw [hresG.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]

/-! ### Formalization Note Counterexamples (Eq. (25), Annex A, and prose before Eq. (25)) -/

/-- Canonical 7-factor Gaussian product measure for concrete statistical witnesses and
counterexamples. -/
noncomputable def sevenGaussianMeasure (v : Fin 7 → ℝ≥0) : Measure (Fin 7 → ℝ) :=
  Measure.pi fun i : Fin 7 => gaussianReal 0 (v i)

/-- Coordinate projections on `sevenGaussianMeasure v` are mutually independent. -/
theorem iIndepFun_eval_sevenGaussian (v : Fin 7 → ℝ≥0) :
    iIndepFun (fun (i : Fin 7) (ω : Fin 7 → ℝ) => ω i) (sevenGaussianMeasure v) := by
  have h := iIndepFun_pi (μ := fun i : Fin 7 => gaussianReal 0 (v i))
    (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)
  simpa [sevenGaussianMeasure] using h

/-- Each coordinate `ω ↦ ω i` on `sevenGaussianMeasure v` has exact law `gaussianReal 0 (v i)`. -/
theorem hasLaw_eval_sevenGaussian (v : Fin 7 → ℝ≥0) (i : Fin 7) :
    HasLaw (fun ω : Fin 7 → ℝ => ω i) (gaussianReal 0 (v i)) (sevenGaussianMeasure v) := by
  have hmp : MeasurePreserving (Function.eval i) (sevenGaussianMeasure v) (gaussianReal 0 (v i)) :=
    measurePreserving_eval (fun j : Fin 7 => gaussianReal 0 (v j)) i
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- **Formalization Note counterexample (Equation (25) and Annex A)**: on the concrete probability
space `sevenGaussianMeasure v` of 7 independent zero-mean Gaussian errors with Galileo E1/E6
frequencies (`f_1 = 1575.42` MHz, `f_6 = 1278.75` MHz) and any strictly positive ionospheric
variance `v 2 > 0`, the true residual variance is strictly smaller than BOTH the literal Equation
(25) formula and the generalized `|f_a^2 / f_b^2 - 1|` Annex A formula. -/
theorem counterexample_eq25_variance_galileo (v : Fin 7 → ℝ≥0) (hv2 : 0 < (v 2 : ℝ)) :
    let P := sevenGaussianMeasure v
    let coord : Fin 7 → (Fin 7 → ℝ) → ℝ := fun i ω => ω i
    IsProbabilityMeasure P ∧
    iIndepFun coord P ∧
    (∀ i : Fin 7, HasLaw (coord i) (gaussianReal 0 (v i)) P) ∧
    Var[residualRV galileoF1MHz galileoF6MHz coord; P] <
      paperEq25AuthVariance galileoF1MHz galileoF6MHz
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∧
    Var[residualRV galileoF1MHz galileoF6MHz coord; P] <
      paperAnnexAGenAuthVariance galileoF1MHz galileoF6MHz
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  intro P coord
  have hprob : IsProbabilityMeasure P := by
    dsimp only [P, sevenGaussianMeasure]
    infer_instance
  have hind : iIndepFun coord P := iIndepFun_eval_sevenGaussian v
  have hlaw : ∀ i : Fin 7, HasLaw (coord i) (gaussianReal 0 (v i)) P :=
    hasLaw_eval_sevenGaussian v
  have hres := residualRV_hasLaw_gaussianReal galileoF1MHz galileoF6MHz hind hlaw
  have hvar : Var[residualRV galileoF1MHz galileoF6MHz coord; P] =
      repairedAuthVariance galileoF1MHz galileoF6MHz
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
    rw [← variance_id_map hres.aemeasurable, hres.map_eq, variance_id_gaussianReal,
      coe_repairedAuthVarianceNNReal]
  have hsq : ionoDispersionFactor galileoF1MHz galileoF6MHz ^ 2 <
      ionoDispersionFactor galileoF1MHz galileoF6MHz :=
    ionoDispersionFactor_galileo_sq_lt
  have hpos : 0 < ionoDispersionFactor galileoF1MHz galileoF6MHz := by
    have ⟨hlo, _⟩ := ionoDispersionFactor_galileo_bounds
    linarith
  refine ⟨hprob, hind, hlaw, ?_, ?_⟩
  · rw [hvar]
    unfold repairedAuthVariance paperEq25AuthVariance
    nlinarith
  · rw [hvar]
    unfold repairedAuthVariance paperAnnexAGenAuthVariance
    rw [abs_of_pos hpos]
    nlinarith

/-- When `f_a < f_b` (for example swapping E1 and E6), the unsquared ionospheric coefficient in
literal Equation (25) is strictly negative and can produce a negative "variance". -/
theorem eq25_negative_for_lower_freq :
    paperEq25AuthVariance galileoF6MHz galileoF1MHz 0 0 10 0 0 0 0 < 0 := by
  unfold paperEq25AuthVariance
  linarith [ionoDispersionFactor_galileo_swap_neg]

/-- **Formalization Note refutation (prose before Equation (25))**: for any probability space
`(Ω, P)`, any real random variable `X`, and any positive variance `v ≠ 0`, the absolute value `|X|`
cannot follow a zero-mean Gaussian distribution `N(0, v)` because `|X| ≥ 0` puts zero mass on
`(-∞, 0)` whereas `gaussianReal 0 v` assigns positive probability to `(-∞, 0)`. -/
theorem abs_not_hasLaw_gaussianReal_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ HasLaw (fun ω => |X ω|) (gaussianReal 0 v) P := by
  intro hlaw
  have hpre : (fun ω => |X ω|) ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact abs_nonneg (X ω)
  have hzero : gaussianReal 0 v (Set.Iio (0 : ℝ)) = 0 := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
      hpre, measure_empty]
  have hvol0 : volume (Set.Iio (0 : ℝ)) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 hv) hzero
  have hsub : volume (Set.Ioo (-1 : ℝ) 0) ≤ volume (Set.Iio (0 : ℝ)) :=
    measure_mono fun x hx => hx.2
  rw [hvol0, Real.volume_Ioo] at hsub
  norm_num at hsub

/-- Applying the refutation to our concrete 7-Gaussian residual: for any `v : Fin 7 → ℝ≥0` with at
least one nonzero variance, `|residualRV|` does NOT follow `gaussianReal 0 w` for ANY `w : ℝ≥0`
(positive or zero), whereas the signed `residualRV` DOES follow `N(0, σ_{auth,corr}^2)`. -/
theorem counterexample_line287_abs_not_gaussian (v : Fin 7 → ℝ≥0)
    (hpos : repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz v ≠ 0) :
    let P := sevenGaussianMeasure v
    let D := residualRV galileoF1MHz galileoF6MHz (fun (i : Fin 7) (ω : Fin 7 → ℝ) => ω i)
    HasLaw D (gaussianReal 0 (repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz v)) P ∧
    ∀ w : ℝ≥0, ¬ HasLaw (fun ω => |D ω|) (gaussianReal 0 w) P := by
  intro P D
  have hD : HasLaw D (gaussianReal 0 (repairedAuthVarianceNNReal galileoF1MHz galileoF6MHz v)) P :=
    residualRV_hasLaw_gaussianReal galileoF1MHz galileoF6MHz
      (iIndepFun_eval_sevenGaussian v) (hasLaw_eval_sevenGaussian v)
  refine ⟨hD, fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hpre : (fun ω => |D ω|) ⁻¹' ({0} : Set ℝ) = D ⁻¹' ({0} : Set ℝ) := by
      ext ω
      simp
    have h1 : P (D ⁻¹' ({0} : Set ℝ)) = 1 := by
      have hdirac := congrArg (fun μ => μ ({0} : Set ℝ)) hw.map_eq
      rw [Measure.map_apply_of_aemeasurable hw.aemeasurable (measurableSet_singleton 0),
        gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton 0), hpre] at hdirac
      simpa using hdirac
    have h0 : P (D ⁻¹' ({0} : Set ℝ)) = 0 := by
      have hnull := congrArg (fun μ => μ ({0} : Set ℝ)) hD.map_eq
      rw [Measure.map_apply_of_aemeasurable hD.aemeasurable (measurableSet_singleton 0)] at hnull
      have : NullSingletonClass (gaussianReal 0 (repairedAuthVarianceNNReal galileoF1MHz
          galileoF6MHz v)) := nullSingletonClass_gaussianReal (μ := 0) hpos
      simpa using hnull
    rw [h0] at h1
    exact zero_ne_one h1
  · exact abs_not_hasLaw_gaussianReal_of_pos D hw0 hw

/-! ### Confidence intervals (Eq. (24)): Chebyshev & Komatu Gaussian tail bounds -/

/-- **Chebyshev tail bound for Equation (24)**: for any zero-mean square-integrable residual `D`
with positive variance `σ² = Var[D; P]` and threshold multiplier `K > 0`, the false-rejection
probability is at most `1 / K²`. -/
theorem prob_abs_ge_le_chebyshev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ} (hLp : MemLp D 2 P) (hmean : ∫ ω, D ω ∂P = 0)
    {K : ℝ} (hK : 0 < K) (hvar : 0 < Var[D; P]) :
    P {ω | authThreshold K √Var[D; P] ≤ |D ω|} ≤ ENNReal.ofReal (1 / K ^ 2) := by
  have hσ : 0 < √Var[D; P] := Real.sqrt_pos.mpr hvar
  have hc : 0 < K * √Var[D; P] := mul_pos hK hσ
  have hcheb := meas_ge_le_variance_div_sq hLp hc
  have hset : {ω | authThreshold K √Var[D; P] ≤ |D ω|} = {ω | K * √Var[D; P] ≤ |D ω - P[D]|} := by
    ext ω
    simp [authThreshold, hmean]
  rw [hset]
  refine hcheb.trans_eq ?_
  congr 1
  rw [mul_pow, Real.sq_sqrt hvar.le]
  have hvarne : Var[D; P] ≠ 0 := hvar.ne'
  field_simp [hK.ne', hvarne]

/-- Auxiliary Komatu antiderivative upper bound on `[K, R]` for `0 ≤ K ≤ R`:
`∫ t in K..R, exp (-t² / 2) ≤ (√(K² + 2) - K) * exp (-K² / 2)`. -/
private theorem intervalIntegral_exp_neg_sq_div_two_le {K R : ℝ} (hK : 0 ≤ K) (hKR : K ≤ R) :
    ∫ t in K..R, Real.exp (-(t ^ 2) / 2) ≤ (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2) := by
  let g : ℝ → ℝ := fun t => -(√(t ^ 2 + 2) - t) * Real.exp (-(t ^ 2) / 2)
  let g' : ℝ → ℝ := fun t =>
    ((1 - t / √(t ^ 2 + 2)) + t * (√(t ^ 2 + 2) - t)) * Real.exp (-(t ^ 2) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hpos : (0 : ℝ) < t ^ 2 + 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + 2) (2 * t) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).add_const (2 : ℝ)
    have hsqrt : HasDerivAt (fun x : ℝ => √(x ^ 2 + 2)) (2 * t / (2 * √(t ^ 2 + 2))) t :=
      h1.sqrt hpos.ne'
    have hsub : HasDerivAt (fun x : ℝ => -(√(x ^ 2 + 2) - x))
        (-(2 * t / (2 * √(t ^ 2 + 2)) - 1)) t :=
      (hsqrt.sub (hasDerivAt_id t)).neg
    have hexp_in : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-(2 * t) / 2) t :=
      ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
        (Real.exp (-(t ^ 2) / 2) * (-(2 * t) / 2)) t :=
      hexp_in.exp
    have hmul := hsub.mul hexp
    refine hmul.congr_deriv ?_
    have hsne : √(t ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [g']
    field_simp [hsne]
    ring
  have hle : ∀ t ∈ Set.Icc K R, Real.exp (-(t ^ 2) / 2) ≤ g' t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hK ht.1
    have hpos : (0 : ℝ) < t ^ 2 + 2 := by positivity
    have hspos : 0 < √(t ^ 2 + 2) := Real.sqrt_pos.mpr hpos
    have hsq : √(t ^ 2 + 2) ^ 2 = t ^ 2 + 2 := Real.sq_sqrt hpos.le
    have hkey : t ^ 2 * √(t ^ 2 + 2) ≤ t * (t ^ 2 + 1) := by
      have hsq_le : (t ^ 2 * √(t ^ 2 + 2)) ^ 2 ≤ (t * (t ^ 2 + 1)) ^ 2 := by
        rw [mul_pow, hsq]
        nlinarith [sq_nonneg t]
      have h1 : 0 ≤ t ^ 2 * √(t ^ 2 + 2) := by positivity
      have h2 : 0 ≤ t * (t ^ 2 + 1) := by positivity
      nlinarith
    have hfrac : t / √(t ^ 2 + 2) ≤ t * (√(t ^ 2 + 2) - t) := by
      rw [div_le_iff₀ hspos]
      nlinarith
    have hexp_pos : 0 < Real.exp (-(t ^ 2) / 2) := Real.exp_pos _
    simp only [g']
    nlinarith
  have hcont_exp : Continuous fun t : ℝ => Real.exp (-(t ^ 2) / 2) := by fun_prop
  have hcont_g' : Continuous g' := by
    have hne : ∀ t : ℝ, √(t ^ 2 + 2) ≠ 0 := fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc1 : Continuous fun t : ℝ => √(t ^ 2 + 2) := by fun_prop
    have hc2 : Continuous fun t : ℝ => t / √(t ^ 2 + 2) := continuous_id.div hc1 hne
    have hc3 : Continuous fun t : ℝ => Real.exp (-(t ^ 2) / 2) := by fun_prop
    exact ((continuous_const.sub hc2).add (continuous_id.mul (hc1.sub continuous_id))).mul hc3
  have hmono := intervalIntegral.integral_mono_on hKR
    (hcont_exp.intervalIntegrable (μ := volume) K R)
    (hcont_g'.intervalIntegrable (μ := volume) K R) hle
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont_g'.intervalIntegrable (μ := volume) K R)
  have hgR : g R ≤ 0 := by
    have hR0 : 0 ≤ R := le_trans hK hKR
    have hRle : R ≤ √(R ^ 2 + 2) :=
      calc R = √(R ^ 2) := (Real.sqrt_sq hR0).symm
        _ ≤ √(R ^ 2 + 2) := Real.sqrt_le_sqrt (by linarith)
    have hexp_pos : 0 ≤ Real.exp (-(R ^ 2) / 2) := (Real.exp_pos _).le
    simp only [g]
    nlinarith
  have hgK : -g K = (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2) := by
    simp only [g]
    ring
  linarith

/-- **Komatu standard-normal upper tail bound**: for every `K ≥ 0`,
`∫ t in Set.Ioi K, exp (-t² / 2) ≤ (√(K² + 2) - K) * exp (-K² / 2)`. -/
private theorem integral_Ioi_exp_neg_sq_div_two_le {K : ℝ} (hK : 0 ≤ K) :
    ∫ t in Set.Ioi K, Real.exp (-(t ^ 2) / 2) ≤ (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2) := by
  have hint_full : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) volume := by
    have hpdf := (integrable_gaussianPDFReal 0 1).const_mul (√(2 * Real.pi))
    refine hpdf.congr (ae_of_all _ fun t => ?_)
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
    have hsne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp [gaussianPDFReal_def]
    field_simp [hsne]
  have htend := intervalIntegral_tendsto_integral_Ioi K hint_full.integrableOn tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop K] with R hKR
  exact intervalIntegral_exp_neg_sq_div_two_le hK hKR

/-- **Komatu two-sided Gaussian tail bound**: for any random variable `X ~ N(0, v)` with `v ≠ 0`,
`σ = √v`, and `K ≥ 0`,
`P(|X| ≥ K σ) ≤ √(2 / π) * (√(K² + 2) - K) * exp (-K² / 2)`. -/
theorem gaussianReal_abs_ge_le_komatu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P)
    {K : ℝ} (hK : 0 ≤ K) :
    P {ω | authThreshold K √(v : ℝ) ≤ |X ω|} ≤
      ENNReal.ofReal (√(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2)) := by
  set σ : ℝ := √(v : ℝ)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hvpos
  have hmeas_set : MeasurableSet {x : ℝ | K * σ ≤ |x|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hPeq : P {ω | authThreshold K σ ≤ |X ω|} = gaussianReal 0 v {x : ℝ | K * σ ≤ |x|} := by
    have hpre : {ω | authThreshold K σ ≤ |X ω|} = X ⁻¹' {x : ℝ | K * σ ≤ |x|} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas_set, hX.map_eq]
  rw [hPeq]
  -- Reduce to standard normal `gaussianReal 0 1` by scaling `x = σ * y`.
  have hscale : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [σ, Real.sq_sqrt hvpos.le]
  have hscaled : gaussianReal 0 v {x : ℝ | K * σ ≤ |x|} = gaussianReal 0 1 {y : ℝ | K ≤ |y|} := by
    rw [← hscale, Measure.map_apply (measurable_const_mul σ) hmeas_set]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hσpos]
    constructor <;> intro h <;> nlinarith
  rw [hscaled]
  -- Drop boundary `{K, -K}` (measure 0 under `gaussianReal 0 1`) to pass from `≤` to `<`.
  have hsub : {y : ℝ | K ≤ |y|} ⊆ Set.Ioi K ∪ Set.Iio (-K) ∪ ({K, -K} : Set ℝ) := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy
      rcases lt_or_eq_of_le hy with hlt | rfl
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr (Or.inl rfl)
    · rw [abs_of_neg hy0] at hy
      rcases lt_or_eq_of_le hy with hlt | heq
      · exact Or.inl (Or.inr (show y < -K by linarith))
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull_pair : gaussianReal 0 1 ({K, -K} : Set ℝ) = 0 := by
    apply nonpos_iff_eq_zero.mp
    rw [Set.insert_eq]
    calc gaussianReal 0 1 ({K} ∪ {-K} : Set ℝ)
        ≤ gaussianReal 0 1 {K} + gaussianReal 0 1 {-K} := measure_union_le _ _
      _ = 0 := by simp
  have hsymm : gaussianReal 0 1 (Set.Iio (-K)) = gaussianReal 0 1 (Set.Ioi K) := by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have htwo : gaussianReal 0 1 {y : ℝ | K ≤ |y|} ≤ 2 * gaussianReal 0 1 (Set.Ioi K) := by
    calc gaussianReal 0 1 {y : ℝ | K ≤ |y|}
        ≤ gaussianReal 0 1 (Set.Ioi K ∪ Set.Iio (-K) ∪ {K, -K}) := measure_mono hsub
      _ ≤ gaussianReal 0 1 (Set.Ioi K ∪ Set.Iio (-K)) + gaussianReal 0 1 {K, -K} :=
          measure_union_le _ _
      _ = gaussianReal 0 1 (Set.Ioi K ∪ Set.Iio (-K)) := by rw [hnull_pair, add_zero]
      _ ≤ gaussianReal 0 1 (Set.Ioi K) + gaussianReal 0 1 (Set.Iio (-K)) := measure_union_le _ _
      _ = 2 * gaussianReal 0 1 (Set.Ioi K) := by rw [hsymm, two_mul]
  refine htwo.trans ?_
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi K)]
  have hint_eq : ∫ x in Set.Ioi K, gaussianPDFReal 0 1 x =
      (√(2 * Real.pi))⁻¹ * ∫ x in Set.Ioi K, Real.exp (-(x ^ 2) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [gaussianPDFReal_def]
  rw [hint_eq]
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htail := integral_Ioi_exp_neg_sq_div_two_le hK
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconst : 2 * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
    have h1 : 0 ≤ 2 * (√(2 * Real.pi))⁻¹ := by positivity
    have h2 : 0 ≤ √(2 / Real.pi) := by positivity
    have hsq : (2 * (√(2 * Real.pi))⁻¹) ^ 2 = (√(2 / Real.pi)) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hpi.ne']
    nlinarith
  have hfac_nonneg : 0 ≤ 2 * (√(2 * Real.pi))⁻¹ := by positivity
  calc 2 * ((√(2 * Real.pi))⁻¹ * ∫ x in Set.Ioi K, Real.exp (-(x ^ 2) / 2))
      = (2 * (√(2 * Real.pi))⁻¹) * ∫ x in Set.Ioi K, Real.exp (-(x ^ 2) / 2) := by ring
    _ ≤ (2 * (√(2 * Real.pi))⁻¹) * ((√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left htail hfac_nonneg
    _ = √(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2) := by rw [hconst]; ring

/-- Helper numeric bound `√(2 / π) < 0.798`. -/
private theorem sqrt_two_div_pi_lt : √(2 / Real.pi) < 798 / 1000 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hdiv : 2 / Real.pi < (798 / 1000 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hdiv

/-- Helper converting a Komatu tail upper bound `< ε` into a confidence lower bound `> 1 - ε`. -/
private theorem gaussian_confidence_gt_of_komatu_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P)
    {K ε : ℝ} (hK : 0 ≤ K) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hnum : √(2 / Real.pi) * (√(K ^ 2 + 2) - K) * Real.exp (-(K ^ 2) / 2) < ε) :
    ENNReal.ofReal (1 - ε) < P {ω | |X ω| ≤ authThreshold K √(v : ℝ)} := by
  set t : ℝ := authThreshold K √(v : ℝ)
  have hmeas_le : MeasurableSet {x : ℝ | |x| ≤ t} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hmeas_gt : MeasurableSet {x : ℝ | t < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hP_le : P {ω | |X ω| ≤ t} = gaussianReal 0 v {x : ℝ | |x| ≤ t} := by
    change P (X ⁻¹' {x : ℝ | |x| ≤ t}) = _
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas_le, hX.map_eq]
  have hP_gt : P {ω | t < |X ω|} = gaussianReal 0 v {x : ℝ | t < |x|} := by
    change P (X ⁻¹' {x : ℝ | t < |x|}) = _
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas_gt, hX.map_eq]
  have htail_lt : gaussianReal 0 v {x : ℝ | t < |x|} < ENNReal.ofReal ε := by
    rw [← hP_gt]
    have hmono : P {ω | t < |X ω|} ≤ P {ω | t ≤ |X ω|} :=
      measure_mono fun _ (h : t < |X _|) => le_of_lt h
    exact lt_of_le_of_lt (hmono.trans (gaussianReal_abs_ge_le_komatu hv hX hK))
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hnum)
  have hcompl : {x : ℝ | |x| ≤ t} = {x : ℝ | t < |x|}ᶜ := by
    ext x
    simp
  rw [hP_le, hcompl, measure_compl hmeas_gt (measure_ne_top _ _), measure_univ]
  have hε_le_one : ENNReal.ofReal ε ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hε1
  have hsum : ENNReal.ofReal (1 - ε) + gaussianReal 0 v {x : ℝ | t < |x|} < 1 := by
    calc ENNReal.ofReal (1 - ε) + gaussianReal 0 v {x : ℝ | t < |x|}
        < ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top htail_lt
      _ = ENNReal.ofReal ((1 - ε) + ε) := (ENNReal.ofReal_add (by linarith) hε0.le).symm
      _ = 1 := by simp
  have hadd_eq : 1 - gaussianReal 0 v {x : ℝ | t < |x|} +
      gaussianReal 0 v {x : ℝ | t < |x|} = 1 :=
    tsub_add_cancel_of_le (le_trans htail_lt.le hε_le_one)
  by_contra hnot
  push Not at hnot
  have hge : 1 ≤ ENNReal.ofReal (1 - ε) + gaussianReal 0 v {x : ℝ | t < |x|} := by
    rw [← hadd_eq]
    exact add_le_add_left hnot _
  exact not_lt_of_ge hge hsum

/-- **Paper 95% confidence interval (`K = 2`, Eq. (24))**: for any zero-mean Gaussian
residual `X ~ N(0, σ²)` with `σ > 0`, the probability that `|X| ≤ 2σ` strictly exceeds `95%`. -/
theorem gaussian_confidence_K2_gt_95pct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) :
    ENNReal.ofReal (95 / 100) < P {ω | |X ω| ≤ authThreshold 2 √(v : ℝ)} := by
  have hnum : √(2 / Real.pi) * (√((2 : ℝ) ^ 2 + 2) - 2) * Real.exp (-((2 : ℝ) ^ 2) / 2) <
      5 / 100 := by
    have h1 : √(2 / Real.pi) < 798 / 1000 := sqrt_two_div_pi_lt
    have h2 : √((2 : ℝ) ^ 2 + 2) < 245 / 100 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2nonneg : 0 ≤ √((2 : ℝ) ^ 2 + 2) - 2 := by
      have : (2 : ℝ) ≤ √((2 : ℝ) ^ 2 + 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7387 / 1000 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith
    have hexp_lt : Real.exp (-((2 : ℝ) ^ 2) / 2) < 1354 / 10000 := by
      have heq : Real.exp (-((2 : ℝ) ^ 2) / 2) = (Real.exp 2)⁻¹ := by
        rw [← Real.exp_neg]; congr 1; norm_num
      rw [heq, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    have hprod1 : √(2 / Real.pi) * (√((2 : ℝ) ^ 2 + 2) - 2) < (798 / 1000) * (45 / 100) := by
      have h1nn : 0 ≤ √(2 / Real.pi) := Real.sqrt_nonneg _
      nlinarith
    have hprod1nn : 0 ≤ √(2 / Real.pi) * (√((2 : ℝ) ^ 2 + 2) - 2) :=
      mul_nonneg (Real.sqrt_nonneg _) h2nonneg
    nlinarith [Real.exp_pos (-((2 : ℝ) ^ 2) / 2)]
  have hres := gaussian_confidence_gt_of_komatu_lt hv hX (K := 2) (ε := 5 / 100)
    (by norm_num) (by norm_num) (by norm_num) hnum
  have h95 : (1 : ℝ) - 5 / 100 = 95 / 100 := by norm_num
  rwa [h95] at hres

/-- **Paper 99.7% confidence interval (`K = 3`, Eq. (24))**: for any zero-mean Gaussian
residual `X ~ N(0, σ²)` with `σ > 0`, the probability that `|X| ≤ 3σ` strictly exceeds `99.7%`. -/
theorem gaussian_confidence_K3_gt_997pct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) :
    ENNReal.ofReal (997 / 1000) < P {ω | |X ω| ≤ authThreshold 3 √(v : ℝ)} := by
  have hnum : √(2 / Real.pi) * (√((3 : ℝ) ^ 2 + 2) - 3) * Real.exp (-((3 : ℝ) ^ 2) / 2) <
      3 / 1000 := by
    have h1 : √(2 / Real.pi) < 798 / 1000 := sqrt_two_div_pi_lt
    have h2 : √((3 : ℝ) ^ 2 + 2) < 3317 / 1000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2nonneg : 0 ≤ √((3 : ℝ) ^ 2 + 2) - 3 := by
      have : (3 : ℝ) ≤ √((3 : ℝ) ^ 2 + 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have he : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he9 : (8100 : ℝ) < Real.exp 9 := by
      have hpow : Real.exp 9 = Real.exp 1 ^ 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h9 : ((271828 / 100000 : ℝ) ^ 9) < Real.exp 1 ^ 9 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have hnum9 : (8100 : ℝ) < (271828 / 100000 : ℝ) ^ 9 := by norm_num
      linarith
    have he92 : (90 : ℝ) < Real.exp (9 / 2) := by
      have hsq : Real.exp (9 / 2) * Real.exp (9 / 2) = Real.exp 9 := by
        rw [← Real.exp_add]; norm_num
      have hpos := Real.exp_pos (9 / 2)
      nlinarith
    have hexp_lt : Real.exp (-((3 : ℝ) ^ 2) / 2) < 1 / 90 := by
      have heq : Real.exp (-((3 : ℝ) ^ 2) / 2) = (Real.exp (9 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; norm_num
      rw [heq, inv_lt_comm₀ (Real.exp_pos (9 / 2)) (by norm_num)]
      linarith
    have hprod1 : √(2 / Real.pi) * (√((3 : ℝ) ^ 2 + 2) - 3) < (798 / 1000) * (317 / 1000) := by
      have h1nn : 0 ≤ √(2 / Real.pi) := Real.sqrt_nonneg _
      nlinarith
    have hprod1nn : 0 ≤ √(2 / Real.pi) * (√((3 : ℝ) ^ 2 + 2) - 3) :=
      mul_nonneg (Real.sqrt_nonneg _) h2nonneg
    nlinarith [Real.exp_pos (-((3 : ℝ) ^ 2) / 2)]
  have hres := gaussian_confidence_gt_of_komatu_lt hv hX (K := 3) (ε := 3 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hnum
  have h997 : (1 : ℝ) - 3 / 1000 = 997 / 1000 := by norm_num
  rwa [h997] at hres

/-- **Multi-satellite false-rejection union bound** (Eqs. (22)–(23)): the probability that at least
one of `κ` satellites fails its authentication check is at most the sum of the per-satellite
false-rejection probabilities. -/
theorem prob_position_not_authenticated_le_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : ℕ} (τE6 τE6Hat : Fin κ → Ω → ℝ) (γAuth : ℝ) :
    P {ω | positionAuthProduct (fun k => τE6 k ω) (fun k => τE6Hat k ω) γAuth = 0} ≤
      ∑ k : Fin κ, P {ω | γAuth < |τE6 k ω - τE6Hat k ω|} := by
  have hset : {ω | positionAuthProduct (fun k => τE6 k ω) (fun k => τE6Hat k ω) γAuth = 0} =
      ⋃ k : Fin κ, {ω | γAuth < |τE6 k ω - τE6Hat k ω|} := by
    ext ω
    simp [positionAuthProduct_eq_zero_iff]
  rw [hset]
  exact measure_iUnion_fintype_le P _

attribute [nolint defsWithUnderscore]
  authThreshold measAuthIndicator paperAnnexAGenAuthVariance paperEq25AuthVariance
  positionAuthProduct repairedAuthVariance repairedAuthVarianceNNReal
  residualCoeffs residualRV sevenGaussianMeasure

end Papers.arxiv_2204_14026
