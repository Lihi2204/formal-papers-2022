module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09350.LogFractionalConcavity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bivariate Ratio-Coupled Logarithmic-Fractional Calculus and Box Supermodularity

Difference-of-logarithms decomposition, exact horizontal and mixed partial derivatives, exact
square-root threshold characterization of mixed-partial nonnegativity, vertical derivative
monotonicity, and rectangular-box increasing differences for the interference-coupled NOMA CE
utility `logRatioDivSubExp`, supporting Theorem 2 and Appendix B (`arXiv:2204.09350v1`).

## Main declarations

* `Papers.arxiv_2204_09350.logRatioDivSubExp`,
  `Papers.arxiv_2204_09350.log_one_add_mul_div_eq`,
  `Papers.arxiv_2204_09350.logRatioDivSubExp_eq`: interference-coupled utility
  $\log_2(1 + a y / (1 + a x)) / (y + c) - d e^{\kappa y}$ and difference-of-logarithms
  decomposition.
* `Papers.arxiv_2204_09350.hasDerivAt_logRatioDivSubExp_left`,
  `Papers.arxiv_2204_09350.hasDerivAt_mixed_logRatioDivSubExp`,
  `Papers.arxiv_2204_09350.mixedDeriv_logRatioDivSubExp_nonneg_iff`: exact horizontal and mixed
  partial derivatives and exact `iff` threshold $\sqrt{c (a x + 1) / a} \le y$.
* `Papers.arxiv_2204_09350.monotoneOn_partialX_logRatioDivSubExp_iff`,
  `Papers.arxiv_2204_09350.monotoneOn_partialX_logRatioDivSubExp_Icc_iff`,
  `Papers.arxiv_2204_09350.increasingDifferences_logRatioDivSubExp`: vertical monotonicity of
  $\partial_x g(x, y)$ and rectangular-box increasing differences on
  $[x_1, x_2] \times [a_2, \infty)$.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-A Theorem 2 & Appendix B (`ll. 513, 560–571`, `ll. 1128–1158`, eqs. (25), (27),
    (41)–(43)): `logRatioDivSubExp`, `hasDerivAt_logRatioDivSubExp_left`,
    `hasDerivAt_mixed_logRatioDivSubExp`, `mixedDeriv_logRatioDivSubExp_nonneg_iff`,
    `increasingDifferences_logRatioDivSubExp`.
  * Section III-B (`ll. 659–666`, `equPT3`): `log_one_add_mul_div_eq`.

## Formalization Notes

* **Appendix B eq. (42) (`l. 1144`)**: `hasDerivAt_mixed_logRatioDivSubExp` shows the numerator
  factor $a y^2 - c (a x + 1)$ enters linearly rather than squared, so nonnegativity holds iff
  $\sqrt{c (a x + 1) / a} \le y$ (`mixedDeriv_logRatioDivSubExp_nonneg_iff`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09350

private lemma hasDerivAt_linear_aux (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma hasDerivAt_log_linear_aux {a b x : ℝ} (h : a * x + b ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (a * t + b)) (a / (a * x + b)) x := by
  simpa [div_eq_mul_inv] using (hasDerivAt_linear_aux a b x).log h

section BivariateLogRatio

/-- Two-variable ratio-coupled logarithmic-fractional utility penalized by an exponential term,
`log (1 + a * y / (1 + a * x)) / (log 2 * (y + c)) - d * exp (κ * y)`. -/
noncomputable def logRatioDivSubExp (a c d κ x y : ℝ) : ℝ :=
  Real.log (1 + a * y / (1 + a * x)) / (Real.log 2 * (y + c)) - d * Real.exp (κ * y)

/-- Definitional equation for `Papers.arxiv_2204_09350.logRatioDivSubExp`. -/
theorem logRatioDivSubExp_def (a c d κ x y : ℝ) :
    logRatioDivSubExp a c d κ x y =
      Real.log (1 + a * y / (1 + a * x)) / (Real.log 2 * (y + c)) - d * Real.exp (κ * y) :=
  rfl

@[simp, grind =]
theorem logRatioDivSubExp_apply (a c d κ x y : ℝ) :
    logRatioDivSubExp a c d κ x y =
      Real.log (1 + a * y / (1 + a * x)) / (Real.log 2 * (y + c)) - d * Real.exp (κ * y) :=
  rfl

private lemma log_one_add_mul_div_eq_of_pos {a x y : ℝ}
    (ha1 : 0 < 1 + a * x) (ha2 : 0 < 1 + a * x + a * y) :
    Real.log (1 + a * y / (1 + a * x)) =
      Real.log (1 + a * x + a * y) - Real.log (1 + a * x) := by
  have h1 : 1 + a * x ≠ 0 := ha1.ne'
  rw [show 1 + a * y / (1 + a * x) = (1 + a * x + a * y) / (1 + a * x) by field_simp,
    Real.log_div ha2.ne' h1]

/-- Difference-of-logarithms identity
`log (1 + a * y / (1 + a * x)) = log (1 + a * x + a * y) - log (1 + a * x)` for `a ≥ 0`,
`x ≥ 0`, and `y ≥ 0`. -/
theorem log_one_add_mul_div_eq {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + a * y / (1 + a * x)) =
      Real.log (1 + a * x + a * y) - Real.log (1 + a * x) :=
  log_one_add_mul_div_eq_of_pos (by positivity) (by positivity)

/-- Algebraic decomposition for `logRatioDivSubExp` on `a ≥ 0`, `x ≥ 0`, `y ≥ 0`. -/
theorem logRatioDivSubExp_eq {a : ℝ} (c d κ : ℝ) {x y : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logRatioDivSubExp a c d κ x y =
      (Real.log (1 + a * x + a * y) - Real.log (1 + a * x)) / (Real.log 2 * (y + c)) -
        d * Real.exp (κ * y) := by
  rw [logRatioDivSubExp_apply, log_one_add_mul_div_eq ha hx hy]

private lemma hasDerivAt_logRatioDivSubExp_left_of_pos {a c d κ x y : ℝ}
    (ha1 : 0 < 1 + a * x) (ha2 : 0 < 1 + a * x + a * y) (hc1 : y + c ≠ 0) :
    HasDerivAt (fun x' ↦ logRatioDivSubExp a c d κ x' y)
      (-(a ^ 2 * y) / (Real.log 2 * (y + c) * (a * x + 1) * (a * y + a * x + 1))) x := by
  let g : ℝ → ℝ := fun x' ↦
    (Real.log (1 + a * x' + a * y) - Real.log (1 + a * x')) / (Real.log 2 * (y + c)) -
      d * Real.exp (κ * y)
  have hU_open : IsOpen {x' : ℝ | 0 < 1 + a * x' ∧ 0 < 1 + a * x' + a * y} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop)).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop))
  have hev : (fun x' ↦ logRatioDivSubExp a c d κ x' y) =ᶠ[nhds x] g := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨ha1, ha2⟩) fun x' hx' ↦ ?_
    simp only [g, logRatioDivSubExp_apply, log_one_add_mul_div_eq_of_pos hx'.1 hx'.2]
  have hlog1 : HasDerivAt (fun x' : ℝ ↦ Real.log (1 + a * x' + a * y))
      (a / (a * y + a * x + 1)) x := by
    have h := hasDerivAt_log_linear_aux (by linarith : a * x + (1 + a * y) ≠ 0)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by congr 1; ring)).congr_deriv
      (by congr 1; ring)
  have hlog2 : HasDerivAt (fun x' : ℝ ↦ Real.log (1 + a * x')) (a / (a * x + 1)) x := by
    have h := hasDerivAt_log_linear_aux (by linarith : a * x + 1 ≠ 0)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by congr 1; ring)).congr_deriv
      (by congr 1)
  have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hden : Real.log 2 * (y + c) ≠ 0 := mul_ne_zero hlog2ne hc1
  refine ((((hlog1.sub hlog2).div (hasDerivAt_const x (Real.log 2 * (y + c))) hden).sub_const
    (d * Real.exp (κ * y))).congr_deriv ?_).congr_of_eventuallyEq hev
  have h1 : 1 + a * x ≠ 0 := ha1.ne'
  have h2 : 1 + a * x + a * y ≠ 0 := ha2.ne'
  rw [show a * y + a * x + 1 = 1 + a * x + a * y by ring,
    show a * x + 1 = 1 + a * x by ring]
  field_simp
  ring

/-- Exact horizontal partial derivative `∂g / ∂x (x, y)` of `logRatioDivSubExp` for `a > 0`,
`c > 0`, `x ≥ 0`, and `y ≥ 0`. -/
theorem hasDerivAt_logRatioDivSubExp_left {a c : ℝ} (d κ : ℝ) {x y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (fun x' ↦ logRatioDivSubExp a c d κ x' y)
      (-(a ^ 2 * y) / (Real.log 2 * (y + c) * (a * x + 1) * (a * y + a * x + 1))) x :=
  hasDerivAt_logRatioDivSubExp_left_of_pos (by positivity) (by positivity) (by positivity)

/-- Exact mixed partial derivative `∂²g / ∂y∂x (x, y)` of `logRatioDivSubExp` for `a > 0`,
`c > 0`, `x ≥ 0`, and `y ≥ 0`:
`a ^ 2 * (a * y ^ 2 - c * (a * x + 1)) /
  (Real.log 2 * (y + c) ^ 2 * (a * x + 1) * (a * y + a * x + 1) ^ 2)`. -/
theorem hasDerivAt_mixed_logRatioDivSubExp {a c : ℝ} (d κ : ℝ) {x y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x)
      (a ^ 2 * (a * y ^ 2 - c * (a * x + 1)) /
        (Real.log 2 * (y + c) ^ 2 * (a * x + 1) * (a * y + a * x + 1) ^ 2)) y := by
  let h : ℝ → ℝ := fun y' ↦
    -(a ^ 2 * y') / (Real.log 2 * (y' + c) * (a * x + 1) * (a * y' + a * x + 1))
  have hV_open : IsOpen {y' : ℝ | 0 < y' + c ∧ 0 < 1 + a * x + a * y'} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop)).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop))
  have hev : (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x) =ᶠ[nhds y] h := by
    refine Filter.eventuallyEq_of_mem (hV_open.mem_nhds ⟨by positivity, by positivity⟩)
      fun y' hy' ↦ (hasDerivAt_logRatioDivSubExp_left_of_pos (by positivity) hy'.2 hy'.1.ne').deriv
  have hN : HasDerivAt (fun y' : ℝ ↦ -(a ^ 2 * y')) (-a ^ 2) y := by
    simpa using hasDerivAt_linear_aux (-a ^ 2) 0 y
  have hD : HasDerivAt (fun y' : ℝ ↦ Real.log 2 * (y' + c) * (a * x + 1) * (a * y' + a * x + 1))
      (Real.log 2 * (a * x + 1) * ((a * y + a * x + 1) + (y + c) * a)) y := by
    have h1 := hasDerivAt_linear_aux 1 c y
    have h2 : HasDerivAt (fun y' : ℝ ↦ a * y' + a * x + 1) a y := by
      simpa [add_assoc] using hasDerivAt_linear_aux a (a * x + 1) y
    have hprod := (h1.mul h2).const_mul (Real.log 2 * (a * x + 1))
    exact (hprod.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD_ne : Real.log 2 * (y + c) * (a * x + 1) * (a * y + a * x + 1) ≠ 0 := by positivity
  refine ((hN.div hD hD_ne).congr_deriv ?_).congr_of_eventuallyEq hev
  have h1 : y + c ≠ 0 := by positivity
  have h2 : a * x + 1 ≠ 0 := by positivity
  have h3 : a * y + a * x + 1 ≠ 0 := by positivity
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp
  ring

/-- Exact sign characterization of the mixed partial derivative of `logRatioDivSubExp`:
for `a > 0`, `c > 0`, `x ≥ 0`, `y ≥ 0`, `∂²g / ∂y∂x (x, y) ≥ 0` if and only if
`y ≥ √(c * (a * x + 1) / a)`. -/
theorem mixedDeriv_logRatioDivSubExp_nonneg_iff {a c : ℝ} (d κ : ℝ) {x y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ deriv (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x) y ↔
      Real.sqrt (c * (a * x + 1) / a) ≤ y := by
  rw [(hasDerivAt_mixed_logRatioDivSubExp d κ ha hc hx hy).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < Real.log 2 * (y + c) ^ 2 * (a * x + 1) * (a * y + a * x + 1) ^ 2 := by
    positivity
  rw [le_div_iff₀ hden, zero_mul, mul_nonneg_iff_of_pos_left (sq_pos_of_pos ha), sub_nonneg,
    ← div_le_iff₀' ha]
  refine ⟨fun h ↦ by simpa [Real.sqrt_sq hy] using Real.sqrt_le_sqrt h, fun h ↦ ?_⟩
  calc c * (a * x + 1) / a = (Real.sqrt (c * (a * x + 1) / a)) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

private lemma mixedDeriv_logRatioDivSubExp_neg_of_lt {a c : ℝ} (d κ : ℝ) {x y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hlt : y < Real.sqrt (c * (a * x + 1) / a)) :
    deriv (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x) y < 0 := by
  rw [(hasDerivAt_mixed_logRatioDivSubExp d κ ha hc hx hy).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < Real.log 2 * (y + c) ^ 2 * (a * x + 1) * (a * y + a * x + 1) ^ 2 := by
    positivity
  have hsq : y ^ 2 < c * (a * x + 1) / a := by
    calc y ^ 2 < (Real.sqrt (c * (a * x + 1) / a)) ^ 2 := pow_lt_pow_left₀ hlt hy two_ne_zero
      _ = c * (a * x + 1) / a := Real.sq_sqrt (by positivity)
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_pos ha) (sub_neg.mpr ((lt_div_iff₀' ha).mp hsq))) hden

private lemma hasDerivWithinAt_partialX_Ici {a c : ℝ} (d κ : ℝ) {x b : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hb : 0 ≤ b) (s : Set ℝ)
    (hs : s ⊆ Set.Ici b) :
    ∀ y ∈ s, HasDerivWithinAt (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x)
      (deriv (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x) y) s y := by
  intro y hy
  have hd := hasDerivAt_mixed_logRatioDivSubExp d κ ha hc hx (hb.trans (hs hy))
  exact hd.deriv ▸ hd.hasDerivWithinAt

/-- Threshold criterion for vertical monotonicity of `y ↦ ∂_x g(x, y)`: for `a > 0`, `c > 0`,
`x ≥ 0`, and `b ≥ 0`, `y ↦ ∂_x g(x, y)` is monotone nondecreasing on `Set.Ici b` if and only if
`√(c * (a * x + 1) / a) ≤ b`. -/
theorem monotoneOn_partialX_logRatioDivSubExp_iff {a c : ℝ} (d κ : ℝ) {x b : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    MonotoneOn (fun y ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y) x) (Set.Ici b) ↔
      Real.sqrt (c * (a * x + 1) / a) ≤ b := by
  let φ : ℝ → ℝ := fun y ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y) x
  constructor
  · intro hmono
    by_contra! hlt
    let r := Real.sqrt (c * (a * x + 1) / a)
    let y₂ := (b + r) / 2
    have hb2 : b < y₂ := by dsimp only [y₂, r] at *; linarith
    have hy2r : y₂ < r := by dsimp only [y₂, r] at *; linarith
    have hderiv := hasDerivWithinAt_partialX_Ici d κ ha hc hx hb (interior (Set.Icc b y₂))
      (interior_subset.trans Icc_subset_Ici_self)
    have hcont : ContinuousOn φ (Set.Icc b y₂) := fun y hy ↦
      (hasDerivAt_mixed_logRatioDivSubExp d κ ha hc hx
        (hb.trans hy.1)).continuousAt.continuousWithinAt
    have hneg : ∀ y ∈ interior (Set.Icc b y₂), deriv φ y < 0 := by
      intro y hy
      rw [interior_Icc] at hy
      exact mixedDeriv_logRatioDivSubExp_neg_of_lt d κ ha hc hx (hb.trans hy.1.le)
        (hy.2.trans hy2r)
    have hlt_val := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc b y₂) hcont hderiv hneg
      ⟨le_rfl, hb2.le⟩ ⟨hb2.le, le_rfl⟩ hb2
    have hle_val := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb2.le) hb2.le
    linarith
  · intro hle
    have hderiv := hasDerivWithinAt_partialX_Ici d κ ha hc hx hb (interior (Set.Ici b))
      interior_subset
    have hcont : ContinuousOn φ (Set.Ici b) := fun y hy ↦
      (hasDerivAt_mixed_logRatioDivSubExp d κ ha hc hx
        (hb.trans hy)).continuousAt.continuousWithinAt
    have hnonneg : ∀ y ∈ interior (Set.Ici b), 0 ≤ deriv φ y := by
      intro y hy
      rw [interior_Ici] at hy
      exact (mixedDeriv_logRatioDivSubExp_nonneg_iff d κ ha hc hx (hb.trans hy.le)).mpr
        (hle.trans hy.le)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b) hcont hderiv hnonneg

/-- Strict failure of vertical monotonicity of `y ↦ ∂_x g(x, y)` on `Set.Ici y` whenever
`0 ≤ y < √(c * (a * x + 1) / a)`. -/
theorem not_monotoneOn_partialX_logRatioDivSubExp_of_lt {a c : ℝ} (d κ : ℝ) {x y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hlt : y < Real.sqrt (c * (a * x + 1) / a)) :
    ¬ MonotoneOn (fun y' ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y') x) (Set.Ici y) :=
  (monotoneOn_partialX_logRatioDivSubExp_iff d κ ha hc hx hy).not.mpr (not_le.mpr hlt)

/-- Rectangular box vertical-monotonicity criterion: for `0 ≤ x₁ ≤ x₂` and `0 ≤ a₂`, the map
`y ↦ ∂_x g(x, y)` is monotone nondecreasing on `Set.Ici a₂` for every `x ∈ Set.Icc x₁ x₂` if
and only if `√(c * (a * x₂ + 1) / a) ≤ a₂`. -/
theorem monotoneOn_partialX_logRatioDivSubExp_Icc_iff {a c : ℝ} (d κ : ℝ)
    {x₁ x₂ a₂ : ℝ} (ha : 0 < a) (hc : 0 < c) (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (ha₂ : 0 ≤ a₂) :
    (∀ x ∈ Set.Icc x₁ x₂,
      MonotoneOn (fun y ↦ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y) x) (Set.Ici a₂)) ↔
      Real.sqrt (c * (a * x₂ + 1) / a) ≤ a₂ := by
  constructor
  · intro h
    exact (monotoneOn_partialX_logRatioDivSubExp_iff d κ ha hc (hx₁.trans hx₁₂) ha₂).mp
      (h x₂ ⟨hx₁₂, le_rfl⟩)
  · intro ha₂_ge x hx
    rw [mem_Icc] at hx
    have hle_sqrt : Real.sqrt (c * (a * x + 1) / a) ≤ Real.sqrt (c * (a * x₂ + 1) / a) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith [hx.2]) hc.le) ha.le)
    exact (monotoneOn_partialX_logRatioDivSubExp_iff d κ ha hc (hx₁.trans hx.1) ha₂).mpr
      (hle_sqrt.trans ha₂_ge)

/-- Rectangular box increasing-differences (supermodularity) inequality for `logRatioDivSubExp`:
if `0 ≤ x₁ ≤ x₂`, `√(c * (a * x₂ + 1) / a) ≤ a₂`, and `a₂ ≤ y₁ ≤ y₂`, then
`g(x₁, y₁) + g(x₂, y₂) ≥ g(x₁, y₂) + g(x₂, y₁)`. -/
theorem increasingDifferences_logRatioDivSubExp {a c : ℝ} (d κ : ℝ)
    {x₁ x₂ a₂ y₁ y₂ : ℝ} (ha : 0 < a) (hc : 0 < c) (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (ha₂ : Real.sqrt (c * (a * x₂ + 1) / a) ≤ a₂) (hy₁ : a₂ ≤ y₁) (hy₁₂ : y₁ ≤ y₂) :
    logRatioDivSubExp a c d κ x₁ y₁ + logRatioDivSubExp a c d κ x₂ y₂ ≥
      logRatioDivSubExp a c d κ x₁ y₂ + logRatioDivSubExp a c d κ x₂ y₁ := by
  have ha₂_nonneg : 0 ≤ a₂ := (Real.sqrt_nonneg _).trans ha₂
  have hy₁_nonneg : 0 ≤ y₁ := ha₂_nonneg.trans hy₁
  have hy₂_nonneg : 0 ≤ y₂ := hy₁_nonneg.trans hy₁₂
  let h : ℝ → ℝ := fun x ↦ logRatioDivSubExp a c d κ x y₂ - logRatioDivSubExp a c d κ x y₁
  have hderiv : ∀ x ∈ interior (Set.Icc x₁ x₂),
      HasDerivWithinAt h
        (deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₂) x -
          deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₁) x)
        (interior (Set.Icc x₁ x₂)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hd2 := hasDerivAt_logRatioDivSubExp_left d κ ha hc (hx₁.trans hx.1.le) hy₂_nonneg
    have hd1 := hasDerivAt_logRatioDivSubExp_left d κ ha hc (hx₁.trans hx.1.le) hy₁_nonneg
    rw [hd2.deriv, hd1.deriv]
    exact (hd2.sub hd1).hasDerivWithinAt
  have hcont : ContinuousOn h (Set.Icc x₁ x₂) := fun x hx ↦
    ((hasDerivAt_logRatioDivSubExp_left d κ ha hc (hx₁.trans hx.1)
        hy₂_nonneg).continuousAt.sub
      (hasDerivAt_logRatioDivSubExp_left d κ ha hc (hx₁.trans hx.1)
        hy₁_nonneg).continuousAt).continuousWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc x₁ x₂),
      0 ≤ deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₂) x -
        deriv (fun x' ↦ logRatioDivSubExp a c d κ x' y₁) x := by
    intro x hx
    have hmono := (monotoneOn_partialX_logRatioDivSubExp_Icc_iff d κ ha hc hx₁ hx₁₂
      ha₂_nonneg).mpr ha₂ x (interior_subset hx)
    exact sub_nonneg.mpr (hmono (mem_Ici.mpr hy₁) (mem_Ici.mpr (hy₁.trans hy₁₂)) hy₁₂)
  linarith [monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₁ x₂) hcont hderiv hnonneg
    ⟨le_rfl, hx₁₂⟩ ⟨hx₁₂, le_rfl⟩ hx₁₂]

end BivariateLogRatio

end Papers.arxiv_2204_09350

end
