module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_08621.InnerSolverError
public import Papers.arxiv_2204_08621.ProximalFormulations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Formalization Notes: Counterexamples and Sharpness Witnesses

Compiling counterexamples under standard Lean axioms documenting the four formalization notes on
`main_arxiv.tex` (`arXiv:2204.08621v1`) for Baker et al.,
*Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs*.

## Main declarations

- **Note 1 (`Proposition 3.1`, `main_arxiv.tex:1139` & `Appendix C`, `main_arxiv.tex:1604`,
  boundary uniqueness at `s = -1 / λ₁`)**: `boundaryNonuniquePotential`,
  `boundaryNonuniquePotential_def`, `contDiff_boundaryNonuniquePotential`,
  `tendsto_boundaryNonuniquePotential_cocompact`, `bddBelow_boundaryNonuniquePotential`,
  `deriv2_boundaryNonuniquePotential_ge`, `deriv2_boundaryNonuniquePotential_zero`,
  `not_convexOn_boundaryNonuniquePotential`, and
  `counterexample_boundary_uniqueness_at_neg_inv_lambda`.
- **Note 2 (`Section 3.2`, `main_arxiv.tex:971–978`, inner-solver error bounds)**:
  `counterexample_inner_error_missing_step_size` and `counterexample_inner_error_product_index`.
- **Note 3 (`Section 2.4`, `main_arxiv.tex:820,858` & `Appendices A–B`,
  `main_arxiv.tex:1512,1518,1587`, BDF sign/functional and DOPRI5 printed weights)**:
  `literalPrintedBdf4Obj`, `literalPrintedBdf4Obj_def`, `counterexample_bdf1_negative_sign`,
  `counterexample_bdf4_literal_functional_mismatch`, and
  `counterexample_dopri5_printed_weights_sum_ne_one`.
- **Note 4 (`Appendix C`, `main_arxiv.tex:1620–1634`, square-summable increments and vanishing
  gradients without isolation or Kurdyka–Łojasiewicz hypothesis)**:
  `counterexample_appendixC_square_summable_increments_diverges`.

## Formalization Notes

1. **Boundary uniqueness in Proposition 3.1 (`main_arxiv.tex:1139`) and Appendix C
   (`main_arxiv.tex:1604`, `arXiv:2204.08621v1`)**: For a non-convex `C^2` coercive potential `F`
   bounded below whose Hessian has smallest eigenvalue `λ₁ < 0`, the source states uniqueness of
   the proximal backward Euler update `h_{k+1}` under the non-strict inequality `s ≤ -1 / λ₁`. At
   the boundary `s = -1 / λ₁`, `G(z)` is convex but need not be strictly convex, and
   `boundaryNonuniquePotential` admits multiple global minimizers (`z₁ = 0` and `z₂ = 1`) at
   `s = 1 = -1 / (-1)` (`counterexample_boundary_uniqueness_at_neg_inv_lambda`).
2. **Inner-solver error propagation in Section 3.2 (`main_arxiv.tex:971–978`,
   `arXiv:2204.08621v1`)**:
   - Line 971 omits the step-size factor `s > 0` (and `|·|` on `ε_k`), which fails whenever `s > 1`
     (`counterexample_inner_error_missing_step_size`).
   - Lines 976–978 replace the running product `∏_{i=j}^{k-1} C_i^{-1}` with the constant factor
     `∏_{i=j}^{k-1} C_k^{-1}` (`counterexample_inner_error_product_index`).
3. **Sign, functional, and tableau formulas (`main_arxiv.tex:820,858,1512,1518,1587`,
   `arXiv:2204.08621v1`)**:
   - Section 2.4 (`main_arxiv.tex:820`) writes `-f(h_{k+1})` on the right-hand side of the BDF
     scheme (`counterexample_bdf1_negative_sign`).
   - Section 2.4 (`main_arxiv.tex:858`) prints `‖z - h_{k-2}‖^2` instead of `‖z - h_{k-3}‖^2` in
     the fourth quadratic penalty term of the proximal `BDF4` objective, and Appendix B
     (`main_arxiv.tex:1587`) prints the `BDF3` objective inside the `BDF4` derivative
     (`counterexample_bdf4_literal_functional_mismatch`).
   - Appendix A (`main_arxiv.tex:1518`) prints the `k_4` readout weight as `500 / 192` rather than
     `125 / 192` (giving weight sum `189 / 64 ≠ 1`) and `main_arxiv.tex:1512` prints
     `-46732 / 5247` instead of `+46732 / 5247`
     (`counterexample_dopri5_printed_weights_sum_ne_one`).
4. **Asymptotic convergence in Appendix C (`main_arxiv.tex:1620–1634`, `arXiv:2204.08621v1`)**:
   The derivation at `main_arxiv.tex:1622–1626` infers convergence of the iterate sequence `{h_k}`
   from square-summable step increments `∑ ‖h_k - h_{k-1}‖^2 ≤ C` and vanishing increments
   `‖h_k - h_{k-1}‖ → 0` (together with vanishing gradients `∇F(h_k) → 0` at `main_arxiv.tex:1632`)
   for a smooth coercive bounded-below potential `F`. On `EuclideanSpace ℝ (Fin 2)` with
   `F(x) = (‖x‖^2 - 1)^2` and the harmonic-angle unit-circle sequence `h_k = (cos θ_k, sin θ_k)`,
   all of these asymptotic properties hold (the witness is not itself a proximal backward Euler
   iterate sequence, since `∇F(h_k) = 0`), yet `{h_k}` diverges
   (`counterexample_appendixC_square_summable_increments_diverges`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08621

open Filter Set Topology InnerProductSpace
open scoped RealInnerProductSpace

/-! ### Note 1: Boundary Uniqueness Counterexample at `s = -1 / λ₁` -/

section Note1BoundaryUniqueness

/-- Smooth (`C^2`), coercive, bounded-below, non-convex potential
`F(z) = max(|z| - 1, 0)^4 - (1 / 2) z^2` on `ℝ`, whose second derivative satisfies
`F''(z) ≥ -1` everywhere and `F''(0) = -1`. -/
@[nolint defsWithUnderscore]
def boundaryNonuniquePotential (z : ℝ) : ℝ :=
  (max (|z| - 1) 0) ^ 4 - (1 / 2) * z ^ 2

/-- Definitional unfolding of `boundaryNonuniquePotential`. -/
lemma boundaryNonuniquePotential_def (z : ℝ) :
    boundaryNonuniquePotential z = (max (|z| - 1) 0) ^ 4 - (1 / 2) * z ^ 2 := by rfl

private def posPartPow4 (t : ℝ) : ℝ := (max t 0) ^ 4

private lemma hasDerivAt_posPartPow4 (t : ℝ) :
    HasDerivAt posPartPow4 (4 * (max t 0) ^ 3) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posPartPow4 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp [posPartPow4, max_eq_right hx.le]
    rw [max_eq_right ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ h ∈ ({0} : Set ℝ)ᶜ,
        ‖h⁻¹ • (posPartPow4 (0 + h) - posPartPow4 0)‖ ≤ ‖h‖ ^ 3 := by
      intro h hh
      have hh0 : h ≠ 0 := by simpa using hh
      have hslope : h⁻¹ • (posPartPow4 (0 + h) - posPartPow4 0) = slope posPartPow4 0 h := by
        rw [slope_def_module, zero_add, sub_zero]
      rw [hslope, slope_def_field, posPartPow4, posPartPow4]
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, Real.norm_eq_abs, abs_div, abs_pow]
      have hmax : |max h 0| ≤ |h| := by
        rcases le_total h 0 with hle | hge
        · simp [max_eq_right hle]
        · simp [max_eq_left hge]
      calc |max h 0| ^ 4 / |h|
          ≤ |h| ^ 4 / |h| := by gcongr
        _ = |h| ^ 3 := by field_simp [abs_ne_zero.mpr hh0]
    have htend0 : Tendsto (fun h : ℝ ↦ ‖h‖ ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ ‖h‖ ^ 3) := continuous_norm.pow 3
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hbound)))
  · have hev : posPartPow4 =ᶠ[𝓝 t] fun x ↦ x ^ 4 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      simp [posPartPow4, max_eq_left hx.le]
    rw [max_eq_left ht.le]
    simpa using (hasDerivAt_pow 4 t).congr_of_eventuallyEq hev

private lemma hasDerivAt_posPartPow4_deriv (t : ℝ) :
    HasDerivAt (fun x ↦ 4 * (max x 0) ^ 3) (12 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun x ↦ 4 * (max x 0) ^ 3) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp [max_eq_right hx.le]
    rw [max_eq_right ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ h ∈ ({0} : Set ℝ)ᶜ,
        ‖slope (fun x : ℝ ↦ 4 * max x 0 ^ 3) 0 h‖ ≤ 4 * ‖h‖ ^ 2 := by
      intro h hh
      have hh0 : h ≠ 0 := by simpa using hh
      rw [slope_def_field]
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
      have hmax : |max h 0| ≤ |h| := by
        rcases le_total h 0 with hle | hge
        · simp [max_eq_right hle]
        · simp [max_eq_left hge]
      have h4 : |(4 : ℝ)| = 4 := by norm_num
      rw [h4]
      calc 4 * |max h 0| ^ 3 / |h|
          ≤ 4 * |h| ^ 3 / |h| := by gcongr
        _ = 4 * |h| ^ 2 := by field_simp [abs_ne_zero.mpr hh0]
    have hbound' : ∀ h ∈ ({0} : Set ℝ)ᶜ,
        ‖h⁻¹ • (4 * max (0 + h) 0 ^ 3 - 4 * max (0 : ℝ) 0 ^ 3)‖ ≤ 4 * ‖h‖ ^ 2 :=
      fun h hh ↦ by simpa [slope_def_module] using hbound h hh
    have htend0 : Tendsto (fun h : ℝ ↦ 4 * ‖h‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ 4 * ‖h‖ ^ 2) :=
        continuous_const.mul (continuous_norm.pow 2)
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hbound')))
  · have hev : (fun x ↦ 4 * (max x 0) ^ 3) =ᶠ[𝓝 t] fun x ↦ 4 * x ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      simp [max_eq_left hx.le]
    rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * t ^ 2)) t :=
      (hasDerivAt_pow 3 t).const_mul 4
    have h12 : 4 * (3 * t ^ 2) = 12 * t ^ 2 := by ring
    rw [h12] at hd
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posPartPow4 : ContDiff ℝ (1 + 1) posPartPow4 := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartPow4 t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  have hderiv1 : deriv posPartPow4 = fun t : ℝ ↦ 4 * (max t 0) ^ 3 :=
    funext fun t ↦ (hasDerivAt_posPartPow4 t).deriv
  rw [hderiv1, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartPow4_deriv t).differentiableAt, ?_⟩
  have hderiv2 : deriv (fun t : ℝ ↦ 4 * (max t 0) ^ 3) = fun t : ℝ ↦ 12 * (max t 0) ^ 2 :=
    funext fun t ↦ (hasDerivAt_posPartPow4_deriv t).deriv
  rw [hderiv2]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)

private lemma boundaryNonuniquePotential_eq_sum (z : ℝ) :
    boundaryNonuniquePotential z =
      posPartPow4 (z - 1) + posPartPow4 (-z - 1) - (1 / 2) * z ^ 2 := by
  simp only [boundaryNonuniquePotential, posPartPow4]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    have hneg : max (-z - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hneg]
    ring
  · rw [abs_of_nonpos hz]
    have hpos : max (z - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hpos]
    ring

/-- `boundaryNonuniquePotential` is `C^2` smooth on `ℝ`. -/
theorem contDiff_boundaryNonuniquePotential : ContDiff ℝ 2 boundaryNonuniquePotential := by
  rw [show boundaryNonuniquePotential =
      fun z ↦ posPartPow4 (z - 1) + posPartPow4 (-z - 1) - (1 / 2) * z ^ 2
    from funext boundaryNonuniquePotential_eq_sum]
  have h1 : ContDiff ℝ 2 (fun z : ℝ ↦ posPartPow4 (z - 1)) :=
    contDiff_posPartPow4.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun z : ℝ ↦ posPartPow4 (-z - 1)) :=
    contDiff_posPartPow4.comp (contDiff_id.neg.sub contDiff_const)
  have h3 : ContDiff ℝ 2 (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  exact (h1.add h2).sub h3

private lemma hasDerivAt_boundaryNonuniquePotential (z : ℝ) :
    HasDerivAt boundaryNonuniquePotential
      (4 * (max (z - 1) 0) ^ 3 - 4 * (max (-z - 1) 0) ^ 3 - z) z := by
  rw [show boundaryNonuniquePotential =
      fun x ↦ posPartPow4 (x - 1) + posPartPow4 (-x - 1) - (1 / 2) * x ^ 2
    from funext boundaryNonuniquePotential_eq_sum]
  have hg1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 z := by
    simpa using (hasDerivAt_id z).sub_const 1
  have hg2 : HasDerivAt (fun x : ℝ ↦ -x - 1) (-1) z := by
    simpa using (hasDerivAt_id z).neg.sub_const 1
  have hd1 := (hasDerivAt_posPartPow4 (z - 1)).comp z hg1
  change HasDerivAt (fun x : ℝ ↦ posPartPow4 (x - 1)) (4 * (max (z - 1) 0) ^ 3 * 1) z at hd1
  have hd2 := (hasDerivAt_posPartPow4 (-z - 1)).comp z hg2
  change HasDerivAt (fun x : ℝ ↦ posPartPow4 (-x - 1))
    (4 * (max (-z - 1) 0) ^ 3 * (-1)) z at hd2
  have hd3 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * (2 * z)) z := by
    convert (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ) using 1
    norm_num
  have hsum : HasDerivAt
      (fun x : ℝ ↦ posPartPow4 (x - 1) + posPartPow4 (-x - 1) - (1 / 2) * x ^ 2)
      (4 * (max (z - 1) 0) ^ 3 * 1 + 4 * (max (-z - 1) 0) ^ 3 * (-1) -
        (1 / 2 : ℝ) * (2 * z)) z :=
    (hd1.add hd2).sub hd3
  convert hsum using 1
  ring

private lemma deriv2_boundaryNonuniquePotential_eq (z : ℝ) :
    deriv (deriv boundaryNonuniquePotential) z =
      12 * (max (z - 1) 0) ^ 2 + 12 * (max (-z - 1) 0) ^ 2 - 1 := by
  have hderiv1 : deriv boundaryNonuniquePotential =
      fun x ↦ 4 * (max (x - 1) 0) ^ 3 - 4 * (max (-x - 1) 0) ^ 3 - x :=
    funext fun x ↦ (hasDerivAt_boundaryNonuniquePotential x).deriv
  rw [hderiv1]
  have hg1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 z := by
    simpa using (hasDerivAt_id z).sub_const 1
  have hg2 : HasDerivAt (fun x : ℝ ↦ -x - 1) (-1) z := by
    simpa using (hasDerivAt_id z).neg.sub_const 1
  have hd1 := (hasDerivAt_posPartPow4_deriv (z - 1)).comp z hg1
  change HasDerivAt (fun x : ℝ ↦ 4 * (max (x - 1) 0) ^ 3)
    (12 * (max (z - 1) 0) ^ 2 * 1) z at hd1
  have hd2 := (hasDerivAt_posPartPow4_deriv (-z - 1)).comp z hg2
  change HasDerivAt (fun x : ℝ ↦ 4 * (max (-x - 1) 0) ^ 3)
    (12 * (max (-z - 1) 0) ^ 2 * (-1)) z at hd2
  have hsum : HasDerivAt (fun x : ℝ ↦ 4 * (max (x - 1) 0) ^ 3 - 4 * (max (-x - 1) 0) ^ 3 - x)
      (12 * (max (z - 1) 0) ^ 2 * 1 - 12 * (max (-z - 1) 0) ^ 2 * (-1) - 1) z :=
    (hd1.sub hd2).sub (hasDerivAt_id z)
  have hd : HasDerivAt (fun x : ℝ ↦ 4 * (max (x - 1) 0) ^ 3 - 4 * (max (-x - 1) 0) ^ 3 - x)
      (12 * (max (z - 1) 0) ^ 2 + 12 * (max (-z - 1) 0) ^ 2 - 1) z := by
    convert hsum using 1
    ring
  exact hd.deriv

/-- The second derivative of `boundaryNonuniquePotential` satisfies `-1 ≤ F''(z)` for all `z`. -/
theorem deriv2_boundaryNonuniquePotential_ge (z : ℝ) :
    -1 ≤ deriv (deriv boundaryNonuniquePotential) z := by
  rw [deriv2_boundaryNonuniquePotential_eq]
  linarith [sq_nonneg (max (z - 1) 0), sq_nonneg (max (-z - 1) 0)]

/-- At `z = 0`, the second derivative of `boundaryNonuniquePotential` attains `F''(0) = -1`. -/
theorem deriv2_boundaryNonuniquePotential_zero :
    deriv (deriv boundaryNonuniquePotential) 0 = -1 := by
  rw [deriv2_boundaryNonuniquePotential_eq]
  norm_num

/-- Coercivity of `boundaryNonuniquePotential`: `F(z) → +∞` as `|z| → ∞`. -/
theorem tendsto_boundaryNonuniquePotential_cocompact :
    Filter.Tendsto boundaryNonuniquePotential (Filter.cocompact ℝ) Filter.atTop := by
  have hnorm : Tendsto (fun z : ℝ ↦ |z|) (Filter.cocompact ℝ) Filter.atTop := by
    simp only [← Real.norm_eq_abs]
    exact tendsto_norm_cocompact_atTop
  have hsq : Tendsto (fun z : ℝ ↦ |z| ^ 2) (Filter.cocompact ℝ) Filter.atTop :=
    (tendsto_pow_atTop (by norm_num)).comp hnorm
  have hmul : Tendsto (fun z : ℝ ↦ |z| ^ 2 * (1 / 16 : ℝ)) (Filter.cocompact ℝ) Filter.atTop :=
    hsq.atTop_mul_const (by norm_num)
  have hfac : Tendsto (fun z : ℝ ↦ |z| ^ 2 * (1 / 16 : ℝ) + (-1 / 2 : ℝ))
      (Filter.cocompact ℝ) Filter.atTop :=
    hmul.atTop_add tendsto_const_nhds
  have hpoly : Tendsto (fun z : ℝ ↦ |z| ^ 2 * (|z| ^ 2 * (1 / 16 : ℝ) + (-1 / 2 : ℝ)))
      (Filter.cocompact ℝ) Filter.atTop :=
    hsq.atTop_mul_atTop₀ hfac
  have hlow : ∀ z : ℝ, 2 ≤ |z| →
      |z| ^ 2 * (|z| ^ 2 * (1 / 16 : ℝ) + (-1 / 2 : ℝ)) ≤ boundaryNonuniquePotential z := by
    intro z hz
    have hm : |z| / 2 ≤ max (|z| - 1) 0 := (by linarith : |z| / 2 ≤ |z| - 1).trans (le_max_left _ _)
    have hp : (|z| / 2) ^ 4 ≤ (max (|z| - 1) 0) ^ 4 := by gcongr
    have hpow4 : (|z| / 2) ^ 4 = |z| ^ 4 / 16 := by ring
    have hsqz : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [boundaryNonuniquePotential_def, hsqz]
    linarith
  exact tendsto_atTop_mono' (Filter.cocompact ℝ)
    (hnorm.eventually (eventually_ge_atTop 2) |>.mono hlow) hpoly

/-- `boundaryNonuniquePotential` is bounded from below on `ℝ`. -/
theorem bddBelow_boundaryNonuniquePotential : BddBelow (Set.range boundaryNonuniquePotential) := by
  refine ⟨-2, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [boundaryNonuniquePotential_def]
  rcases le_total |z| 2 with hz | hz
  · have hsq : z ^ 2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z]
    have hnonneg : 0 ≤ (max (|z| - 1) 0) ^ 4 := by positivity
    linarith
  · have hm : |z| / 2 ≤ max (|z| - 1) 0 := (by linarith : |z| / 2 ≤ |z| - 1).trans (le_max_left _ _)
    have hp : (|z| / 2) ^ 4 ≤ (max (|z| - 1) 0) ^ 4 := by gcongr
    have habs4 : (|z| / 2) ^ 4 = z ^ 4 / 16 := by
      calc (|z| / 2) ^ 4 = ((|z| ^ 2) ^ 2) / 16 := by ring
        _ = z ^ 4 / 16 := by rw [sq_abs]; ring
    have hpoly : (1 / 2 : ℝ) * z ^ 2 ≤ z ^ 4 / 16 + 2 := by
      nlinarith [sq_nonneg (z ^ 2 - 4)]
    linarith

/-- `boundaryNonuniquePotential` is non-convex on `ℝ`
(`F(0) = 0 > -1/2 = (F(-1) + F(1)) / 2`). -/
theorem not_convexOn_boundaryNonuniquePotential :
    ¬ ConvexOn ℝ Set.univ boundaryNonuniquePotential := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hz0 : boundaryNonuniquePotential ((1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) = 0 := by
    have harg : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
    rw [harg, boundaryNonuniquePotential_def]
    norm_num
  have hzm1 : boundaryNonuniquePotential (-1) = -1 / 2 := by
    rw [boundaryNonuniquePotential_def]
    norm_num
  have hzp1 : boundaryNonuniquePotential 1 = -1 / 2 := by
    rw [boundaryNonuniquePotential_def]
    norm_num
  rw [hz0, hzm1, hzp1] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Non-uniqueness counterexample at the boundary step size `s = -1 / λ₁ = 1` (with
`λ₁ = F''(0) = -1`) and `h_k = 0`: both `z₁ = 0` and `z₂ = 1` (`z₁ ≠ z₂`) are global minimizers
of `proxBackwardEulerObj boundaryNonuniquePotential s h_k` and solve the implicit backward Euler
equation for `f = -∇F` (`main_arxiv.tex:1139,1604`, `arXiv:2204.08621v1`). -/
theorem counterexample_boundary_uniqueness_at_neg_inv_lambda : (
    let s : ℝ := -1 / (-1 : ℝ)
    let h_k : ℝ := 0
    let z₁ : ℝ := 0
    let z₂ : ℝ := 1
    s = 1 ∧ z₁ ≠ z₂ ∧
      IsProxBackwardEulerStep boundaryNonuniquePotential s h_k z₁ ∧
      IsProxBackwardEulerStep boundaryNonuniquePotential s h_k z₂ ∧
      IsBackwardEulerStep (fun x ↦ -gradient boundaryNonuniquePotential x) s h_k z₁ ∧
      IsBackwardEulerStep (fun x ↦ -gradient boundaryNonuniquePotential x) s h_k z₂) := by
  intro s h_k z₁ z₂
  have hs : s = 1 := by norm_num [s]
  have hobj : ∀ z : ℝ,
      proxBackwardEulerObj boundaryNonuniquePotential 1 0 z = (max (|z| - 1) 0) ^ 4 := by
    intro z
    simp only [proxBackwardEulerObj_def, boundaryNonuniquePotential_def, sub_zero, Real.norm_eq_abs,
      sq_abs]
    ring
  have hmin1 : IsProxBackwardEulerStep boundaryNonuniquePotential s h_k z₁ := by
    rw [hs, isProxBackwardEulerStep_iff, isMinOn_univ_iff]
    intro z
    rw [hobj 0, hobj z]
    norm_num
  have hmin2 : IsProxBackwardEulerStep boundaryNonuniquePotential s h_k z₂ := by
    rw [hs, isProxBackwardEulerStep_iff, isMinOn_univ_iff]
    intro z
    rw [hobj 1, hobj z]
    norm_num
  have hg1 :
      HasGradientAt boundaryNonuniquePotential (gradient boundaryNonuniquePotential z₁) z₁ := by
    have hgrad1 : HasGradientAt boundaryNonuniquePotential
        (4 * (max (z₁ - 1) 0) ^ 3 - 4 * (max (-z₁ - 1) 0) ^ 3 - z₁) z₁ := by
      simpa using (hasDerivAt_boundaryNonuniquePotential z₁).hasGradientAt
    rwa [hgrad1.gradient]
  have hg2 :
      HasGradientAt boundaryNonuniquePotential (gradient boundaryNonuniquePotential z₂) z₂ := by
    have hgrad2 : HasGradientAt boundaryNonuniquePotential
        (4 * (max (z₂ - 1) 0) ^ 3 - 4 * (max (-z₂ - 1) 0) ^ 3 - z₂) z₂ := by
      simpa using (hasDerivAt_boundaryNonuniquePotential z₂).hasGradientAt
    rwa [hgrad2.gradient]
  have hbe1 : IsBackwardEulerStep (fun x ↦ -gradient boundaryNonuniquePotential x) s h_k z₁ := by
    rw [hs]
    exact isBackwardEulerStep_of_isProxBackwardEulerStep one_ne_zero
      (by simpa using hg1) (hs ▸ hmin1)
  have hbe2 : IsBackwardEulerStep (fun x ↦ -gradient boundaryNonuniquePotential x) s h_k z₂ := by
    rw [hs]
    exact isBackwardEulerStep_of_isProxBackwardEulerStep one_ne_zero
      (by simpa using hg2) (hs ▸ hmin2)
  exact ⟨hs, by norm_num [z₁, z₂], hmin1, hmin2, hbe1, hbe2⟩

end Note1BoundaryUniqueness

/-! ### Note 2: Inner-Solver Error Propagation Counterexamples (`Section 3.2`) -/

section Note2InnerSolverError

/-- Counterexample for omitting the step-size factor `s` in the one-step inner-error inequality
(`main_arxiv.tex:971`, `arXiv:2204.08621v1`): for `f = 0`, `s = 2`, `y k = 2k`, `yExact k = 0`,
and `eps k = 1`, all scheme equations hold and `C_0 = 1`, yet
`|y 0 - yExact 0| + eps 0 = 1 < 2 = C_0 * |y 1 - yExact 1|`. -/
theorem counterexample_inner_error_missing_step_size : (
    let f : ℝ → ℝ := fun _ ↦ 0
    let f' : ℝ → ℝ := fun _ ↦ 0
    let s : ℝ := 2
    let y : ℕ → ℝ := fun k ↦ 2 * (k : ℝ)
    let yExact : ℕ → ℝ := fun _ ↦ 0
    let eps : ℕ → ℝ := fun _ ↦ 1
    0 < s ∧
      (∀ x, HasDerivAt f (f' x) x) ∧
      (∀ k, (y (k + 1) - y k) / s = f (y (k + 1)) + eps k) ∧
      (∀ k, (yExact (k + 1) - yExact k) / s = f (yExact (k + 1))) ∧
      |y 0 - yExact 0| + eps 0 <
        innerErrorContractFactor f' s (y 1) (yExact 1) * |y 1 - yExact 1|) := by
  intro f f' s y yExact eps
  refine ⟨by norm_num, fun x ↦ hasDerivAt_const x 0, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · simp only [y, f, eps]
    push_cast
    ring
  · simp only [yExact, f]
    norm_num
  · have hC : innerErrorContractFactor f' s (y 1) (yExact 1) = 1 := by
      rw [innerErrorContractFactor_def]
      have himg : ((fun ξ ↦ |1 - s * f' ξ|) '' Set.uIcc (y 1) (yExact 1)) = {1} := by
        ext x
        simp only [f', mul_zero, sub_zero, abs_one, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨y 1, Set.left_mem_uIcc, rfl⟩
      rw [himg, csInf_singleton]
    rw [hC]
    norm_num [y, yExact, eps]

private lemma cubicStepMap_bijective :
    Function.Bijective (fun x : ℝ ↦ (1 / 4 : ℝ) * x + 4 * x ^ 3 - 17 / 4) := by
  let g : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x + 4 * x ^ 3 - 17 / 4
  have hmono : StrictMono g := by
    intro a b hab
    dsimp only [g]
    have hdiff : g b - g a =
        (b - a) * (1 / 4 + 4 * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2)) := by
      dsimp only [g]; ring
    have hpos : 0 < 1 / 4 + 4 * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) := by positivity
    have hlt : 0 < g b - g a := by rw [hdiff]; exact mul_pos (sub_pos.mpr hab) hpos
    dsimp only [g] at hlt
    linarith
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  have htop : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ (1 / 4 : ℝ) * x - 17 / 4) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp only [g]
      have : 0 ≤ 4 * x ^ 3 := by positivity
      linarith
    · exact (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)).atTop_add
        tendsto_const_nhds
  have hbot : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono' atBot (f₁ := fun x : ℝ ↦ (1 / 4 : ℝ) * x - 17 / 4) ?_ ?_
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      dsimp only [g]
      have : 4 * x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
      linarith
    · exact (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 4)).atBot_add
        tendsto_const_nhds
  refine ⟨hmono.injective, fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := (htop.eventually (eventually_ge_atTop y)).exists
  obtain ⟨b, hb⟩ := ((hbot.eventually (eventually_le_atBot y)).and (eventually_le_atBot a)).exists
  obtain ⟨x, -, hx⟩ :=
    intermediate_value_Icc hb.2 hcont.continuousOn ⟨hb.1, ha⟩
  exact ⟨x, hx⟩

/-- Counterexample for replacing intermediate contraction factors by `C_k⁻¹` in the unrolled
inner-error sum (`main_arxiv.tex:976–978`, `arXiv:2204.08621v1`): for the smooth polynomial
`f(x) = (3/4)x - 4x^3 + 17/4` and `s = 1`, there exist globally defined sequences
`y, yExact, eps : ℕ → ℝ` satisfying both the perturbed and exact backward Euler recurrences for
all `k : ℕ`, matching initial value `y 0 = yExact 0`, and uniform positive error bounds
`0 < eps k ≤ 5 / 8` for all `k : ℕ`, with `C 0 = 1 / 4`, `C 1 = 49 / 4 < C 2`, and
`|y 2 - yExact 2| = 1 / 16`, yet both the literal printed `C_2⁻¹` sums and the shifted `C_1⁻¹`
sums (with `eps j` or with uniform tolerance `5 / 8`) are strictly smaller than `|y 2 - yExact 2|`.
-/
theorem counterexample_inner_error_product_index : (
    let f : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * x - 4 * x ^ 3 + 17 / 4
    let f' : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) - 12 * x ^ 2
    let s : ℝ := 1
    let tol : ℝ := 5 / 8
    ∃ (y yExact eps : ℕ → ℝ),
      let C : ℕ → ℝ := fun i ↦ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))
      0 < s ∧
        0 < tol ∧
        (∀ x, HasDerivAt f (f' x) x) ∧
        y 0 = yExact 0 ∧
        (∀ k : ℕ, 0 < eps k ∧ eps k ≤ tol) ∧
        (∀ k : ℕ, (y (k + 1) - y k) / s = f (y (k + 1)) + eps k) ∧
        (∀ k : ℕ, (yExact (k + 1) - yExact k) / s = f (yExact (k + 1))) ∧
        C 0 = 1 / 4 ∧
        C 1 = 49 / 4 ∧
        49 / 4 < C 2 ∧
        |y 2 - yExact 2| = 1 / 16 ∧
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 2)⁻¹) * eps j) < |y 2 - yExact 2| ∧
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 2)⁻¹) * tol) < |y 2 - yExact 2| ∧
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 1)⁻¹) * eps j) < |y 2 - yExact 2| ∧
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 1)⁻¹) * tol) < |y 2 - yExact 2|) := by
  intro f f' s tol
  let g : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x + 4 * x ^ 3 - 17 / 4
  have hg_bij : Function.Bijective g := cubicStepMap_bijective
  let gInv : ℝ → ℝ := Function.surjInv hg_bij.2
  have hg_inv : ∀ u, g (gInv u) = u := Function.surjInv_eq hg_bij.2
  have hgInv_g : ∀ x, gInv (g x) = x := fun x ↦ hg_bij.1 (hg_inv (g x))
  have hg_mono : StrictMono g := by
    intro a b hab
    have hdiff : g b - g a =
        (b - a) * (1 / 4 + 4 * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2)) := by
      dsimp only [g]; ring
    have hpos : 0 < 1 / 4 + 4 * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) := by positivity
    have hlt : 0 < g b - g a := by rw [hdiff]; exact mul_pos (sub_pos.mpr hab) hpos
    linarith
  let eps : ℕ → ℝ := fun k ↦ if k = 0 then 5 / 8 else if k = 1 then 321 / 1024 else 1 / 8
  let yExact : ℕ → ℝ := Nat.rec (-17 / 4) (fun _ prev ↦ gInv prev)
  let y : ℕ → ℝ := Nat.rec (-17 / 4) (fun k prev ↦ gInv (prev + eps k))
  let C : ℕ → ℝ := fun i ↦ innerErrorContractFactor f' s (y (i + 1)) (yExact (i + 1))
  have hderiv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have hd1 : HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * t) ((3 / 4 : ℝ) * 1) x :=
      (hasDerivAt_id x).const_mul (3 / 4)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (4 * (3 * x ^ 2)) x := by
      simpa using ((hasDerivAt_pow 3 x).const_mul (4 : ℝ))
    convert (hd1.sub hd2).add_const (17 / 4 : ℝ) using 1
    simp only [f']
    ring
  have heps_bnd : ∀ k : ℕ, 0 < eps k ∧ eps k ≤ tol := by
    intro k
    dsimp only [eps, tol]
    split_ifs <;> norm_num
  have hy_scheme : ∀ k : ℕ, (y (k + 1) - y k) / s = f (y (k + 1)) + eps k := by
    intro k
    have hg_eq : g (y (k + 1)) = y k + eps k := hg_inv (y k + eps k)
    dsimp only [g, f, s] at hg_eq ⊢
    linarith
  have hyE_scheme : ∀ k : ℕ, (yExact (k + 1) - yExact k) / s = f (yExact (k + 1)) := by
    intro k
    have hg_eq : g (yExact (k + 1)) = yExact k := hg_inv (yExact k)
    dsimp only [g, f, s] at hg_eq ⊢
    linarith
  have hyE0 : yExact 0 = -17 / 4 := rfl
  have hyE1 : yExact 1 = 0 := by
    change gInv (-17 / 4) = 0
    have h0 : g 0 = -17 / 4 := by norm_num [g]
    rw [← h0, hgInv_g]
  have hyE2 : yExact 2 = 1 := by
    change gInv (yExact 1) = 1
    rw [hyE1]
    have h1 : g 1 = 0 := by norm_num [g]
    rw [← h1, hgInv_g]
  have hyE3_gt : 1 < yExact 3 := by
    have hg3 : g (yExact 3) = 1 := by
      change g (gInv (yExact 2)) = 1
      rw [hg_inv, hyE2]
    have hg1 : g 1 = 0 := by norm_num [g]
    exact hg_mono.lt_iff_lt.mp (by linarith)
  have hy0 : y 0 = -17 / 4 := rfl
  have hy1 : y 1 = 1 / 2 := by
    change gInv (y 0 + eps 0) = 1 / 2
    have hval : y 0 + eps 0 = g (1 / 2) := by norm_num [hy0, eps, g]
    rw [hval, hgInv_g]
  have hy2 : y 2 = 17 / 16 := by
    change gInv (y 1 + eps 1) = 17 / 16
    have hval : y 1 + eps 1 = g (17 / 16) := by norm_num [hy1, eps, g]
    rw [hval, hgInv_g]
  have hy3_gt : 1 < y 3 := by
    have hg3 : g (y 3) = 19 / 16 := by
      change g (gInv (y 2 + eps 2)) = 19 / 16
      rw [hg_inv, hy2]
      norm_num [eps]
    have hg1 : g 1 = 0 := by norm_num [g]
    exact hg_mono.lt_iff_lt.mp (by linarith)
  have hC0 : C 0 = 1 / 4 := by
    change innerErrorContractFactor f' s (y 1) (yExact 1) = 1 / 4
    rw [hy1, hyE1]
    refine le_antisymm ?_ ?_
    · have hle := innerErrorContractFactor_le (f' := f') (s := s) (a := (1 / 2 : ℝ)) (b := 0)
        (ξ := 0) Set.right_mem_uIcc
      have hval : |1 - s * f' 0| = 1 / 4 := by norm_num [f', s]
      linarith
    · rw [innerErrorContractFactor_def]
      refine le_csInf (Set.nonempty_uIcc.image _) ?_
      rintro _ ⟨ξ, _, rfl⟩
      have hge : 1 / 4 ≤ 1 - s * f' ξ := by
        simp only [f', s]
        nlinarith [sq_nonneg ξ]
      exact hge.trans (le_abs_self _)
  have hC1 : C 1 = 49 / 4 := by
    change innerErrorContractFactor f' s (y 2) (yExact 2) = 49 / 4
    rw [hy2, hyE2]
    refine le_antisymm ?_ ?_
    · have hle := innerErrorContractFactor_le (f' := f') (s := s) (a := (17 / 16 : ℝ)) (b := 1)
        (ξ := 1) Set.right_mem_uIcc
      have hval : |1 - s * f' 1| = 49 / 4 := by norm_num [f', s]
      linarith
    · rw [innerErrorContractFactor_def]
      refine le_csInf (Set.nonempty_uIcc.image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [Set.uIcc_of_ge (by norm_num)] at hξ
      have hge : 49 / 4 ≤ 1 - s * f' ξ := by
        simp only [f', s]
        nlinarith [hξ.1]
      exact hge.trans (le_abs_self _)
  have hC2_gt : 49 / 4 < C 2 := by
    have hf'_cont : Continuous f' := by
      dsimp only [f']
      fun_prop
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_mem_uIcc_innerErrorContractFactor_eq hf'_cont s (y 3) (yExact 3)
    change 49 / 4 < innerErrorContractFactor f' s (y 3) (yExact 3)
    rw [hξ_eq]
    have hξ_gt : 1 < ξ := lt_of_lt_of_le (lt_min hy3_gt hyE3_gt) hξ.1
    have hgt : 49 / 4 < 1 - s * f' ξ := by
      simp only [f', s]
      nlinarith
    exact hgt.trans_le (le_abs_self _)
  have herr_eq : |y 2 - yExact 2| = 1 / 16 := by
    rw [hy2, hyE2]
    norm_num
  have hC1_pos : (0 : ℝ) < C 1 := by linarith
  have hC2_pos : (0 : ℝ) < C 2 := by linarith
  have hinv_le : (C 2)⁻¹ ≤ (C 1)⁻¹ := by
    rw [inv_le_inv₀ hC2_pos hC1_pos]
    linarith
  have hsum_C1_tol :
      (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 1)⁻¹) * tol) < |y 2 - yExact 2| := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hC1, herr_eq]
    simp only [Finset.prod_const, Nat.card_Ico, tsub_zero, Nat.reduceSub, tol]
    norm_num
  have hsum_C1_eps :
      (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 1)⁻¹) * eps j) ≤
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 1)⁻¹) * tol) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (heps_bnd j).2
      (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr hC1_pos.le)
  have hsum_C2_tol :
      (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 2)⁻¹) * tol) ≤
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 1)⁻¹) * tol) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num [tol])
    simp only [Finset.prod_const]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hC2_pos.le) hinv_le _
  have hsum_C2_eps :
      (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 2)⁻¹) * eps j) ≤
        (∑ j ∈ Finset.range 2, (∏ _i ∈ Finset.Ico j 2, (C 2)⁻¹) * tol) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (heps_bnd j).2
      (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr hC2_pos.le)
  exact ⟨y, yExact, eps, by norm_num, by norm_num, hderiv, by rw [hy0, hyE0], heps_bnd,
    hy_scheme, hyE_scheme, hC0, hC1, hC2_gt, herr_eq,
    lt_of_le_of_lt (hsum_C2_eps.trans hsum_C2_tol) hsum_C1_tol,
    lt_of_le_of_lt hsum_C2_tol hsum_C1_tol,
    lt_of_le_of_lt hsum_C1_eps hsum_C1_tol,
    hsum_C1_tol⟩

end Note2InnerSolverError

/-! ### Note 3: BDF Sign/Functional & DOPRI5 Printed Weights (`Section 2.4, Appendices A–B`) -/

section Note3SignFunctionalAndWeights

/-- Literal printed `BDF4` variational objective with `‖z - h₂‖²` in the fourth penalty term
(`main_arxiv.tex:858`, `arXiv:2204.08621v1`). -/
@[nolint defsWithUnderscore]
def literalPrintedBdf4Obj {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ z : H) : ℝ :=
  (2 / s) * ‖z - h₀‖ ^ 2 - (3 / (2 * s)) * ‖z - h₁‖ ^ 2 +
    (2 / (3 * s)) * ‖z - h₂‖ ^ 2 - (1 / (8 * s)) * ‖z - h₂‖ ^ 2 + F z

/-- Definitional unfolding of `literalPrintedBdf4Obj`. -/
lemma literalPrintedBdf4Obj_def {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h₀ h₁ h₂ z : H) :
    literalPrintedBdf4Obj F s h₀ h₁ h₂ z =
      (2 / s) * ‖z - h₀‖ ^ 2 - (3 / (2 * s)) * ‖z - h₁‖ ^ 2 +
        (2 / (3 * s)) * ‖z - h₂‖ ^ 2 - (1 / (8 * s)) * ‖z - h₂‖ ^ 2 + F z := by rfl

/-- Counterexample for the negated right-hand side `-f(h_{k+1})` in the printed BDF formula
(`main_arxiv.tex:820`, `arXiv:2204.08621v1`): for `f = 1`, `s = 1`, `h_k = 0`, solving
`(1 * h_next - h_k) / s = -f h_next` gives `h_next = -1`, which fails
`IsBackwardEulerStep f s h_k h_next` (`h_next = 1`). -/
theorem counterexample_bdf1_negative_sign : (
    let f : ℝ → ℝ := fun _ ↦ 1
    let s : ℝ := 1
    let h_k : ℝ := 0
    (∀ h_next : ℝ, ((1 * h_next - h_k) / s = -f h_next ↔ h_next = -1)) ∧
      (∀ h_next : ℝ, (IsBackwardEulerStep f s h_k h_next ↔ h_next = 1)) ∧
      ¬ IsBackwardEulerStep f s h_k (-1)) := by
  intro f s h_k
  refine ⟨fun h_next ↦ ?_, fun h_next ↦ ?_, ?_⟩
  · simp only [f, s, h_k, sub_zero, div_one, one_mul]
  · rw [isBackwardEulerStep_iff]
    simp only [f, s, h_k, zero_add, smul_eq_mul, mul_one]
  · rw [isBackwardEulerStep_iff]
    norm_num [f, s, h_k]

/-- Counterexample for the literal printed `BDF4` variational objective (`main_arxiv.tex:858`,
which writes `‖z - h_{k-2}‖^2` instead of `‖z - h_{k-3}‖^2` in the fourth penalty term) and the
reprinted `BDF3` objective inside the `BDF4` derivative (`main_arxiv.tex:1587`,
`arXiv:2204.08621v1`): for `F = 0`, `s = 1`, `h₀ = h₁ = h₂ = 0`, `h₃ = 1`, `z = 0` is a global
minimizer with zero gradient of the literal functional, yet
`¬ IsBdf4Step (fun _ ↦ 0) 1 0 0 0 1 0` (`1 / 4 ≠ 0`). -/
theorem counterexample_bdf4_literal_functional_mismatch : (
    let F : ℝ → ℝ := fun _ ↦ 0
    let s : ℝ := 1
    let h₀ : ℝ := 0
    let h₁ : ℝ := 0
    let h₂ : ℝ := 0
    let h₃ : ℝ := 1
    HasGradientAt (literalPrintedBdf4Obj F s h₀ h₁ h₂) (0 : ℝ) (0 : ℝ) ∧
      IsMinOn (literalPrintedBdf4Obj F s h₀ h₁ h₂) Set.univ (0 : ℝ) ∧
      ¬ IsBdf4Step (fun _ ↦ 0) s h₀ h₁ h₂ h₃ 0 ∧
      gradient (proxBdf3Obj F s h₀ h₁ h₂) (1 : ℝ) ≠
        (1 / s) *
          ((25 / 12 : ℝ) * 1 - (4 * h₀ - 3 * h₁ + (4 / 3 : ℝ) * h₂ - (1 / 4 : ℝ) * h₃))) := by
  intro F s h₀ h₁ h₂ h₃
  have hlit_eq : literalPrintedBdf4Obj F s h₀ h₁ h₂ = fun z : ℝ ↦ (25 / 24 : ℝ) * z ^ 2 := by
    ext z
    simp only [literalPrintedBdf4Obj, F, s, h₀, h₁, h₂, sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hgrad0 : HasGradientAt (literalPrintedBdf4Obj F s h₀ h₁ h₂) (0 : ℝ) (0 : ℝ) := by
    rw [hlit_eq]
    have hd :
        HasDerivAt (fun z : ℝ ↦ (25 / 24 : ℝ) * z ^ 2) ((25 / 24 : ℝ) * (2 * (0 : ℝ))) 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (25 / 24) using 1
      norm_num
    simpa using hd.hasGradientAt
  have hmin0 : IsMinOn (literalPrintedBdf4Obj F s h₀ h₁ h₂) Set.univ (0 : ℝ) := by
    rw [hlit_eq, isMinOn_univ_iff]
    intro z
    norm_num
    positivity
  have hnot_bdf4 : ¬ IsBdf4Step (fun _ ↦ 0) s h₀ h₁ h₂ h₃ 0 := by
    rw [isBdf4Step_iff]
    norm_num [s, h₀, h₁, h₂, h₃]
  have hbdf3_grad : gradient (proxBdf3Obj F s h₀ h₁ h₂) (1 : ℝ) = 11 / 6 := by
    have hg := hasGradientAt_proxBdf3Obj (F := F) s h₀ h₁ h₂ (g := (0 : ℝ)) (z := (1 : ℝ))
      (hasGradientAt_const (1 : ℝ) (0 : ℝ))
    rw [hg.gradient]
    simp [s, h₀, h₁, h₂]
  refine ⟨hgrad0, hmin0, hnot_bdf4, ?_⟩
  rw [hbdf3_grad]
  norm_num [s, h₀, h₁, h₂, h₃]

/-- Arithmetic verification of the printed `DOPRI5` readout weights (`main_arxiv.tex:1518`) and
sixth-stage row sum (`main_arxiv.tex:1512`, `arXiv:2204.08621v1`): the printed weights sum to
`189 / 64 ≠ 1` (vs. `1` with `125 / 192`), and the printed sixth-stage row sums to
`-88217 / 5247 ≠ 1` (vs. `1` with `+46732 / 5247`). -/
theorem counterexample_dopri5_printed_weights_sum_ne_one :
    (35 / 384 : ℝ) + 500 / 1113 + 500 / 192 - 2187 / 6784 + 11 / 84 = 189 / 64 ∧
      (35 / 384 : ℝ) + 500 / 1113 + 500 / 192 - 2187 / 6784 + 11 / 84 ≠ 1 ∧
      (35 / 384 : ℝ) + 500 / 1113 + 125 / 192 - 2187 / 6784 + 11 / 84 = 1 ∧
      (9017 / 3168 : ℝ) - 355 / 33 - 46732 / 5247 + 49 / 176 - 5103 / 18656 = -88217 / 5247 ∧
      (9017 / 3168 : ℝ) - 355 / 33 - 46732 / 5247 + 49 / 176 - 5103 / 18656 ≠ 1 ∧
      (9017 / 3168 : ℝ) - 355 / 33 + 46732 / 5247 + 49 / 176 - 5103 / 18656 = 1 := by
  norm_num

end Note3SignFunctionalAndWeights

/-! ### Note 4: Appendix C Convergence Inference Counterexample (`main_arxiv.tex:1620–1634`) -/

section Note4AppendixCConvergence

private lemma harmonicSum_tendsto_atTop :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1)) atTop atTop := by
  have hnot : ¬ Summable (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) := by
    intro hs
    have hshift : Summable (fun i : ℕ ↦ ((i : ℝ) ^ (1 : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine hs.congr fun i ↦ ?_
      simp [one_div]
    exact (Real.not_summable_natCast_inv) (by simpa using hshift)
  exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i ↦ by positivity) |>.mp hnot

private lemma norm_unitCircleVec (θ : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]

private lemma norm_sub_sq_unitCircleVec (α β : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos α, Real.sin α] - WithLp.toLp 2 ![Real.cos β, Real.sin β]‖ ^ 2 =
      2 - 2 * Real.cos (α - β) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq α
  have h2 := Real.cos_sq_add_sin_sq β
  nlinarith

/-- Counterexample to the literal convergence inference in Appendix C (`main_arxiv.tex:1622–1626`,
`arXiv:2204.08621v1`): on `EuclideanSpace ℝ (Fin 2)` with the smooth coercive bounded-below
potential `F(x) = (‖x‖^2 - 1)^2` and the harmonic-angle unit-circle sequence
`h_k = (cos θ_k, sin θ_k)` where `θ_k = ∑_{i < k} 1 / (i + 1)`, every asymptotic property invoked
in the convergence inference at `main_arxiv.tex:1622–1626` and `main_arxiv.tex:1632` holds
(`ContDiff ℝ ⊤ F`, coercivity, lower boundedness, monotone non-increasing energy
`Antitone (F ∘ h)`, bounded trajectory `‖h k‖ = 1`, square-summable step increments
`Summable (fun k ↦ ‖h (k + 1) - h k‖ ^ 2)`, vanishing increments `‖h (k + 1) - h k‖ → 0`, and
vanishing gradients `∇F(h k) → 0`), yet `{h_k}` diverges. Note that `{h_k}` is not itself a
proximal backward Euler iterate sequence (since `∇F(h k) = 0` while `h (k + 1) ≠ h k`). -/
theorem counterexample_appendixC_square_summable_increments_diverges : (
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
    let θ : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1)
    let h : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![Real.cos (θ k), Real.sin (θ k)]
    ContDiff ℝ ⊤ F ∧
      Filter.Tendsto F (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      BddBelow (Set.range F) ∧
      Antitone (F ∘ h) ∧
      (∀ k, ‖h k‖ = 1) ∧
      Summable (fun k ↦ ‖h (k + 1) - h k‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ ‖h (k + 1) - h k‖) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k ↦ gradient F (h k)) Filter.atTop (𝓝 0) ∧
      ¬ ∃ L : EuclideanSpace ℝ (Fin 2), Filter.Tendsto h Filter.atTop (𝓝 L)) := by
  intro F θ h
  have hsmooth : ContDiff ℝ ⊤ F := by
    have hsq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact (hsq.sub contDiff_const).pow 2
  have hcoercive :
      Filter.Tendsto F (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop := by
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
      tendsto_norm_cocompact_atTop
    have hu : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hnorm).atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop two_ne_zero).comp hu
  have hbdd : BddBelow (Set.range F) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact sq_nonneg _⟩
  have hnorm_h : ∀ k, ‖h k‖ = 1 := fun k ↦ norm_unitCircleVec (θ k)
  have hF_zero : ∀ k, F (h k) = 0 := fun k ↦ by
    simp only [F, hnorm_h k]
    norm_num
  have hanti : Antitone (F ∘ h) := fun _ _ _ ↦ by
    simp only [Function.comp_apply, hF_zero]
    exact le_rfl
  have hθ_step : ∀ k : ℕ, θ (k + 1) - θ k = (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    simp only [θ, Finset.sum_range_succ, add_sub_cancel_left]
  have hsumm : Summable (fun k ↦ ‖h (k + 1) - h k‖ ^ 2) := by
    have hdom : Summable (fun k : ℕ ↦ (2 : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr one_lt_two
      have hshift : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
        have h := (summable_nat_add_iff 1).mpr h2
        exact h.congr fun k ↦ by push_cast; rfl
      exact hshift.mul_left 2
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdom
    rw [norm_sub_sq_unitCircleVec, hθ_step]
    have hsq_id : 2 - 2 * Real.cos ((1 : ℝ) / ((k : ℝ) + 1)) =
        (Real.cos ((1 : ℝ) / ((k : ℝ) + 1)) - 1) ^ 2 +
          (Real.sin ((1 : ℝ) / ((k : ℝ) + 1))) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq ((1 : ℝ) / ((k : ℝ) + 1))
      nlinarith
    have hlip_c := Real.abs_cos_sub_cos_le ((1 : ℝ) / ((k : ℝ) + 1)) 0
    have hlip_s := Real.abs_sin_sub_sin_le ((1 : ℝ) / ((k : ℝ) + 1)) 0
    simp only [Real.cos_zero, Real.sin_zero, sub_zero] at hlip_c hlip_s
    have h1 : (Real.cos ((1 : ℝ) / ((k : ℝ) + 1)) - 1) ^ 2 ≤
        ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs, ← sq_abs ((1 : ℝ) / ((k : ℝ) + 1))]
      gcongr
    have h2 : (Real.sin ((1 : ℝ) / ((k : ℝ) + 1))) ^ 2 ≤
        ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs, ← sq_abs ((1 : ℝ) / ((k : ℝ) + 1))]
      gcongr
    have halg : (2 : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ = 2 * ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
      rw [one_div, inv_pow]
    linarith
  have hvanish_inc : Filter.Tendsto (fun k ↦ ‖h (k + 1) - h k‖) Filter.atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun k ↦ ‖h (k + 1) - h k‖ ^ 2) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖h (k + 1) - h k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hgrad_at : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt F ((4 * (‖z‖ ^ 2 - 1)) • z) z := by
    intro z
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1)
        ((2 : ℝ) • innerSL ℝ z) z := by
      refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext v
      simp [two_smul]
    have hcomp : HasFDerivAt F
        ((‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z) +
          (‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z)) z := by
      have hfn : F = fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 1) := by
        ext x
        dsimp [F]
        ring
      rw [hfn]
      exact h1.mul h1
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    change ((‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z) +
        (‖z‖ ^ 2 - 1) • ((2 : ℝ) • innerSL ℝ z)) v =
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((4 * (‖z‖ ^ 2 - 1)) • z)) v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hgrad_zero : ∀ k, gradient F (h k) = 0 := fun k ↦ by
    rw [(hgrad_at (h k)).gradient, hnorm_h k]
    norm_num
  have hvanish_grad : Filter.Tendsto (fun k ↦ gradient F (h k)) Filter.atTop (𝓝 0) := by
    simp only [hgrad_zero]
    exact tendsto_const_nhds
  have hdiv : ¬ ∃ L : EuclideanSpace ℝ (Fin 2), Filter.Tendsto h Filter.atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
    let N₀ : ℕ := max N 2
    have hN₀_ge : N ≤ N₀ := le_max_left N 2
    have hN₀_ge2 : 2 ≤ N₀ := le_max_right N 2
    have hex : ∃ k : ℕ, N₀ ≤ k ∧ θ N₀ + 2 ≤ θ k := by
      have hev := (harmonicSum_tendsto_atTop.eventually (eventually_ge_atTop (θ N₀ + 2))).and
        (eventually_ge_atTop N₀)
      obtain ⟨k, hk1, hk2⟩ := hev.exists
      exact ⟨k, hk2, hk1⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_spec : N₀ ≤ m ∧ θ N₀ + 2 ≤ θ m := Nat.find_spec hex
    have hm_gt : N₀ < m := by
      refine lt_of_le_of_ne hm_spec.1 ?_
      intro heq
      rw [← heq] at hm_spec
      linarith [hm_spec.2]
    have hm_pos : 1 ≤ m := by omega
    have hm_pred_ge : N₀ ≤ m - 1 := by omega
    have hm_pred_lt : θ (m - 1) < θ N₀ + 2 := by
      have hnot : ¬ (N₀ ≤ m - 1 ∧ θ N₀ + 2 ≤ θ (m - 1)) :=
        Nat.find_min hex (by omega : m - 1 < m)
      push Not at hnot
      exact hnot hm_pred_ge
    have hm_step : θ m - θ (m - 1) = (1 : ℝ) / (((m - 1 : ℕ) : ℝ) + 1) := by
      have hsucc : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
      simpa [hsucc] using hθ_step (m - 1)
    have hstep_le : θ m - θ (m - 1) ≤ 1 / 3 := by
      rw [hm_step]
      have hm1_ge : (2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hN₀_ge2 hm_pred_ge
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hδ_lo : Real.pi / 2 ≤ θ m - θ N₀ := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      linarith [hm_spec.2]
    have hδ_hi : θ m - θ N₀ ≤ Real.pi := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hcos_nonpos : Real.cos (θ m - θ N₀) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hδ_lo (by linarith [Real.pi_pos])
    have hdist_ge : 2 ≤ ‖h m - h N₀‖ ^ 2 := by
      rw [norm_sub_sq_unitCircleVec]
      linarith
    have hdist_lt : ‖h m - h N₀‖ < 1 := by
      have h1 : ‖h m - L‖ < 1 / 2 := by
        simpa [dist_eq_norm] using hN m (le_trans hN₀_ge hm_spec.1)
      have h2 : ‖h N₀ - L‖ < 1 / 2 := by
        simpa [dist_eq_norm] using hN N₀ hN₀_ge
      have htri : ‖h m - h N₀‖ ≤ ‖h m - L‖ + ‖h N₀ - L‖ := by
        calc ‖h m - h N₀‖ = ‖(h m - L) - (h N₀ - L)‖ := by congr 1; abel
          _ ≤ ‖h m - L‖ + ‖h N₀ - L‖ := norm_sub_le _ _
      linarith
    have hdist_sq_lt : ‖h m - h N₀‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (h m - h N₀)]
    linarith
  exact ⟨hsmooth, hcoercive, hbdd, hanti, hnorm_h, hsumm, hvanish_inc, hvanish_grad, hdiv⟩

end Note4AppendixCConvergence

end Papers.arxiv_2204_08621
