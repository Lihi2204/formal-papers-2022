module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Real Tricomi Function Calculus, Origin Limits, Decay, and Laplace Transform

Real-variable analytic toolkit for Tricomi's confluent hypergeometric function `realKummerU` and
the modified kernels `scriptU`, `scriptV` (`arXiv:2212.11949`) under standard Lean axioms.

Main declarations: `realKummerU`, `realKummerU_pos`, `realKummerU_eq_integral`,
`hasDerivAt_realKummerU`, `realKummerU_add_one_second`, `hasDerivAt_exp_neg_mul_realKummerU`,
`realKummerU_ode`, `scriptU`, `scriptV`, `scriptV_eq_scriptU`, `hasDerivAt_scriptU`,
`hasDerivAt_scriptV`, origin limits (`tendsto_realKummerU_nhdsGT_of_lt_one`,
`tendsto_rpow_mul_realKummerU_nhdsGT`, `tendsto_mul_realKummerU_one_nhdsGT`,
`tendsto_realKummerU_one_nhdsGT_atTop`, `tendsto_mul_realKummerU_nhdsGT`), half-line decay and
integrability, and Laplace transforms (`integral_exp_neg_mul_realKummerU`,
`integral_exp_neg_mul_realKummerU_pfaff`).

Source: `main.tex` (ll. 289–332, 830–841). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_11949
open Filter MeasureTheory Set
open scoped Topology
/-! ### 1. Real Tricomi Function `realKummerU` and Basic Properties -/

/-- Real-valued restriction of Tricomi's confluent hypergeometric function `U(a; c; x)`. -/
@[expose] def realKummerU (a c x : ℝ) : ℝ :=
  (Complex.kummerU (a : ℂ) (c : ℂ) (x : ℂ)).re
/-- Definitional unfolding of `realKummerU`. -/
theorem realKummerU_def (a c x : ℝ) :
    realKummerU a c x = (Complex.kummerU (a : ℂ) (c : ℂ) (x : ℂ)).re := rfl
/-- Complex casting identity for `realKummerU` on real parameters and arguments. -/
theorem ofReal_realKummerU (a c x : ℝ) :
    (realKummerU a c x : ℂ) = Complex.kummerU (a : ℂ) (c : ℂ) (x : ℂ) :=
  Complex.ext rfl (Complex.kummerU_ofReal_im a c x).symm
/-- Strict positivity of `realKummerU a c x` for `0 < a` and `0 < x`. -/
theorem realKummerU_pos {a c x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < realKummerU a c x :=
  Complex.kummerU_ofReal_re_pos ha c hx
/-- Integral representation of `realKummerU a c x` over `(0, ∞)`. -/
theorem realKummerU_eq_integral (a c x : ℝ) :
    realKummerU a c x = (Real.Gamma a)⁻¹ *
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1) := by
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-(x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((c : ℂ) - a - 1) =
      ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1) : ℝ) : ℂ) := fun t ht ↦ by
    have h1 : Complex.exp (-(x : ℂ) * t) = ((Real.exp (-x * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; push_cast; rfl
    have h3 : (1 + (t : ℂ)) ^ ((c : ℂ) - a - 1) = (((1 + t) ^ (c - a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith [ht.out] : 0 ≤ 1 + t)]; push_cast; rfl
    rw [h1, h2, h3]; push_cast; rfl
  have hI : ∫ t in Ioi (0 : ℝ),
      ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1) : ℝ) : ℂ) := integral_ofReal
  rw [realKummerU_def, Complex.kummerU_def, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, setIntegral_congr_fun measurableSet_Ioi hpt, hI, Complex.ofReal_re]
/-- Integrability of the Tricomi Laplace integrand on `(0, ∞)` for `0 < a` and `0 < x`. -/
theorem integrableOn_realKummerU_integrand {a : ℝ} (ha : 0 < a) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1)) (Ioi 0) := by
  let n : ℕ := Nat.ceil (max (c - a - 1) 0)
  refine (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hx).const_mul ((2 : ℝ) ^ n)).add
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a + n) (by positivity) hx).const_mul
      ((2 : ℝ) ^ n))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hle : (1 + t) ^ (c - a - 1) ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
    have h1 : (1 + t) ^ (c - a - 1) ≤ (1 + t) ^ n := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((le_max_left _ _).trans (Nat.le_ceil _))
    rcases le_or_gt t 1 with ht1 | ht1
    · exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith) n).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht.le n])))
    · exact h1.trans (((pow_le_pow_left₀ (by positivity) (by linarith) n).trans_eq
        (mul_pow 2 t n)).trans (by gcongr; linarith))
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1)
      ≤ Real.exp (-x * t) * t ^ (a - 1) * ((2 : ℝ) ^ n * (1 + t ^ n)) := by gcongr
    _ = (2 : ℝ) ^ n * (t ^ (a - 1) * Real.exp (-(x * t))) +
        (2 : ℝ) ^ n * (t ^ (a + (n : ℝ) - 1) * Real.exp (-(x * t))) := by
        rw [show t ^ (a + (n : ℝ) - 1) = t ^ (a - 1) * t ^ n by
          rw [← Real.rpow_natCast t n, ← Real.rpow_add ht]; congr 1; ring, neg_mul]; ring
/-- Monotonicity of `realKummerU a c x` in the middle parameter `c` for `0 < a` and `0 < x`. -/
theorem realKummerU_le_of_le {a c₁ c₂ x : ℝ} (ha : 0 < a) (hc : c₁ ≤ c₂) (hx : 0 < x) :
    realKummerU a c₁ x ≤ realKummerU a c₂ x := by
  rw [realKummerU_eq_integral, realKummerU_eq_integral]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_realKummerU_integrand ha c₁ hx) (integrableOn_realKummerU_integrand ha c₂ hx)
    measurableSet_Ioi fun t (ht : 0 < t) ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)

/-! ### 2. Differentiation Formulas and Kummer ODE -/

/-- Derivative of `realKummerU a c` at `x > 0` for `0 < a`. -/
theorem hasDerivAt_realKummerU {a : ℝ} (ha : 0 < a) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (realKummerU a c) (-a * realKummerU (a + 1) (c + 1) x) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.kummerU (a : ℂ) (c : ℂ) (t : ℂ))
      (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((c : ℂ) + 1) (x : ℂ)) x := by
    simpa [mul_one] using (Complex.hasDerivAt_kummerU (a := (a : ℂ))
      (by simpa using ha) (c : ℂ) (z := (x : ℂ)) (by simpa using hx)).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  change (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((c : ℂ) + 1) (x : ℂ)).re = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← ofReal_realKummerU, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
/-- Pointwise `deriv` formula for `realKummerU a c` at `x > 0` for `0 < a`. -/
theorem deriv_realKummerU {a : ℝ} (ha : 0 < a) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (realKummerU a c) x = -a * realKummerU (a + 1) (c + 1) x :=
  (hasDerivAt_realKummerU ha c hx).deriv
/-- Continuity of `realKummerU a c` on `(0, ∞)` for `0 < a`. -/
theorem continuousOn_realKummerU_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ContinuousOn (realKummerU a c) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_realKummerU ha c hx).continuousAt.continuousWithinAt
/-- Contiguous identity for `realKummerU a (c + 1) x`. -/
theorem realKummerU_add_one_second {a : ℝ} (ha : 0 < a) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    realKummerU a (c + 1) x = realKummerU a c x + a * realKummerU (a + 1) (c + 1) x := by
  rw [realKummerU_eq_integral, realKummerU_eq_integral, realKummerU_eq_integral,
    Real.Gamma_add_one ha.ne', ← mul_assoc a _ _,
    show a * (a * Real.Gamma a)⁻¹ = (Real.Gamma a)⁻¹ by field_simp [ha.ne'], ← mul_add,
    ← integral_add (integrableOn_realKummerU_integrand ha c hx)
      (integrableOn_realKummerU_integrand (by linarith) (c + 1) hx)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [show (1 + t) ^ (c + 1 - a - 1) = (1 + t) * (1 + t) ^ (c - a - 1) by
        nth_rw 2 [← Real.rpow_one (1 + t)]; rw [← Real.rpow_add (by linarith)]; congr 1; ring,
      show t ^ (a + 1 - 1) = t * t ^ (a - 1) by
        nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring,
      show c + 1 - (a + 1) - 1 = c - a - 1 by ring]; ring
/-- Exponentially damped derivative identity for `realKummerU`. -/
theorem hasDerivAt_exp_neg_mul_realKummerU {a : ℝ} (ha : 0 < a) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.exp (-t) * realKummerU a c t)
      (-(Real.exp (-x) * realKummerU a (c + 1) x)) x := by
  refine ((by simpa using (hasDerivAt_id x).neg.exp :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x).mul
    (hasDerivAt_realKummerU ha c hx)).congr_deriv ?_
  rw [realKummerU_add_one_second ha c hx]; ring
/-- Kummer's confluent differential equation for `realKummerU a c` on `(0, ∞)`. -/
theorem realKummerU_ode {a : ℝ} (ha : 0 < a) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (deriv (realKummerU a c)) x + (c - x) * deriv (realKummerU a c) x -
      a * realKummerU a c x = 0 := by
  have hd_ev : deriv (realKummerU a c) =ᶠ[𝓝 x] fun t ↦ -a * realKummerU (a + 1) (c + 1) t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦ deriv_realKummerU ha c ht
  have hd2 : deriv (deriv (realKummerU a c)) x = a * (a + 1) * realKummerU (a + 2) (c + 2) x := by
    rw [hd_ev.deriv_eq, ((hasDerivAt_realKummerU (by linarith) (c + 1) hx).const_mul (-a)).deriv,
      show a + 1 + 1 = a + 2 by ring, show c + 1 + 1 = c + 2 by ring]; ring
  have hd_evC : deriv (Complex.kummerU (a : ℂ) (c : ℂ)) =ᶠ[𝓝 (x : ℂ)]
      fun w ↦ -(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((c : ℂ) + 1) w :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using hx)) fun _ hw ↦ Complex.deriv_kummerU (by simpa using ha) (c : ℂ) hw
  have hd2C : deriv (deriv (Complex.kummerU (a : ℂ) (c : ℂ))) (x : ℂ) =
      (a : ℂ) * ((a : ℂ) + 1) * Complex.kummerU ((a : ℂ) + 2) ((c : ℂ) + 2) (x : ℂ) := by
    rw [hd_evC.deriv_eq, ((Complex.hasDerivAt_kummerU (a := (a : ℂ) + 1)
      (by simpa using (by linarith : 0 < a + 1)) ((c : ℂ) + 1) (z := (x : ℂ))
      (by simpa using hx)).const_mul (-(a : ℂ))).deriv,
      show (a : ℂ) + 1 + 1 = (a : ℂ) + 2 by ring, show (c : ℂ) + 1 + 1 = (c : ℂ) + 2 by ring]
    ring
  have hodeC := Complex.kummerU_ode (a := (a : ℂ)) (by simpa using ha) (c : ℂ)
    (z := (x : ℂ)) (by simpa using hx)
  rw [hd2C, Complex.deriv_kummerU (by simpa using ha) (c : ℂ) (by simpa using hx)] at hodeC
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_zero, ← hodeC]; push_cast
  rw [hd2, deriv_realKummerU ha c hx]; push_cast
  rw [ofReal_realKummerU, ofReal_realKummerU, ofReal_realKummerU]; push_cast; ring

/-! ### 3. Modified Tricomi Functions `scriptU` and `scriptV` -/

/-- Right-half-line modified Tricomi function `exp (-y) * U(1 + p; 2 + p + q; 2 y)`. -/
@[expose] def scriptU (y p q : ℝ) : ℝ := Real.exp (-y) * realKummerU (1 + p) (2 + p + q) (2 * y)
/-- Definitional unfolding of `scriptU`. -/
theorem scriptU_def (y p q : ℝ) :
    scriptU y p q = Real.exp (-y) * realKummerU (1 + p) (2 + p + q) (2 * y) := rfl
/-- Left-half-line modified Tricomi function `exp y * U(1 + q; 2 + p + q; -2 y)`. -/
@[expose] def scriptV (y q p : ℝ) : ℝ := Real.exp y * realKummerU (1 + q) (2 + p + q) (-2 * y)
/-- Definitional unfolding of `scriptV`. -/
theorem scriptV_def (y q p : ℝ) :
    scriptV y q p = Real.exp y * realKummerU (1 + q) (2 + p + q) (-2 * y) := rfl
/-- Reflection symmetry `scriptV y q p = scriptU (-y) q p`. -/
theorem scriptV_eq_scriptU (y q p : ℝ) : scriptV y q p = scriptU (-y) q p := by
  rw [scriptV_def, scriptU_def, neg_neg, show 2 + p + q = 2 + q + p by ring, mul_neg, neg_mul]
/-- Strict positivity of `scriptU y p q` for `0 < y` and `-1 < p`. -/
theorem scriptU_pos {y p : ℝ} (hy : 0 < y) (hp : -1 < p) (q : ℝ) : 0 < scriptU y p q :=
  mul_pos (Real.exp_pos _) (realKummerU_pos (by linarith) (by linarith))
/-- Strict positivity of `scriptV y q p` for `y < 0` and `-1 < q`. -/
theorem scriptV_pos {y q : ℝ} (hy : y < 0) (hq : -1 < q) (p : ℝ) : 0 < scriptV y q p :=
  scriptV_eq_scriptU y q p ▸ scriptU_pos (by linarith) hq p
/-- Derivative formula for `x ↦ scriptU (c * x) p q` when `0 < c`, `0 < x`, and `-1 < p`. -/
theorem hasDerivAt_scriptU {c x p : ℝ} (hc : 0 < c) (hx : 0 < x) (hp : -1 < p) (q : ℝ) :
    HasDerivAt (fun t ↦ scriptU (c * t) p q)
      (c * scriptU (c * x) p q - 2 * c * scriptU (c * x) p (1 + q)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t))) (-(c * Real.exp (-(c * x)))) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).neg.exp
  have h2 : HasDerivAt (fun t : ℝ ↦ realKummerU (1 + p) (2 + p + q) (2 * (c * t)))
      (2 * c * (-(1 + p) * realKummerU (1 + p + 1) (2 + p + q + 1) (2 * c * x))) x := by
    simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_realKummerU (by linarith : 0 < 1 + p) (2 + p + q)
        (by positivity : 0 < 2 * c * x)).comp x ((hasDerivAt_id x).const_mul (2 * c))
  refine ((h1.mul h2).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (scriptU_def _ _ _).symm)).congr_deriv ?_
  have hid := realKummerU_add_one_second (by linarith : 0 < 1 + p) (2 + p + q)
    (by positivity : 0 < 2 * c * x)
  rw [scriptU_def, scriptU_def, show 2 + p + (1 + q) = 2 + p + q + 1 by ring,
    show -(1 + p) * realKummerU (1 + p + 1) (2 + p + q + 1) (2 * c * x) =
      realKummerU (1 + p) (2 + p + q) (2 * c * x) -
        realKummerU (1 + p) (2 + p + q + 1) (2 * c * x) by linarith, mul_assoc 2 c x]; ring
/-- Derivative formula for `x ↦ scriptV (c * x) q p` when `0 < c`, `x < 0`, and `-1 < q`. -/
theorem hasDerivAt_scriptV {c x q : ℝ} (hc : 0 < c) (hx : x < 0) (hq : -1 < q) (p : ℝ) :
    HasDerivAt (fun t ↦ scriptV (c * t) q p)
      (-c * scriptV (c * x) q p + 2 * c * scriptV (c * x) q (1 + p)) x := by
  rw [show (fun t ↦ scriptV (c * t) q p) = fun t ↦ scriptU (c * (-t)) q p from
    funext fun t ↦ by rw [scriptV_eq_scriptU, mul_neg]]
  refine ((hasDerivAt_scriptU hc (by linarith : 0 < -x) hq p).comp x
    (hasDerivAt_id x).neg).congr_deriv ?_
  simp only [scriptV_eq_scriptU, mul_neg]; ring

/-! ### 4. Small-Argument Limits at `0⁺` -/

private lemma beta_ratio_eq {a c : ℝ} (ha : 0 < a) (hc : c < 1) :
    (Real.Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (c - a - 1) =
      Real.Gamma (1 - c) / Real.Gamma (1 + a - c) := by
  rw [show ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (c - a - 1) =
        ProbabilityTheory.beta a (1 - c) by
      simpa [show -(a + (1 - c)) = c - a - 1 by ring] using
        TauCeti.integral_rpow_mul_one_add_rpow ha (sub_pos.mpr hc),
    ProbabilityTheory.beta, show a + (1 - c) = 1 + a - c by ring]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + a - c)).ne']
/-- Global upper bound `realKummerU a c x ≤ Γ(1 - c) / Γ(1 + a - c)` for `0 < a`, `c < 1 < x`. -/
theorem realKummerU_le_of_lt_one {a c : ℝ} (ha : 0 < a) (hc : c < 1) {x : ℝ} (hx : 0 < x) :
    realKummerU a c x ≤ Real.Gamma (1 - c) / Real.Gamma (1 + a - c) := by
  rw [realKummerU_eq_integral, ← beta_ratio_eq ha hc]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_realKummerU_integrand ha c hx)
    ((TauCeti.integrableOn_rpow_mul_one_add_rpow ha (sub_pos.mpr hc)).congr_fun
      (fun _ _ ↦ by rw [show -(a + (1 - c)) = c - a - 1 by ring]) measurableSet_Ioi)
    measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)
/-- Right-hand origin limit of `realKummerU a c` when `0 < a` and `c < 1`. -/
theorem tendsto_realKummerU_nhdsGT_of_lt_one {a c : ℝ} (ha : 0 < a) (hc : c < 1) :
    Tendsto (realKummerU a c) (𝓝[>] 0) (𝓝 (Real.Gamma (1 - c) / Real.Gamma (1 + a - c))) := by
  let bound : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 + t) ^ (c - a - 1)
  have hdom : Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), bound t)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_
      ((TauCeti.integrableOn_rpow_mul_one_add_rpow ha (sub_pos.mpr hc)).congr_fun
        (fun _ _ ↦ by rw [show -(a + (1 - c)) = c - a - 1 by ring]) measurableSet_Ioi) ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simpa [bound, mul_assoc] using ((Continuous.tendsto (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-x * t)) 0).mono_left nhdsWithin_le_nhds).mul_const
          (t ^ (a - 1) * (1 + t) ^ (c - a - 1))
  have hU_eq : (fun x : ℝ ↦ (Real.Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1)) = realKummerU a c :=
    funext fun x ↦ (realKummerU_eq_integral a c x).symm
  rw [← beta_ratio_eq ha hc]; simpa only [hU_eq] using hdom.const_mul (Real.Gamma a)⁻¹
/-- Power-weighted right-hand origin limit of `realKummerU a c` when `0 < a` and `1 < c`. -/
theorem tendsto_rpow_mul_realKummerU_nhdsGT {a c : ℝ} (ha : 0 < a) (hc : 1 < c) :
    Tendsto (fun x : ℝ ↦ x ^ (c - 1) * realKummerU a c x)
      (𝓝[>] 0) (𝓝 (Real.Gamma (c - 1) / Real.Gamma a)) :=
  Real.tendsto_rpow_mul_kummerU_re_nhdsGT ha hc
/-- Vanishing of `x * realKummerU a c x` as `x → 0⁺` for `0 < a` and `1 < c < 2`. -/
theorem tendsto_mul_realKummerU_nhdsGT_of_lt_two {a c : ℝ} (ha : 0 < a)
    (hc1 : 1 < c) (hc2 : c < 2) :
    Tendsto (fun x : ℝ ↦ x * realKummerU a c x) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (2 - c)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : 2 - c ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (2 - c) (Or.inr (by linarith))).tendsto.mono_left
        nhdsWithin_le_nhds
  refine ((hpow.mul (tendsto_rpow_mul_realKummerU_nhdsGT ha hc1)).congr' ?_).trans
    (by rw [zero_mul])
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← mul_assoc, ← Real.rpow_add hx, show 2 - c + (c - 1) = 1 by ring, Real.rpow_one]
/-- Vanishing of `x * realKummerU a 1 x` as `x → 0⁺` for `0 < a`. -/
theorem tendsto_mul_realKummerU_one_nhdsGT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x * realKummerU a 1 x) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_mul_realKummerU_nhdsGT_of_lt_two ha
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_nonneg hx.le (realKummerU_pos ha hx).le
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_le_mul_of_nonneg_left (realKummerU_le_of_le ha (by norm_num) hx) hx.le
/-- Divergence `realKummerU a 1 x → +∞` as `x → 0⁺` for `0 < a`. -/
theorem tendsto_realKummerU_one_nhdsGT_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (realKummerU a 1) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro K
  let C : ℝ := Real.Gamma a * 2 ^ a * Real.exp 1
  obtain ⟨M, hM_log, hM1⟩ := ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop
    (C * max K 0))).and (eventually_gt_atTop (1 : ℝ))).exists
  have hM0 : 0 < M := lt_trans zero_lt_one hM1
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM0)] with x hx
  have hIoc_sub : Ioc (1 : ℝ) M ⊆ Ioi 0 := fun _ ht ↦ lt_trans zero_lt_one ht.1
  have h1 : (1 / 2 : ℝ) ^ a * Real.exp (-1) * Real.log M ≤
      ∫ t in Ioc (1 : ℝ) M, Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (1 - a - 1) := by
    rw [show Real.log M = ∫ t in Ioc (1 : ℝ) M, t⁻¹ by
          rw [← intervalIntegral.integral_of_le hM1.le, integral_inv_of_pos zero_lt_one hM0,
            div_one], ← integral_const_mul]
    refine setIntegral_mono_on ((((continuousOn_inv₀.mono fun (t : ℝ) (ht : t ∈ Icc 1 M) ↦
          (lt_of_lt_of_le zero_lt_one ht.1).ne').integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).const_mul _)
      ((integrableOn_realKummerU_integrand ha 1 hx.1).mono_set hIoc_sub)
      measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht.1
    have hexp : Real.exp (-1) ≤ Real.exp (-x * t) := Real.exp_le_exp.mpr (by
      rw [show -x * t = -(x * t) by ring, show (-1 : ℝ) = -(1 / M * M) by
        rw [one_div_mul_cancel hM0.ne']]
      exact neg_le_neg (mul_le_mul hx.2.le ht.2 ht0.le (by positivity)))
    have hfrac : (1 / 2 : ℝ) ^ a ≤ (t / (1 + t)) ^ a :=
      Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith [ht.1]))
        ha.le
    have hpow : t ^ (a - 1) * (1 + t) ^ (1 - a - 1) = (t / (1 + t)) ^ a * t⁻¹ := by
      rw [Real.div_rpow ht0.le (by positivity), show 1 - a - 1 = -a by ring,
        Real.rpow_neg (by positivity), Real.rpow_sub_one ht0.ne']; ring
    calc (1 / 2 : ℝ) ^ a * Real.exp (-1) * t⁻¹
        ≤ (t / (1 + t)) ^ a * Real.exp (-x * t) * t⁻¹ := by gcongr
      _ = Real.exp (-x * t) * ((t / (1 + t)) ^ a * t⁻¹) := by ring
      _ = Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (1 - a - 1) := by rw [← hpow]; ring
  have h2 := setIntegral_mono_set (integrableOn_realKummerU_integrand ha 1 hx.1)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); positivity)
    hIoc_sub.eventuallySubset
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hK : K ≤ (Real.Gamma a)⁻¹ * ((1 / 2 : ℝ) ^ a * Real.exp (-1) * Real.log M) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.exp_neg]
    calc K ≤ max K 0 := le_max_left _ _
      _ = (Real.Gamma a)⁻¹ * (2 ^ a)⁻¹ * (Real.exp 1)⁻¹ * (C * max K 0) := by
          dsimp only [C]; field_simp [hG.ne', (Real.exp_pos 1).ne']
      _ ≤ (Real.Gamma a)⁻¹ * (2 ^ a)⁻¹ * (Real.exp 1)⁻¹ * Real.log M := by gcongr
      _ = (Real.Gamma a)⁻¹ * ((2 ^ a)⁻¹ * (Real.exp 1)⁻¹ * Real.log M) := by ring
  rw [realKummerU_eq_integral]
  exact hK.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hG.le))
/-- Unified vanishing of `x * realKummerU a c x` as `x → 0⁺` for all `0 < a` and `c < 2`. -/
theorem tendsto_mul_realKummerU_nhdsGT {a c : ℝ} (ha : 0 < a) (hc : c < 2) :
    Tendsto (fun x : ℝ ↦ x * realKummerU a c x) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_realKummerU_nhdsGT_of_lt_one ha hc1)
  · exact tendsto_mul_realKummerU_one_nhdsGT ha
  · exact tendsto_mul_realKummerU_nhdsGT_of_lt_two ha hc1 hc

/-! ### 5. Large-Argument Decay and Half-Line Integrability -/

/-- Large-argument leading power asymptotic `x ^ a * realKummerU a c x → 1` as `x → +∞`. -/
theorem tendsto_rpow_mul_realKummerU_atTop {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ a * realKummerU a c x) atTop (𝓝 1) := by
  have hC := (Complex.continuous_re.continuousAt.tendsto.comp
    (Complex.tendsto_cpow_mul_kummerU_ofReal_atTop (a := (a : ℂ)) (by simpa using ha) (c : ℂ)))
  simp only [Complex.one_re] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  rw [← Complex.ofReal_cpow hx.le, ← ofReal_realKummerU, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exponentially damped power-weighted decay at `+∞` for `realKummerU a b (c * x)`. -/
theorem tendsto_rpow_mul_exp_neg_mul_realKummerU_atTop {δ c a : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (b α : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ α * Real.exp (-δ * x) * realKummerU a b (c * x)) atTop (𝓝 0) := by
  refine ((((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α - a) δ hδ).const_mul (c ^ (-a))).mul
    ((tendsto_rpow_mul_realKummerU_atTop ha b).comp (tendsto_id.const_mul_atTop hc))).congr'
    ?_).trans (by rw [mul_zero, zero_mul])
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  simp only [Function.comp_apply, id_eq, neg_mul]
  rw [show c ^ (-a) * (x ^ (α - a) * Real.exp (-(δ * x))) *
        ((c * x) ^ a * realKummerU a b (c * x)) =
      (x ^ (α - a) * (c ^ (-a) * (c * x) ^ a)) * Real.exp (-(δ * x)) *
        realKummerU a b (c * x) by ring,
    show c ^ (-a) * (c * x) ^ a = x ^ a by
      rw [Real.mul_rpow hc.le hx.le, ← mul_assoc, Real.rpow_neg hc.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hc a).ne', one_mul],
    ← Real.rpow_add hx, sub_add_cancel]
/-- Exponentially damped polynomial-moment decay at `+∞` for `realKummerU a b (c * x)`. -/
theorem tendsto_pow_mul_exp_neg_mul_realKummerU_atTop {δ c a : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (b : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-δ * x) * realKummerU a b (c * x)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_realKummerU_atTop hδ hc ha b (n : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_natCast]
private lemma continuousOn_rpow_exp_realKummerU {δ c a : ℝ}
    (hc : 0 < c) (ha : 0 < a) (b α : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (fun x : ℝ ↦ x ^ α * Real.exp (-δ * x) * realKummerU a b (c * x)) s :=
  ((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hs hx).ne').mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
    ((continuousOn_realKummerU_Ioi ha b).comp (continuous_const.mul continuous_id).continuousOn
      fun _ hx ↦ mul_pos hc (hs hx))
private lemma integrableOn_rpow_mul_exp_neg_mul_realKummerU_Ioi_of_one_lt {δ c a b α : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (hb : 1 < b) (hαb : b - 2 < α) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ α * Real.exp (-δ * x) * realKummerU a b (c * x)) (Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ α * Real.exp (-δ * x) * realKummerU a b (c * x)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (continuousOn_rpow_exp_realKummerU (δ := δ) hc ha b α Subset.rfl).aestronglyMeasurable
      measurableSet_Ioi
  have hIoc : IntegrableOn f (Ioc 0 1) := by
    let g : ℝ → ℝ := fun y ↦ y ^ (b - 1) * realKummerU a b y
    obtain ⟨ε, hε, hε_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_rpow_mul_realKummerU_nhdsGT ha hb) 1 zero_lt_one
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_id.rpow_const fun (y : ℝ) (hy : y ∈ Icc (min (ε / 2) c) c) ↦
        Or.inl (lt_of_lt_of_le (lt_min (half_pos hε) hc) hy.1).ne').mul
        ((continuousOn_realKummerU_Ioi ha b).mono fun _ hy ↦
          lt_of_lt_of_le (lt_min (half_pos hε) hc) hy.1) :
        ContinuousOn g (Icc (min (ε / 2) c) c))
    let C : ℝ := max (|Real.Gamma (b - 1) / Real.Gamma a| + 1) M₁
    have hg_bd : ∀ y ∈ Ioc 0 c, g y ≤ C := fun y hy ↦ by
      rcases lt_or_ge y (min (ε / 2) c) with hyr | hyr
      · have h1 : |g y - Real.Gamma (b - 1) / Real.Gamma a| < 1 := by
          simpa [Real.dist_eq] using hε_bd hy.1 (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
            exact hyr.trans_le ((min_le_left _ _).trans (half_lt_self hε).le))
        exact ((le_abs_self _).trans (by
          linarith [abs_sub_abs_le_abs_sub (g y) (Real.Gamma (b - 1) / Real.Gamma a)])).trans
          (le_max_left _ _)
      · exact ((le_abs_self _).trans (Real.norm_eq_abs (g y) ▸ hM₁ y ⟨hyr, hy.2⟩)).trans
          (le_max_right _ _)
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := α + 1 - b) (by linarith))).const_mul
      (C * c ^ (1 - b))).mono' (hf_meas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hcx : c * x ∈ Ioc 0 c := ⟨mul_pos hc hx0, mul_le_of_le_one_right hc.le hx.2⟩
    have hU_le : realKummerU a b (c * x) ≤ C * c ^ (1 - b) * x ^ (1 - b) := by
      have hpow : 0 < (c * x) ^ (b - 1) := Real.rpow_pos_of_pos hcx.1 _
      calc realKummerU a b (c * x) = g (c * x) * ((c * x) ^ (b - 1))⁻¹ := by
            dsimp only [g]; rw [mul_comm ((c * x) ^ (b - 1)), mul_assoc,
              mul_inv_cancel₀ hpow.ne', mul_one]
        _ ≤ C * ((c * x) ^ (b - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hg_bd _ hcx) (inv_nonneg.mpr hpow.le)
        _ = C * c ^ (1 - b) * x ^ (1 - b) := by
            rw [← Real.rpow_neg hcx.1.le, Real.mul_rpow hc.le hx0.le]; ring_nf
    have hexp : Real.exp (-δ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hU_pos : 0 ≤ realKummerU a b (c * x) := (realKummerU_pos ha hcx.1).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc f x ≤ x ^ α * 1 * (C * c ^ (1 - b) * x ^ (1 - b)) := by dsimp only [f]; gcongr
      _ = (C * c ^ (1 - b)) * x ^ (α + 1 - b) := by
          rw [mul_one, show x ^ α * (C * c ^ (1 - b) * x ^ (1 - b)) =
            C * c ^ (1 - b) * (x ^ α * x ^ (1 - b)) by ring, ← Real.rpow_add hx0,
            show α + (1 - b) = α + 1 - b by ring]
  have hIoi : IntegrableOn f (Ioi 1) := by
    let h : ℝ → ℝ := fun x ↦ x ^ (α + 2) * Real.exp (-δ * x) * realKummerU a b (c * x)
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_rpow_mul_exp_neg_mul_realKummerU_atTop hδ hc ha b (α + 2)) 1 zero_lt_one
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_rpow_exp_realKummerU (δ := δ) hc ha b (α + 2) (s := Icc 1 (max R₀ 1))
        fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
    let M : ℝ := max 1 M₀
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      M).mono' (hf_meas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hh_le : h x ≤ M := by
      rcases le_or_gt x (max R₀ 1) with hxR | hxR
      · exact ((le_abs_self _).trans (Real.norm_eq_abs (h x) ▸ hM₀ x ⟨hx.le, hxR⟩)).trans
          (le_max_right _ _)
      · have hdist := hR₀ x ((le_max_left R₀ 1).trans hxR.le)
        rw [Real.dist_eq, sub_zero] at hdist
        exact ((le_abs_self _).trans hdist.le).trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.exp_pos _).le) (realKummerU_pos ha (mul_pos hc hx0)).le)]
    calc f x = x ^ (-2 : ℝ) * h x := by
          dsimp only [f, h]
          rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hx0, show -2 + (α + 2) = α by ring]
      _ ≤ M * x ^ (-2 : ℝ) := by
          rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hh_le (Real.rpow_nonneg hx0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
/-- Half-line integrability of `x ^ α * exp (-δ * x) * realKummerU a b (c * x)` on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_realKummerU_Ioi {δ c a b α : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (hα : -1 < α) (hαb : b - 2 < α) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ α * Real.exp (-δ * x) * realKummerU a b (c * x)) (Ioi 0) := by
  rcases lt_or_ge 1 b with hb | hb
  · exact integrableOn_rpow_mul_exp_neg_mul_realKummerU_Ioi_of_one_lt hδ hc ha hb hαb
  · refine (integrableOn_rpow_mul_exp_neg_mul_realKummerU_Ioi_of_one_lt hδ hc ha
      (b := 1 + (α + 1) / 2) (α := α) (by linarith) (by linarith)).mono'
      ((continuousOn_rpow_exp_realKummerU (δ := δ) hc ha b α Subset.rfl).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hU := realKummerU_le_of_le ha (by linarith : b ≤ 1 + (α + 1) / 2) (mul_pos hc hx)
    have hpos : 0 < realKummerU a b (c * x) := realKummerU_pos ha (mul_pos hc hx)
    rw [Real.norm_of_nonneg (by positivity)]; gcongr
/-- Polynomial-moment integrability of `x ^ n * exp (-δ * x) * realKummerU a b (c * x)`. -/
theorem integrableOn_pow_mul_exp_neg_mul_realKummerU_Ioi {δ c a b : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (ha : 0 < a) (hb : b < 2) (n : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ n * Real.exp (-δ * x) * realKummerU a b (c * x)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_realKummerU_Ioi hδ hc ha (α := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
/-- Exponential-polynomial decay at `+∞` for `exp (s * x) * scriptU (c * x) p q` (`s < c`). -/
theorem tendsto_pow_mul_exp_mul_scriptU_atTop {c s p : ℝ}
    (hc : 0 < c) (hs : s < c) (hp : -1 < p) (q : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (s * x) * scriptU (c * x) p q) atTop (𝓝 0) := by
  refine (tendsto_pow_mul_exp_neg_mul_realKummerU_atTop (sub_pos.mpr hs)
    (by linarith : 0 < 2 * c) (by linarith : 0 < 1 + p) (2 + p + q) n).congr fun x ↦ ?_
  rw [scriptU_def, show 2 * (c * x) = 2 * c * x by ring,
    show Real.exp (-(c - s) * x) = Real.exp (s * x) * Real.exp (-(c * x)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
/-- Exponential-polynomial decay at `-∞` for `exp (s * x) * scriptV (c * x) q p` (`-c < s`). -/
theorem tendsto_pow_mul_exp_mul_scriptV_atBot {c s q : ℝ}
    (hc : 0 < c) (hs : -c < s) (hq : -1 < q) (p : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (s * x) * scriptV (c * x) q p) atBot (𝓝 0) := by
  refine (((tendsto_pow_mul_exp_mul_scriptU_atTop hc (by linarith : -s < c) hq p n).comp
    tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n)).congr' ?_ |>.trans (by rw [mul_zero])
  filter_upwards with x
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  simp only [Function.comp_apply, scriptV_eq_scriptU, neg_mul, mul_neg, neg_neg]
  rw [neg_eq_neg_one_mul x, mul_pow,
    show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * x ^ n * Real.exp (s * x) * scriptU (-(c * x)) q p) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x ^ n * Real.exp (s * x) * scriptU (-(c * x)) q p) by
      ring, hsign, one_mul]
/-- Power-weighted half-line integrability of `x ^ α * exp (s * x) * scriptU (c * x) p q`. -/
theorem integrableOn_rpow_mul_exp_mul_scriptU_Ioi {c s p q α : ℝ}
    (hc : 0 < c) (hs : s < c) (hp : -1 < p) (hα : -1 < α) (hαpq : p + q < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ α * Real.exp (s * x) * scriptU (c * x) p q) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_realKummerU_Ioi (sub_pos.mpr hs)
    (by linarith : 0 < 2 * c) (by linarith : 0 < 1 + p) (b := 2 + p + q) hα
    (by linarith)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [scriptU_def, show 2 * (c * x) = 2 * c * x by ring,
    show Real.exp (-(c - s) * x) = Real.exp (s * x) * Real.exp (-(c * x)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
/-- Polynomial-moment half-line integrability of `x ^ n * exp (s * x) * scriptU (c * x) p q`. -/
theorem integrableOn_pow_mul_exp_mul_scriptU_Ioi {c s p q : ℝ}
    (hc : 0 < c) (hs : s < c) (hp : -1 < p) (hpq : p + q < 0) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (s * x) * scriptU (c * x) p q) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_mul_scriptU_Ioi (q := q) hc hs hp (α := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
/-- Polynomial-moment half-line integrability of `x ^ n * exp (s * x) * scriptV (c * x) q p`. -/
theorem integrableOn_pow_mul_exp_mul_scriptV_Iio {c s q p : ℝ}
    (hc : 0 < c) (hs : -c < s) (hq : -1 < q) (hpq : p + q < 0) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (s * x) * scriptV (c * x) q p) (Iio 0) := by
  have hIoi : IntegrableOn
      (fun x : ℝ ↦ (-1 : ℝ) ^ n * (x ^ n * Real.exp (-s * x) * scriptU (c * x) q p))
      (Ioi (-(0 : ℝ))) := by
    rw [neg_zero]
    exact (integrableOn_pow_mul_exp_mul_scriptU_Ioi (q := p) hc (by linarith : -s < c) hq
      (by linarith) n).const_mul ((-1 : ℝ) ^ n)
  refine (hIoi.comp_neg_Iio (μ := volume) (c := 0)).congr_fun (fun x _ ↦ ?_) measurableSet_Iio
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  simp only [scriptV_eq_scriptU, mul_neg, neg_mul, neg_neg]
  rw [neg_eq_neg_one_mul x, mul_pow,
    show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * x ^ n * Real.exp (s * x) * scriptU (-(c * x)) q p) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x ^ n * Real.exp (s * x) * scriptU (-(c * x)) q p) by
      ring, hsign, one_mul]

/-! ### 6. Laplace Transform of Tricomi's `U` -/

private lemma integral_exp_neg_mul_realKummerU_eq_stieltjes {a c z : ℝ}
    (ha : 0 < a) (hc : c < 2) (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) * realKummerU a c u = (Real.Gamma a)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (c - a - 1) / (z + t) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ → ℝ → ℝ := fun t u ↦ Real.exp (-(z + t) * u) * t ^ (a - 1) * (1 + t) ^ (c - a - 1)
  have h_row : ∀ᵐ t ∂μ, Integrable (fun u ↦ H t u) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact ((integrableOn_exp_mul_Ioi (a := -(z + t)) (by linarith) 0).mul_const _).mul_const _
  have h_row_val : ∀ t ∈ Ioi (0 : ℝ),
      ∫ u in Ioi (0 : ℝ), ‖H t u‖ = t ^ (a - 1) * (1 + t) ^ (c - a - 1) / (z + t) := by
    intro t (ht : 0 < t)
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      Real.norm_of_nonneg (by dsimp only [H]; positivity)]
    dsimp only [H]; simp_rw [mul_assoc]
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq, one_div, div_eq_mul_inv, mul_comm (z + t)⁻¹]
  have hcol_dom : IntegrableOn
      (fun t : ℝ ↦ t ^ (a - 1) * (1 + t) ^ (c - a - 1) / (z + t)) (Ioi 0) := by
    refine ((TauCeti.integrableOn_rpow_mul_one_add_rpow ha
      (by linarith : 0 < 2 - c)).const_mul (min z 1)⁻¹).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv,
      show (1 + t) ^ (-(a + (2 - c))) = (1 + t) ^ (c - a - 1) * (1 + t)⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]; congr 1; ring]
    have hinv_le : (z + t)⁻¹ ≤ (min z 1)⁻¹ * (1 + t)⁻¹ := by
      rw [← mul_inv, inv_le_inv₀ (by positivity) (mul_pos (lt_min hz zero_lt_one) (by linarith))]
      nlinarith [min_le_left z 1, min_le_right z 1]
    calc t ^ (a - 1) * (1 + t) ^ (c - a - 1) * (z + t)⁻¹
        ≤ t ^ (a - 1) * (1 + t) ^ (c - a - 1) * ((min z 1)⁻¹ * (1 + t)⁻¹) := by gcongr
      _ = (min z 1)⁻¹ * (t ^ (a - 1) * ((1 + t) ^ (c - a - 1) * (1 + t)⁻¹)) := by ring
  have hH_prod : Integrable (Function.uncurry H) (μ.prod μ) :=
    (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).mpr ⟨h_row,
      hcol_dom.congr_fun_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                                exact (h_row_val t ht).symm)⟩
  rw [show ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) * realKummerU a c u =
        (Real.Gamma a)⁻¹ * ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H t u by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [realKummerU_eq_integral, ← mul_assoc, mul_comm (Real.exp (-z * u)), mul_assoc,
        ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [H]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 2; ring,
    ← integral_integral_swap hH_prod]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [← h_row_val t ht]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg (by linarith) _))).symm
/-- Laplace transform of `realKummerU` in convergent Euler hypergeometric form (`0 < z < 2`). -/
theorem integral_exp_neg_mul_realKummerU {a c z : ℝ}
    (ha : 0 < a) (hc : c < 2) (hz0 : 0 < z) (hz2 : z < 2) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) * realKummerU a c u =
      (Real.Gamma (2 - c) / Real.Gamma (2 + a - c)) *
        ordinaryHypergeometric 1 (2 - c) (2 + a - c) (1 - z) := by
  have hcov : ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (c - a - 1) / (z + t) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (1 - c) / (z * (1 - u) + u) := by
    rw [← show (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) by
          simpa using TauCeti.image_div_one_sub_Ioo (zero_lt_one : (0 : ℝ) < 1),
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hu.2)).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h1_eq : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp [h1u.ne']; ring
    have hstep : |((1 - u) ^ 2)⁻¹| •
          ((u / (1 - u)) ^ (a - 1) * (1 + u / (1 - u)) ^ (c - a - 1) / (z + u / (1 - u))) =
        (|((1 - u) ^ 2)⁻¹| • ((u / (1 - u)) ^ (a - 1) *
          (1 + u / (1 - u)) ^ (-(a + (2 - c))))) * ((1 + u / (1 - u)) / (z + u / (1 - u))) := by
      simp only [smul_eq_mul]
      rw [show (1 + u / (1 - u)) ^ (c - a - 1) =
        (1 + u / (1 - u)) * (1 + u / (1 - u)) ^ (-(a + (2 - c))) by
          nth_rw 2 [← Real.rpow_one (1 + u / (1 - u))]
          rw [← Real.rpow_add (by rw [h1_eq]; positivity)]; congr 1; ring]; ring
    rw [hstep, TauCeti.abs_deriv_smul_one_add_rpow a (2 - c) hu.2,
      show (1 + u / (1 - u)) / (z + u / (1 - u)) = (z * (1 - u) + u)⁻¹ by
        rw [h1_eq]; field_simp [h1u.ne'], show 2 - c - 1 = 1 - c by ring, div_eq_mul_inv]
  have href : ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (1 - c) / (z * (1 - u) + u) =
      ∫ s in (0 : ℝ)..1,
        s ^ (2 - c - 1) * (1 - s) ^ ((2 + a - c) - (2 - c) - 1) *
          (1 - (1 - z) * s) ^ (-1 : ℝ) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ s ^ (2 - c - 1) * (1 - s) ^ ((2 + a - c) - (2 - c) - 1) *
        (1 - (1 - z) * s) ^ (-1 : ℝ)) 1 (a := 0) (b := 1)
    rw [sub_zero, sub_self] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [sub_sub_cancel, show 2 - c - 1 = 1 - c by ring,
      show 2 + a - c - (2 - c) - 1 = a - 1 by ring, Real.rpow_neg_one,
      show 1 - (1 - z) * (1 - s) = z * (1 - s) + s by ring]; ring
  rw [integral_exp_neg_mul_realKummerU_eq_stieltjes ha hc hz0, hcov, href,
    ordinaryHypergeometric_symm,
    Real.ordinaryHypergeometric_eq_euler_integral (a := 2 - c) (b := 1) (c := 2 + a - c)
      (x := 1 - z) (by linarith) (by linarith) (by rw [abs_lt]; constructor <;> linarith),
    show 2 + a - c - (2 - c) = a by ring,
    show (Real.Gamma a)⁻¹ = (Real.Gamma (2 - c) / Real.Gamma (2 + a - c)) *
      (Real.Gamma (2 + a - c) / (Real.Gamma (2 - c) * Real.Gamma a)) by
        field_simp [(Real.Gamma_pos_of_pos ha).ne',
          (Real.Gamma_pos_of_pos (by linarith : 0 < 2 - c)).ne',
          (Real.Gamma_pos_of_pos (by linarith : 0 < 2 + a - c)).ne'], mul_assoc]
/-- Laplace transform of `realKummerU` in Pfaff-transformed form (`1 / 2 < z < 2`). -/
theorem integral_exp_neg_mul_realKummerU_pfaff {a c z : ℝ}
    (ha : 0 < a) (hc : c < 2) (hz1 : 1 / 2 < z) (hz2 : z < 2) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) * realKummerU a c u =
      (Real.Gamma (2 - c) / Real.Gamma (2 + a - c)) * z⁻¹ *
        ordinaryHypergeometric a 1 (2 + a - c) (1 - 1 / z) := by
  have hz0 : 0 < z := by linarith
  rw [integral_exp_neg_mul_realKummerU ha hc hz0 hz2,
    Real.ordinaryHypergeometric_pfaff_transform 1 (2 - c) (c := 2 + a - c)
      (fun n : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (x := 1 - z) (by linarith) (by linarith),
    sub_sub_cancel, Real.rpow_neg_one, show 2 + a - c - (2 - c) = a by ring,
    show (1 - z) / (1 - z - 1) = 1 - 1 / z by field_simp [hz0.ne']; ring,
    ordinaryHypergeometric_symm 1 a]; ring

end Papers.arxiv_2212_11949

end
