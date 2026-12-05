module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Michael Warnock, David A.
   Hague, "A Generalized Lerche-Newberger Formula", arXiv:2201.00630v1,
   https://arxiv.org/abs/2201.00630v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.AlternatingLogSeries
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Generalized Anger Functions and the Multi-Dimensional Lerche–Newberger Formula (Section 3)

Formalization of Section 3 (Eqs. (14)–(22) and Figure 1) of Parker Kuklinski, Michael Warnock,
and David A. Hague, "A Generalized Lerche-Newberger Formula", `arXiv:2201.00630`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `genBessel2D`, `summable_genBessel2D`: two-dimensional index `(1, 2)` generalized Bessel
  function `J_n(x, y)` (Eq. (14)) and its absolute summability.
* `genAngerPhase`, `genAngerIntegrand`, `genAngerNormIntegrand`, `genAnger`,
  `genAnger_two_zero_eq_genBessel2D`: generalized Anger function `A_α(x, y)` (Eq. (15)) and its
  reduction to `genBessel2D n x y` at integer order for `x = ![x₁, x₂], y = 0`.
* `genAnger_int_decay`, `genAnger_strip_decay_one`, `erratum_line138_nonint_counterexample`:
  arbitrary polynomial decay `O(|n|^{-k})` at integer orders, `O(1 / (1 + |n|))` strip decay
  along `α - γ n` for `γ ≠ 0`, and counterexamples refuting the literal line-138 `O(α^{-k})`
  claim for non-integer real and purely imaginary orders.
* `lercheNewberger_genAnger_fubini`, `lercheNewberger_genAnger_le_half`,
  `lercheNewberger_genAnger_hasSum_le_half`: Fubini/dominated-convergence interchange
  (Eqs. (17)–(18)) and the `0 ≤ γ ≤ 1 / 2` generalized Lerche–Newberger formula (Eq. (16)).
* `deltaPlus`, `deltaMinus`, `lercheNewberger_genAnger_doubleIntegral`,
  `erratum_eq22_counterexample`, `lercheNewberger_genAnger_gt_half`: triangle decomposition
  (Fig. 1), double-integral form (Eq. (21)), counterexample to the literal `exp(± 2 i π μ)`
  factors in Eq. (22), and the repaired Eq. (22) with `exp(± i π μ)` for `1 / 2 < γ ≤ 1`.
-/

public section

namespace Papers.arxiv_2201_00630

open Complex Filter MeasureTheory Set Topology
open scoped Asymptotics BigOperators ContDiff Interval

/-! ### 1. Generalized 2D Bessel Function and Generalized Anger Functions (Eqs. (14)–(15)) -/

/-- Two-dimensional index `(1, 2)` generalized Bessel function
`J_n(x, y) = ∑_{k ∈ ℤ} J_{n - 2k}(x) J_k(y)` (Eq. (14)). -/
noncomputable def genBessel2D (n : ℤ) (x y : ℂ) : ℂ :=
  ∑' k : ℤ, Complex.besselJ (n - 2 * k) x * Complex.besselJ k y

/-- Definitional expansion of `genBessel2D`. -/
theorem genBessel2D_def (n : ℤ) (x : ℂ) : genBessel2D n x = fun y ↦
    ∑' k : ℤ, Complex.besselJ (n - 2 * k) x * Complex.besselJ k y := by rfl

/-- Applied definitional expansion of `genBessel2D`. -/
@[simp] theorem genBessel2D_apply (n : ℤ) (x y : ℂ) : genBessel2D n x y =
    ∑' k : ℤ, Complex.besselJ (n - 2 * k) x * Complex.besselJ k y := by rfl

/-- Spatial trigonometric phase `∑_{k=1}^m (x_k sin(k θ) + y_k cos(k θ))` in Eq. (15). -/
noncomputable def genAngerPhase {m : ℕ} (x y : Fin m → ℂ) (θ : ℝ) : ℂ :=
  ∑ k : Fin m, (x k * (Real.sin (((k : ℝ) + 1) * θ) : ℂ) +
    y k * (Real.cos (((k : ℝ) + 1) * θ) : ℂ))

/-- Definitional expansion of `genAngerPhase`. -/
theorem genAngerPhase_def {m : ℕ} (x y : Fin m → ℂ) : genAngerPhase x y = fun θ ↦ ∑ k : Fin m,
    (x k * (Real.sin (((k : ℝ) + 1) * θ) : ℂ) +
      y k * (Real.cos (((k : ℝ) + 1) * θ) : ℂ)) := by rfl

/-- Applied definitional expansion of `genAngerPhase`. -/
theorem genAngerPhase_apply {m : ℕ} (x y : Fin m → ℂ) (θ : ℝ) : genAngerPhase x y θ =
    ∑ k : Fin m, (x k * (Real.sin (((k : ℝ) + 1) * θ) : ℂ) +
      y k * (Real.cos (((k : ℝ) + 1) * θ) : ℂ)) := by rfl

/-- Zero parameters give zero spatial phase. -/
@[simp] theorem genAngerPhase_zero {m : ℕ} (θ : ℝ) : genAngerPhase (0 : Fin m → ℂ) 0 θ = 0 := by
  simp [genAngerPhase_apply]

/-- Unnormalized integrand `exp(i (α θ - genAngerPhase x y θ))` of the generalized Anger
function (Eq. (15)). -/
noncomputable def genAngerIntegrand {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (α * (θ : ℂ) - genAngerPhase x y θ))

/-- Definitional expansion of `genAngerIntegrand`. -/
theorem genAngerIntegrand_def {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) : genAngerIntegrand α x y =
    fun θ : ℝ ↦ Complex.exp (Complex.I * (α * (θ : ℂ) - genAngerPhase x y θ)) := by rfl

/-- Applied definitional expansion of `genAngerIntegrand`. -/
@[simp] theorem genAngerIntegrand_apply {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) (θ : ℝ) :
    genAngerIntegrand α x y θ =
      Complex.exp (Complex.I * (α * (θ : ℂ) - genAngerPhase x y θ)) := by rfl

/-- Normalized `2π`-weighted integrand `p_α(θ) = (2π)⁻¹ exp(i (α θ - genAngerPhase x y θ))`. -/
noncomputable def genAngerNormIntegrand {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) (θ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand α x y θ

/-- Definitional expansion of `genAngerNormIntegrand`. -/
theorem genAngerNormIntegrand_def {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    genAngerNormIntegrand α x y = fun θ ↦
      (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand α x y θ := by rfl

/-- Applied definitional expansion of `genAngerNormIntegrand`. -/
theorem genAngerNormIntegrand_apply {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) (θ : ℝ) :
    genAngerNormIntegrand α x y θ =
      (2 * (Real.pi : ℂ))⁻¹ * genAngerIntegrand α x y θ := by rfl

/-- Generalized Anger function `A_α(x, y)` of complex order `α` (Eq. (15)). -/
noncomputable def genAnger {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand α x y θ

/-- Definitional expansion of `genAnger`. -/
theorem genAnger_def {m : ℕ} (α : ℂ) (x : Fin m → ℂ) : genAnger α x = fun y ↦
    (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand α x y θ := by rfl

/-- Applied definitional expansion of `genAnger`. -/
theorem genAnger_apply {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) : genAnger α x y =
    (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand α x y θ := by rfl

/-- Integral representation of `genAnger α x y` using the normalized integrand
`genAngerNormIntegrand`. -/
theorem genAnger_eq_integral_normIntegrand {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    genAnger α x y = ∫ θ in (-Real.pi)..Real.pi, genAngerNormIntegrand α x y θ := by
  rw [genAnger_apply, ← intervalIntegral.integral_const_mul]; rfl

private lemma genAngerNormIntegrand_add {m : ℕ} (α δ : ℂ) (x y : Fin m → ℂ) (θ : ℝ) :
    genAngerNormIntegrand (α + δ) x y θ =
      Complex.exp (Complex.I * δ * θ) * genAngerNormIntegrand α x y θ := by
  rw [genAngerNormIntegrand_apply, genAngerNormIntegrand_apply, genAngerIntegrand_apply,
    genAngerIntegrand_apply, show Complex.I * ((α + δ) * (θ : ℂ) - genAngerPhase x y θ) =
      Complex.I * δ * θ + Complex.I * (α * (θ : ℂ) - genAngerPhase x y θ) by ring,
    Complex.exp_add]; ring

private lemma genAngerNormIntegrand_sub {m : ℕ} (α δ : ℂ) (x y : Fin m → ℂ) (θ : ℝ) :
    genAngerNormIntegrand (α - δ) x y θ =
      Complex.exp (-Complex.I * δ * θ) * genAngerNormIntegrand α x y θ := by
  simpa [sub_eq_add_neg, neg_mul] using genAngerNormIntegrand_add α (-δ) x y θ

/-! ### 2. Smoothness, Periodicity, Decay Properties, and Line 138 Erratum -/

private lemma genAngerPhase_add_two_pi {m : ℕ} (x y : Fin m → ℂ) (θ : ℝ) :
    genAngerPhase x y (θ + 2 * Real.pi) = genAngerPhase x y θ := by
  simp only [genAngerPhase_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((k : ℝ) + 1) * (θ + 2 * Real.pi) =
      ((k : ℝ) + 1) * θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

private lemma contDiff_genAngerPhase {m : ℕ} (x y : Fin m → ℂ) :
    ContDiff ℝ ∞ (genAngerPhase x y) := by
  have hfn : genAngerPhase x y = fun θ ↦ ∑ k : Fin m,
      (x k * (Complex.ofRealCLM (Real.sin (((k : ℝ) + 1) * θ))) +
        y k * (Complex.ofRealCLM (Real.cos (((k : ℝ) + 1) * θ)))) := by ext θ; rfl
  rw [hfn]; refine ContDiff.sum fun k _ ↦ ContDiff.add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))

private lemma continuous_genAngerPhase {m : ℕ} (x y : Fin m → ℂ) :
    Continuous (genAngerPhase x y) := (contDiff_genAngerPhase x y).continuous

private lemma continuous_cexp_mul_real (a : ℂ) : Continuous fun θ : ℝ ↦ Complex.exp (a * θ) :=
  Complex.continuous_exp.comp' (continuous_const.mul Complex.continuous_ofReal)

private lemma continuous_genAngerIntegrand {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    Continuous (genAngerIntegrand α x y) := by
  rw [genAngerIntegrand_def]; exact Complex.continuous_exp.comp' (continuous_const.mul
    ((continuous_const.mul Complex.continuous_ofReal).sub (continuous_genAngerPhase x y)))

private lemma continuous_genAngerNormIntegrand {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) :
    Continuous (genAngerNormIntegrand α x y) := by
  rw [genAngerNormIntegrand_def]; exact continuous_const.mul (continuous_genAngerIntegrand α x y)

private lemma periodic_deriv_of_periodic {g : ℝ → ℂ} (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (θ : ℝ) : deriv g (θ + 2 * Real.pi) = deriv g θ := by
  rw [← deriv_comp_add_const g (2 * Real.pi) θ]; congr 1; exact funext hper

private lemma cexp_I_int_pi_eq (n : ℤ) :
    Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma cexp_I_int_neg_pi_eq (n : ℤ) :
    Complex.exp (Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ n := by
  rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, cexp_I_int_pi_eq]
  exact inv_eq_of_mul_eq_one_right (by rw [← mul_zpow]; simp)

private lemma hasDerivAt_cexp_mul_real (a : ℂ) (θ : ℝ) : HasDerivAt
    (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (a * Complex.exp (a * (θ : ℂ))) θ :=
  ((Complex.hasDerivAt_exp _).comp θ
    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul a)).congr_deriv (by ring)

private lemma integral_cexp_mul_real_eq (a b : ℝ) {c : ℂ} (hc : c ≠ 0) :
    ∫ θ in a..b, Complex.exp (c * (θ : ℂ)) =
      c⁻¹ * (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) := by
  have hderiv : ∀ θ ∈ [[a, b]],
      HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (θ : ℂ))) θ := fun θ _ ↦
    ((hasDerivAt_cexp_mul_real c θ).const_mul c⁻¹).congr_deriv
      (by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_cexp_mul_real c).intervalIntegrable a b)]; ring

private lemma norm_two_pi_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

private lemma integral_cexp_I_mul_eq_ibp {ζ : ℂ} (hζ : ζ ≠ 0) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * g θ =
      (Complex.I * ζ)⁻¹ * (Complex.exp (Complex.I * ζ * Real.pi) * g Real.pi -
        Complex.exp (Complex.I * ζ * ((-Real.pi : ℝ) : ℂ)) * g (-Real.pi) -
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * deriv g θ) := by
  have hc : Complex.I * ζ ≠ 0 := mul_ne_zero Complex.I_ne_zero hζ
  let u : ℝ → ℂ := fun θ ↦ (Complex.I * ζ)⁻¹ * Complex.exp (Complex.I * ζ * θ)
  have hu : ∀ θ ∈ [[-Real.pi, Real.pi]], HasDerivAt u (Complex.exp (Complex.I * ζ * θ)) θ :=
    fun θ _ ↦ ((hasDerivAt_cexp_mul_real (Complex.I * ζ) θ).const_mul _).congr_deriv
      (by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun θ _ ↦ (hg.differentiable (by simp)).differentiableAt.hasDerivAt)
    ((continuous_cexp_mul_real (Complex.I * ζ)).intervalIntegrable _ _)
    ((hg.continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [show ∫ θ in (-Real.pi)..Real.pi, u θ * deriv g θ = (Complex.I * ζ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * deriv g θ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [u]; ring] at hibp
  have hrev : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * g θ =
      u Real.pi * g Real.pi - u (-Real.pi) * g (-Real.pi) - (Complex.I * ζ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * deriv g θ :=
    eq_sub_iff_add_eq.mpr (by rw [hibp]; ring)
  rw [hrev]; dsimp [u]; ring

private lemma integral_cexp_I_int_mul_periodic (n : ℤ) (hn : n ≠ 0) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * θ) * g θ =
      -(Complex.I * (n : ℂ))⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * θ) * deriv g θ := by
  rw [integral_cexp_I_mul_eq_ibp (Int.cast_ne_zero.mpr hn) hg,
    show g Real.pi = g (-Real.pi) by
      simpa [show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring] using hper (-Real.pi),
    cexp_I_int_pi_eq, cexp_I_int_neg_pi_eq]; ring

private lemma norm_integral_cexp_I_int_mul_periodic_le (n : ℤ) (hn : n ≠ 0) :
    ∀ (k : ℕ) {g : ℝ → ℂ}, ContDiff ℝ ∞ g → (∀ θ, g (θ + 2 * Real.pi) = g θ) →
      ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * θ) * g θ‖ ≤
        (∫ θ in (-Real.pi)..Real.pi, ‖iteratedDeriv k g θ‖) / (|n| : ℝ) ^ k
  | 0, g, hg, _ => by
    simp only [iteratedDeriv_zero, pow_zero, div_one]
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
      (intervalIntegral.integral_mono_on hle
        (((continuous_cexp_mul_real (Complex.I * n)).mul hg.continuous).norm.intervalIntegrable
          _ _) (hg.continuous.norm.intervalIntegrable _ _) fun θ _ ↦ by
          rw [norm_mul, show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  | k + 1, g, hg, hper => by
    rw [integral_cexp_I_int_mul_periodic n hn hg hper, norm_mul, norm_neg, norm_inv, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_intCast]
    have ih := norm_integral_cexp_I_int_mul_periodic_le n hn k (contDiff_infty_iff_deriv.mp hg).2
      (periodic_deriv_of_periodic hper)
    simp_rw [← iteratedDeriv_succ'] at ih
    have hnpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
      (by rw [pow_succ']; field_simp [hnpos.ne'])

private lemma contDiff_cexp_neg_I_genAngerPhase {m : ℕ} (x y : Fin m → ℂ) :
    ContDiff ℝ ∞ fun θ ↦ Complex.exp (-Complex.I * genAngerPhase x y θ) :=
  (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ |>.comp
    (contDiff_const.mul (contDiff_genAngerPhase x y))

/-- Explicit `O(|n|^{-k})` norm bound for integer-order generalized Anger functions. -/
theorem genAnger_int_norm_le {m : ℕ} (x y : Fin m → ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → ‖genAnger (n : ℂ) x y‖ ≤ C / (|n| : ℝ) ^ k := by
  let ψ : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * genAngerPhase x y θ)
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_cexp_neg_I_genAngerPhase x y
  let I : ℝ := ∫ θ in (-Real.pi)..Real.pi, ‖iteratedDeriv k ψ θ‖
  refine ⟨(2 * Real.pi)⁻¹ * I, mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ norm_nonneg _),
    fun n hn ↦ ?_⟩
  rw [genAnger_apply, norm_mul, norm_two_pi_inv,
    show ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand (n : ℂ) x y θ =
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * θ) * ψ θ from
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [ψ]; rw [genAngerIntegrand_apply, ← Complex.exp_add]; congr 1; ring]
  have hb := norm_integral_cexp_I_int_mul_periodic_le n hn k hψ_cd fun θ ↦ by
    dsimp [ψ]; rw [genAngerPhase_add_two_pi]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- Arbitrary polynomial decay `A_n(x, y) = O(|n|^{-k})` for integer orders `n : ℤ`. -/
theorem genAnger_int_decay {m : ℕ} (x y : Fin m → ℂ) (k : ℕ) :
    (fun n : ℤ ↦ genAnger (n : ℂ) x y) =O[Filter.cocompact ℤ] fun n : ℤ ↦ ((n : ℝ) ^ k)⁻¹ := by
  obtain ⟨C, _, hC⟩ := genAnger_int_norm_le x y k
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [(isCompact_singleton (x := (0 : ℤ))).compl_mem_cocompact] with n hn
  rw [Real.norm_eq_abs, abs_inv, abs_pow]; simpa [div_eq_mul_inv] using hC n hn

private lemma norm_genAngerPhase_le {m : ℕ} (x y : Fin m → ℂ) (θ : ℝ) :
    ‖genAngerPhase x y θ‖ ≤ ∑ k : Fin m, (‖x k‖ + ‖y k‖) := by
  rw [genAngerPhase_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_add_le _ _).trans
    (add_le_add ?_ ?_)) <;>
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    first | exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
          | exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

private lemma norm_genAngerIntegrand_le {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi) : ‖genAngerIntegrand α x y θ‖ ≤
      Real.exp (|α.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖)) := by
  rw [genAngerIntegrand_apply, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  rw [show (Complex.I * (α * (θ : ℂ) - genAngerPhase x y θ)).re =
      -α.im * θ + (genAngerPhase x y θ).im by simp [Complex.mul_re]; ring]
  have h1 : -α.im * θ ≤ |α.im| * Real.pi := (le_abs_self _).trans
    (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _))
  have h2 : (genAngerPhase x y θ).im ≤ ∑ k : Fin m, (‖x k‖ + ‖y k‖) :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_genAngerPhase_le x y θ))
  linarith

private lemma norm_genAngerNormIntegrand_le {m : ℕ} (α : ℂ) (x y : Fin m → ℂ) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi) : ‖genAngerNormIntegrand α x y θ‖ ≤
      (2 * Real.pi)⁻¹ * Real.exp (|α.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖)) := by
  rw [genAngerNormIntegrand_apply, norm_mul, norm_two_pi_inv]
  exact mul_le_mul_of_nonneg_left (norm_genAngerIntegrand_le α x y hθ) (by positivity)

private lemma norm_genAnger_uniform_strip {m : ℕ} (α : ℂ) (γ : ℝ) (x y : Fin m → ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖genAnger (α - (γ : ℂ) * n) x y‖ ≤ M := by
  let K : ℝ := Real.exp (|α.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖))
  refine ⟨K, (Real.exp_pos _).le, fun n ↦ ?_⟩
  rw [genAnger_apply, norm_mul, norm_two_pi_inv]
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hint := (intervalIntegral.norm_integral_le_integral_norm hle).trans
    (intervalIntegral.integral_mono_on hle
      ((continuous_genAngerIntegrand _ x y).norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := K)) fun θ hθ ↦
        (norm_genAngerIntegrand_le (α - (γ : ℂ) * n) x y
          (abs_le.mpr ⟨hθ.1, hθ.2⟩)).trans_eq (by dsimp [K]; simp [Complex.mul_im]))
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- Explicit `O(1 / (1 + |n|))` strip decay along `α - γ * n` for any `α : ℂ` and `γ ≠ 0`. -/
theorem genAnger_strip_norm_le {m : ℕ} (α : ℂ) {γ : ℝ} (hγ : γ ≠ 0) (x y : Fin m → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖genAnger (α - (γ : ℂ) * n) x y‖ ≤ C / (1 + |(n : ℝ)|) := by
  obtain ⟨M, hM0, hM⟩ := norm_genAnger_uniform_strip α γ x y
  let ψ : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * genAngerPhase x y θ)
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_cexp_neg_I_genAngerPhase x y
  let Bψ : ℝ := Real.exp (∑ k : Fin m, (‖x k‖ + ‖y k‖))
  have hψ_bd : ∀ θ : ℝ, ‖ψ θ‖ ≤ Bψ := fun θ ↦ by
    dsimp [ψ, Bψ]; rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    rw [show (-Complex.I * genAngerPhase x y θ).re = (genAngerPhase x y θ).im by simp]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_genAngerPhase_le x y θ))
  let D : ℝ := ∫ θ in (-Real.pi)..Real.pi, ‖deriv ψ θ‖
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun _ _ ↦ norm_nonneg _
  let E : ℝ := Real.exp (|α.im| * Real.pi)
  let Bnum : ℝ := (2 * Real.pi)⁻¹ * (2 * E * Bψ + E * D)
  let N₀ : ℝ := (2 * ‖α‖ + |γ|) / |γ| + 1
  let C : ℝ := max (M * (1 + N₀)) (Bnum * (2 / |γ|))
  refine ⟨C, le_max_of_le_left (mul_nonneg hM0 (by positivity)), fun n ↦ ?_⟩
  by_cases hn_small : |(n : ℝ)| ≤ N₀
  · exact (hM n).trans ((le_div_iff₀ (by positivity : 0 < 1 + |(n : ℝ)|)).mpr
      ((mul_le_mul_of_nonneg_left (by linarith) hM0).trans (le_max_left _ _)))
  · let ζ : ℂ := α - (γ : ℂ) * n
    have hζ_lb : |γ| / 2 * (1 + |(n : ℝ)|) ≤ ‖ζ‖ := by
      have hγn : 2 * ‖α‖ + |γ| < |γ| * |(n : ℝ)| :=
        (div_lt_iff₀' (abs_pos.mpr hγ)).mp (by linarith [lt_of_not_ge hn_small])
      have h := norm_sub_norm_le ((γ : ℂ) * n) α
      rw [show ((γ : ℂ) * n) - α = -ζ by simp [ζ], norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_intCast] at h; linarith
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hζ_lb).ne'
    have hcexp_bd : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        ‖Complex.exp (Complex.I * ζ * θ)‖ ≤ E := fun θ hθ ↦ by
      rw [Complex.norm_exp, show (Complex.I * ζ * (θ : ℂ)).re = -α.im * θ by
        simp [ζ, Complex.mul_re] ]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hθ.1, hθ.2⟩)
          (abs_nonneg _)))
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    have hi1 : IntervalIntegrable (fun θ ↦ ‖Complex.exp (Complex.I * ζ * θ) * deriv ψ θ‖)
        volume (-Real.pi) Real.pi := ((continuous_cexp_mul_real (Complex.I * ζ)).mul
      (hψ_cd.continuous_deriv (by simp))).norm.intervalIntegrable _ _
    have hint_le :
        ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * deriv ψ θ‖ ≤ E * D := by
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans
        ((intervalIntegral.integral_mono_on hle hi1 (((hψ_cd.continuous_deriv
          (by simp)).intervalIntegrable (μ := volume) _ _).norm.const_mul E)
          fun θ hθ ↦ ?_).trans_eq (intervalIntegral.integral_const_mul _ _))
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hcexp_bd θ hθ) (norm_nonneg _)
    have hint_eq : ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand ζ x y θ =
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * ψ θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [ψ]; rw [genAngerIntegrand_apply, ← Complex.exp_add]; congr 1; ring
    have hb (t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
        ‖Complex.exp (Complex.I * ζ * t) * ψ t‖ ≤ E * Bψ :=
      (norm_mul _ _).trans_le (mul_le_mul (hcexp_bd t ht) (hψ_bd t) (norm_nonneg _)
        (by positivity))
    have hsub : ‖Complex.exp (Complex.I * ζ * Real.pi) * ψ Real.pi -
          Complex.exp (Complex.I * ζ * ((-Real.pi : ℝ) : ℂ)) * ψ (-Real.pi) -
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ζ * θ) * deriv ψ θ‖ ≤
        2 * E * Bψ + E * D :=
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hb Real.pi ⟨hle, le_rfl⟩) (hb (-Real.pi) ⟨le_rfl, hle⟩))) hint_le)).trans_eq
        (by ring)
    have hgen_le : ‖genAnger ζ x y‖ ≤ Bnum / ‖ζ‖ := by
      rw [genAnger_apply, hint_eq, integral_cexp_I_mul_eq_ibp hζ_ne hψ_cd, norm_mul, norm_mul,
        norm_two_pi_inv, norm_inv, norm_mul, Complex.norm_I, one_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr
        (norm_nonneg _))) (by positivity)).trans_eq (by dsimp [Bnum]; ring)
    refine (hgen_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      hζ_lb)).trans ?_
    rw [show Bnum / (|γ| / 2 * (1 + |(n : ℝ)|)) = (Bnum * (2 / |γ|)) / (1 + |(n : ℝ)|) by
      field_simp [abs_ne_zero.mpr hγ, (by positivity : (0 : ℝ) < 1 + |(n : ℝ)|)] ]
    gcongr; exact le_max_right _ _

/-- `O(1 / (1 + |n|))` strip decay along `α - γ * n` for arbitrary `α : ℂ` and `γ ≠ 0`. -/
theorem genAnger_strip_decay_one {m : ℕ} (α : ℂ) {γ : ℝ} (hγ : γ ≠ 0) (x y : Fin m → ℂ) :
    (fun n : ℤ ↦ genAnger (α - (γ : ℂ) * n) x y) =O[Filter.cocompact ℤ]
      fun n : ℤ ↦ (1 + |(n : ℝ)|)⁻¹ := by
  obtain ⟨C, _, hC⟩ := genAnger_strip_norm_le α hγ x y
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + |(n : ℝ)|))]
  simpa [div_eq_mul_inv] using hC n

/-- Explicit `O(1 / (1 + |n|))` strip decay along `β + γ * n` for any `β : ℂ` and `γ ≠ 0`. -/
theorem genAnger_strip_norm_le_add {m : ℕ} (β : ℂ) {γ : ℝ} (hγ : γ ≠ 0) (x y : Fin m → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖genAnger (β + (γ : ℂ) * n) x y‖ ≤ C / (1 + |(n : ℝ)|) := by
  obtain ⟨C, hC0, hC⟩ := genAnger_strip_norm_le β (neg_ne_zero.mpr hγ) x y
  exact ⟨C, hC0, fun n ↦ by
    simpa [show β - ((-γ : ℝ) : ℂ) * n = β + (γ : ℂ) * n by push_cast; ring] using hC n⟩

private lemma csin_eq_sub_exp_div (z : ℂ) : Complex.sin z =
    (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / (2 * Complex.I) := by
  rw [Complex.sin, eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    show -z * Complex.I = -Complex.I * z by ring, show z * Complex.I = Complex.I * z by ring]
  linear_combination (Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z)) * Complex.I_sq

/-- Closed form of `genAnger α 0 0` for `α ≠ 0`: `A_α(0, 0) = sin(π α) / (π α)`. -/
theorem genAnger_zero_zero_of_ne_zero {m : ℕ} {α : ℂ} (hα : α ≠ 0) :
    genAnger α (0 : Fin m → ℂ) 0 = Complex.sin (Real.pi * α) / (Real.pi * α) := by
  have hc : Complex.I * α ≠ 0 := mul_ne_zero Complex.I_ne_zero hα
  rw [genAnger_apply, show ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand α (0 : Fin m → ℂ) 0 θ =
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * α * θ) from
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [genAngerIntegrand_apply, genAngerPhase_zero, sub_zero, mul_assoc],
    integral_cexp_mul_real_eq (-Real.pi) Real.pi hc, csin_eq_sub_exp_div,
    show Complex.I * ((Real.pi : ℂ) * α) = Complex.I * α * Real.pi by ring,
    show -Complex.I * ((Real.pi : ℂ) * α) = Complex.I * α * ((-Real.pi : ℝ) : ℂ) by
      push_cast; ring]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hc]

/-- At `α = 0`, `genAnger 0 0 0 = 1`. -/
@[simp] theorem genAnger_zero_zero_zero {m : ℕ} : genAnger 0 (0 : Fin m → ℂ) 0 = 1 := by
  rw [genAnger_apply, show ∫ θ in (-Real.pi)..Real.pi, genAngerIntegrand 0 (0 : Fin m → ℂ) 0 θ =
        ∫ _ in (-Real.pi)..Real.pi, (1 : ℂ) from
      intervalIntegral.integral_congr fun θ _ ↦ by simp,
    intervalIntegral.integral_const, Complex.real_smul, mul_one,
    show (Real.pi - -Real.pi : ℝ) = 2 * Real.pi by ring, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- At integer order `n : ℤ`, `genAnger (n : ℂ) 0 0` equals `1` if `n = 0` and `0` otherwise. -/
theorem genAnger_int_zero_zero {m : ℕ} (n : ℤ) :
    genAnger (n : ℂ) (0 : Fin m → ℂ) 0 = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · rw [genAnger_zero_zero_of_ne_zero (Int.cast_ne_zero.mpr hn),
      show (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * Real.pi by ring, Complex.sin_int_mul_pi,
      zero_div]

/-- Exact value at half-integer order: `A_{n + 1/2}(0, 0) = (-1)^n / (π (n + 1/2))`. -/
theorem genAnger_half_int_zero {m : ℕ} (n : ℤ) :
    genAnger (((n : ℝ) + 1 / 2 : ℝ) : ℂ) (0 : Fin m → ℂ) 0 =
      (-1 : ℂ) ^ n / (Real.pi * ((n : ℂ) + 1 / 2)) := by
  have h2 : ((2 * n + 1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hα : (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast fun (h : (n : ℝ) + 1 / 2 = 0) ↦ h2 (by push_cast; linarith)
  rw [genAnger_zero_zero_of_ne_zero hα]; push_cast
  rw [show (Real.pi : ℂ) * ((n : ℂ) + 1 / 2) = (n : ℂ) * Real.pi + Real.pi / 2 by ring,
    Complex.sin_add, Complex.sin_int_mul_pi, zero_mul, zero_add, Complex.sin_pi_div_two, mul_one,
    show Complex.cos ((n : ℂ) * Real.pi) = ((Real.cos ((n : ℝ) * Real.pi) : ℝ) : ℂ) by
      rw [Complex.ofReal_cos]; push_cast; rfl, Real.cos_int_mul_pi]
  push_cast; ring

/-- Exact value along the imaginary axis for `t ≠ 0`: `A_{i t}(0, 0) = sinh(π t) / (π t)`. -/
theorem genAnger_imag_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0) :
    genAnger (Complex.I * t) (0 : Fin m → ℂ) 0 =
      ((Real.sinh (Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) := by
  rw [genAnger_zero_zero_of_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr ht)), show (Real.pi : ℂ) * (Complex.I * t) =
        ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_mul_I, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sinh]
  push_cast; field_simp [Complex.I_ne_zero]

/-- Counterexample refuting the literal line-138 claim that `A_α(x, y) = O(α^{-k})` for all
`k > 0` as `|α| → ∞`:
1. Along half-integers `α_n = n + 1/2`, `A_{n+1/2}(0, 0) = (-1)^n / (π (n + 1/2))` fails
   `O(|α|^{-2})` as `|α| → ∞`.
2. Along the imaginary axis `α = i t`, `A_{i t}(0, 0) = sinh(π t) / (π t)` grows without bound
   (`Tendsto ... atTop atTop`) as `t → ∞`. -/
theorem erratum_line138_nonint_counterexample (m : ℕ) :
    (∀ n : ℤ, genAnger (((n : ℝ) + 1 / 2 : ℝ) : ℂ) (0 : Fin m → ℂ) 0 =
        (-1 : ℂ) ^ n / (Real.pi * ((n : ℂ) + 1 / 2))) ∧
      (¬ ((fun α : ℂ ↦ genAnger α (0 : Fin m → ℂ) 0) =O[Filter.cocompact ℂ]
        fun α : ℂ ↦ (‖α‖ ^ 2)⁻¹)) ∧
      (∀ {t : ℝ}, t ≠ 0 →
        genAnger (Complex.I * t) (0 : Fin m → ℂ) 0 =
          ((Real.sinh (Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖genAnger (Complex.I * t) (0 : Fin m → ℂ) 0‖)
        Filter.atTop Filter.atTop := by
  refine ⟨fun n ↦ genAnger_half_int_zero n, ?_, fun ht ↦ genAnger_imag_zero ht, ?_⟩
  · rintro hbigO; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbigO
    obtain ⟨K, hK_comp, hK⟩ := Filter.mem_cocompact.mp hC
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
    let n : ℕ := Nat.ceil (max (max R 0) (Real.pi * |C| + 1))
    let α : ℂ := (((n : ℝ) + 1 / 2 : ℝ) : ℂ)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
    have hnorm : ‖α‖ = (n : ℝ) + 1 / 2 := by
      dsimp [α]; rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hceil : max (max R 0) (Real.pi * |C| + 1) ≤ (n : ℝ) := Nat.le_ceil _
    have hα_nK : α ∉ K := fun hm ↦ by
      have hb : ‖α‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
      linarith [(le_max_left R 0).trans ((le_max_left _ _).trans hceil)]
    have hbound : ‖genAnger α (0 : Fin m → ℂ) 0‖ ≤ C * ‖(‖α‖ ^ 2)⁻¹‖ := hK hα_nK
    rw [hnorm, show α = ((((n : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) by dsimp [α]; push_cast; rfl,
      genAnger_half_int_zero (n : ℤ), norm_div, zpow_natCast, norm_pow, norm_neg, norm_one,
      one_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show (((n : ℤ) : ℂ) + 1 / 2) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div,
      Real.norm_of_nonneg (by positivity)] at hbound
    have hne1 : ((n : ℝ) + 1 / 2) ^ 2 ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1 / 2) / Real.pi ≤ C := by
      rw [show ((n : ℝ) + 1 / 2) / Real.pi = (Real.pi * ((n : ℝ) + 1 / 2))⁻¹ *
          ((n : ℝ) + 1 / 2) ^ 2 by field_simp [hne1, Real.pi_ne_zero] ]
      exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq (by field_simp [hne1])
    linarith [(div_le_iff₀' Real.pi_pos).mp h2,
      (le_max_right (max R 0) (Real.pi * |C| + 1)).trans hceil,
      mul_le_mul_of_nonneg_left (le_abs_self C) Real.pi_pos.le]
  · rw [Filter.tendsto_atTop_atTop]; refine fun B ↦ ⟨max 1 (4 * max B 0 / Real.pi), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have hu_pos : 0 < Real.pi * t := by nlinarith [Real.pi_gt_three]
    have hexp_sq : 1 + Real.pi * t + (Real.pi * t) ^ 2 / 2 ≤ Real.exp (Real.pi * t) := by
      simpa [Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv, mul_comm] using
        Real.sum_le_exp_of_nonneg hu_pos.le 3
    have hexp_neg : Real.exp (-(Real.pi * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdiv_ge : Real.pi * t / 4 ≤ Real.sinh (Real.pi * t) / (Real.pi * t) :=
      (le_div_iff₀ hu_pos).mpr (by rw [Real.sinh_eq]; nlinarith [Real.pi_gt_three, ht1])
    rw [genAnger_imag_zero (by linarith : t ≠ 0), Complex.norm_real,
      Real.norm_of_nonneg (le_trans (by positivity) hdiv_ge)]
    have hB := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans ht) Real.pi_pos.le
    rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hB; exact (le_max_left B 0).trans (by linarith)

private lemma genAnger_one_zero_eq_besselJ (n : ℤ) (z : ℂ) :
    genAnger (n : ℂ) ![z] 0 = Complex.besselJ n z := by
  rw [Complex.besselJ_int_eq_integral, genAnger_apply]; congr 1
  have hcomp := (intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ : ℝ ↦ Complex.exp (Complex.I * (z * (Real.sin θ : ℂ) - (n : ℂ) * θ)))).symm
  rw [neg_neg] at hcomp; rw [hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [genAngerIntegrand_apply, genAngerPhase_apply, Fin.sum_univ_one]
  simp [Real.sin_neg, Complex.ofReal_neg]; congr 1; ring

private lemma summable_norm_besselJ_int (z : ℂ) : Summable fun n : ℤ ↦ ‖Complex.besselJ n z‖ := by
  obtain ⟨C, _, hC⟩ := genAnger_int_norm_le (![z] : Fin 1 → ℂ) 0 2
  have hp : Summable fun n : ℤ ↦ C / (n : ℝ) ^ 2 + (if n = 0 then ‖Complex.besselJ 0 z‖ else 0) :=
    ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left C |>.congr fun n ↦ by ring).add
      (summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn ↦ by simp at hn; simp [hn])
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, add_zero]; rw [← genAnger_one_zero_eq_besselJ]
    simpa [sq_abs] using hC n hn

/-- Absolute summability of the generalized 2D Bessel series (Eq. (14)). -/
theorem summable_norm_genBessel2D (n : ℤ) (x y : ℂ) :
    Summable fun k : ℤ ↦ ‖Complex.besselJ (n - 2 * k) x * Complex.besselJ k y‖ := by
  obtain ⟨M, _, hM⟩ := norm_genAnger_uniform_strip 0 (-1) (![x] : Fin 1 → ℂ) 0
  refine ((summable_norm_besselJ_int y).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hk := hM (n - 2 * k)
  rw [show (0 : ℂ) - ((-1 : ℝ) : ℂ) * ((n - 2 * k : ℤ) : ℂ) = ((n - 2 * k : ℤ) : ℂ) by
    push_cast; ring, genAnger_one_zero_eq_besselJ] at hk
  simpa [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using hk

/-- Summability of the generalized 2D Bessel series `∑_{k ∈ ℤ} J_{n-2k}(x) J_k(y)` (Eq. (14)). -/
theorem summable_genBessel2D (n : ℤ) (x y : ℂ) :
    Summable fun k : ℤ ↦ Complex.besselJ (n - 2 * k) x * Complex.besselJ k y :=
  (summable_norm_genBessel2D n x y).of_norm

/-- Generalized Anger function at integer order with `x = ![x₁, x₂]` and `y = 0` equals the
two-dimensional generalized Bessel function `genBessel2D n x₁ x₂`. -/
theorem genAnger_two_zero_eq_genBessel2D (n : ℤ) (x y : ℂ) :
    genAnger (n : ℂ) ![x, y] 0 = genBessel2D n x y := by
  let a : ℤ → ℝ → ℂ := fun k θ ↦
    Complex.besselJ k y * genAngerNormIntegrand ((n - 2 * k : ℤ) : ℂ) ![x] 0 θ
  have hnorm_bound : ∀ k : ℤ, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      ‖a k θ‖ ≤ (2 * Real.pi)⁻¹ * Real.exp ‖x‖ * ‖Complex.besselJ k y‖ := fun k ↦
    ae_of_all _ fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnb := norm_genAngerNormIntegrand_le ((n - 2 * k : ℤ) : ℂ) ![x] 0
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
      simp only [Complex.intCast_im, abs_zero, zero_mul, zero_add, Fin.sum_univ_one,
        Matrix.cons_val_zero, Pi.zero_apply, norm_zero, add_zero] at hnb
      dsimp [a]; rw [norm_mul, mul_comm ‖Complex.besselJ k y‖]
      exact mul_le_mul_of_nonneg_right hnb (norm_nonneg _)
  have hpt : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      HasSum (fun k : ℤ ↦ a k θ) (genAngerNormIntegrand (n : ℂ) ![x, y] 0 θ) :=
    ae_of_all _ fun θ _ ↦ by
      have hj := (Complex.hasSum_jacobiAnger y (-2 * θ)).mul_right
        (genAngerNormIntegrand (n : ℂ) ![x] 0 θ)
      rw [show Complex.exp (Complex.I * y * Real.sin (-2 * θ)) *
            genAngerNormIntegrand (n : ℂ) ![x] 0 θ =
          genAngerNormIntegrand (n : ℂ) ![x, y] 0 θ by
        rw [genAngerNormIntegrand_apply, genAngerNormIntegrand_apply, ← mul_left_comm,
          genAngerIntegrand_apply, genAngerIntegrand_apply, ← Complex.exp_add]; congr 2
        rw [genAngerPhase_apply, genAngerPhase_apply, Fin.sum_univ_one, Fin.sum_univ_two,
          show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.sin_neg]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zero_mul, add_zero,
          Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, one_mul, Nat.mod_succ,
          Nat.cast_one, Complex.ofReal_neg, show ((1 : ℝ) + 1) * θ = 2 * θ by ring]; ring] at hj
      refine hj.congr_fun fun k ↦ by
        dsimp [a]; rw [show ((n - 2 * k : ℤ) : ℂ) = (n : ℂ) - 2 * (k : ℂ) by push_cast; ring,
          genAngerNormIntegrand_sub, show Complex.I * (k : ℂ) * ((-2 * θ : ℝ) : ℂ) =
            -Complex.I * (2 * (k : ℂ)) * θ by push_cast; ring, ← mul_assoc]
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (F := a)
    (fun k _ ↦ (2 * Real.pi)⁻¹ * Real.exp ‖x‖ * ‖Complex.besselJ k y‖)
    (fun k ↦ (continuous_const.mul (continuous_genAngerNormIntegrand _ _ _)).aestronglyMeasurable)
    hnorm_bound (ae_of_all _ fun _ _ ↦ (summable_norm_besselJ_int y).mul_left _)
    intervalIntegrable_const hpt
  simp_rw [show ∀ k : ℤ, ∫ θ in (-Real.pi)..Real.pi, a k θ =
      Complex.besselJ (n - 2 * k) x * Complex.besselJ k y from fun k ↦ by
    dsimp [a]; rw [intervalIntegral.integral_const_mul, ← genAnger_eq_integral_normIntegrand,
      genAnger_one_zero_eq_besselJ]; simp [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, mul_comm] ]
    at hdom
  rw [← genAnger_eq_integral_normIntegrand] at hdom; exact hdom.tsum_eq.symm

/-! ### 3. Fubini Interchange and Generalized Lerche–Newberger (`0 ≤ γ ≤ 1/2`, Eqs. (16)–(19)) -/

/-- Piecewise exponential limit of `∑_{n ∈ ℤ} (-1)^n / (n + μ) exp(i n u)` on
`(-3π, 3π) \ {-π, π}` (Eqs. (19)–(20)). -/
noncomputable def lerchKernel (μ : ℂ) (u : ℝ) : ℂ :=
  if u < -Real.pi then
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (u + 2 * Real.pi))
  else if u ≤ Real.pi then
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * u)
  else
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (u - 2 * Real.pi))

/-- Definitional expansion of `lerchKernel`. -/
theorem lerchKernel_def (μ : ℂ) : lerchKernel μ = fun u : ℝ ↦
    if u < -Real.pi then
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (u + 2 * Real.pi))
    else if u ≤ Real.pi then
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * u)
    else Real.pi / Complex.sin (Real.pi * μ) *
      Complex.exp (-Complex.I * μ * (u - 2 * Real.pi)) := by rfl

/-- Applied definitional expansion of `lerchKernel`. -/
@[simp]
theorem lerchKernel_apply (μ : ℂ) (u : ℝ) : lerchKernel μ u =
    if u < -Real.pi then
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (u + 2 * Real.pi))
    else if u ≤ Real.pi then
      Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * u)
    else Real.pi / Complex.sin (Real.pi * μ) *
      Complex.exp (-Complex.I * μ * (u - 2 * Real.pi)) := by rfl

private lemma measurable_lerchKernel (μ : ℂ) : Measurable (lerchKernel μ) := by
  rw [lerchKernel_def]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_
    (Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_) <;>
    exact measurable_const.mul (Complex.continuous_exp.measurable.comp (by fun_prop))

private lemma lerchKernel_eq_of_mem_Ioo_pi {μ : ℂ} {u : ℝ} (hu : u ∈ Set.Ioo (-Real.pi) Real.pi) :
    lerchKernel μ u = Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * u) := by
  simp only [lerchKernel_apply]; split_ifs <;> first | rfl | linarith [hu.1, hu.2]

private lemma lerchKernel_eq_of_mem_Ioo_pi_three_pi {μ : ℂ} {u : ℝ}
    (hu : u ∈ Set.Ioo Real.pi (3 * Real.pi)) : lerchKernel μ u =
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (u - 2 * Real.pi)) := by
  simp only [lerchKernel_apply]; split_ifs <;> first | rfl | linarith [hu.1, Real.pi_pos]

private lemma lerchKernel_eq_of_mem_Ioo_neg_three_pi_neg_pi {μ : ℂ} {u : ℝ}
    (hu : u ∈ Set.Ioo (-3 * Real.pi) (-Real.pi)) : lerchKernel μ u =
    Real.pi / Complex.sin (Real.pi * μ) * Complex.exp (-Complex.I * μ * (u + 2 * Real.pi)) := by
  simp only [lerchKernel_apply]; split_ifs <;> first | rfl | linarith [hu.2]

private lemma tendsto_symm_lerch_eq_lerchKernel {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k) {u : ℝ}
    (hu : u ∈ Set.Ioo (-3 * Real.pi) (3 * Real.pi)) (h1 : u ≠ -Real.pi) (h2 : u ≠ Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ n / ((n : ℂ) + μ) *
      Complex.exp (Complex.I * n * u)) atTop (𝓝 (lerchKernel μ u)) := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rw [lerchKernel_eq_of_mem_Ioo_neg_three_pi_neg_pi ⟨hu.1, hlt⟩]
    exact Fourier.tendsto_sum_neg_one_pow_div_add_mul_cexp_Ioo_neg_three_pi_neg_pi hμ ⟨hu.1, hlt⟩
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · rw [lerchKernel_eq_of_mem_Ioo_pi ⟨hgt, hlt2⟩]
      exact Fourier.tendsto_sum_neg_one_pow_div_add_mul_cexp hμ ⟨hgt, hlt2⟩
    · rw [lerchKernel_eq_of_mem_Ioo_pi_three_pi ⟨hgt2, hu.2⟩]
      exact Fourier.tendsto_sum_neg_one_pow_div_add_mul_cexp_Ioo_pi_three_pi hμ ⟨hgt2, hu.2⟩

private lemma tendsto_Icc_neg_to_pos_of_hasSum {a : ℤ → ℂ} {L : ℂ} (h : HasSum a L) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n) atTop (𝓝 L) := by
  refine h.comp ?_
  rw [SummationFilter.unconditional_filter, Filter.tendsto_atTop]
  refine fun s ↦ Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun N hN n hn ↦ ?_⟩
  rw [Finset.mem_Icc]; have hle := (Finset.le_sup (f := Int.natAbs) hn).trans hN; omega

private lemma norm_int_add_inv_le (μ : ℂ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℤ, ‖((n : ℂ) + μ)⁻¹‖ ≤ D / (1 + |(n : ℝ)|) := by
  let R : ℤ := Nat.ceil (2 * ‖μ‖ + 1)
  let S : Finset ℤ := Finset.Icc (-R) R
  have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  let D : ℝ := max 2 (S.sup' ⟨0, h0S⟩ fun n : ℤ ↦ ‖((n : ℂ) + μ)⁻¹‖ * (1 + |(n : ℝ)|))
  refine ⟨D, le_trans (by norm_num) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n ∈ S
  · exact (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |(n : ℝ)|)).mpr ((Finset.le_sup'
      (fun k : ℤ ↦ ‖((k : ℂ) + μ)⁻¹‖ * (1 + |(k : ℝ)|)) hn).trans (le_max_right _ _))
  · have hmu : 0 ≤ ‖μ‖ := norm_nonneg μ
    have hR : 2 * ‖μ‖ + 1 ≤ (R : ℝ) := Nat.le_ceil _
    have hgt : 2 * ‖μ‖ + 1 < |(n : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hlt | hgt'
      · have : (n : ℝ) < -(R : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (R : ℝ) < (n : ℝ) := by exact_mod_cast hgt'
        rw [abs_of_nonneg (by linarith)]; linarith
    have hlow : (1 + |(n : ℝ)|) / 2 ≤ ‖(n : ℂ) + μ‖ := by
      have htri := norm_sub_norm_le ((n : ℂ)) (-μ)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_intCast] at htri; linarith
    rw [norm_inv, inv_eq_one_div]
    refine ((one_div_le_one_div_of_le (by positivity) hlow).trans_eq (one_div_div _ 2)).trans ?_
    gcongr; exact le_max_left _ _

private lemma summable_norm_genAnger_strip_div {m : ℕ} (β μ : ℂ)
    {γ : ℝ} (hγ : γ ≠ 0) (x y : Fin m → ℂ) :
    Summable fun n : ℤ ↦ ‖genAnger (β + (γ : ℂ) * n) x y / ((n : ℂ) + μ)‖ := by
  obtain ⟨C, hC0, hC⟩ := genAnger_strip_norm_le_add β hγ x y
  obtain ⟨D, hD0, hD⟩ := norm_int_add_inv_le μ
  have hdom : Summable fun n : ℤ ↦ (C * D) / (n : ℝ) ^ 2 + (if n = 0 then C * D else 0) :=
    ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (C * D) |>.congr fun n ↦ by
      ring).add (summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn ↦ by
        simp at hn; simp [hn])
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, div_eq_mul_inv, ← norm_inv]
  have hmul := mul_le_mul (hC n) (hD n) (norm_nonneg _) (by positivity)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hmul
  · simp only [hn, ↓reduceIte, add_zero]
    exact le_trans (by simpa [div_mul_div_comm, ← sq] using hmul) (div_le_div_of_nonneg_left
      (mul_nonneg hC0 hD0) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn))
      (by rw [← sq_abs (n : ℝ)]; nlinarith [abs_nonneg (n : ℝ)]))

private lemma norm_mul_cexp_strip_div (γ : ℝ) (n : ℤ) (θ : ℝ) (z w : ℂ) :
    ‖(-1 : ℂ) ^ n * Complex.exp (-Complex.I * γ * n * θ) * z / w‖ = ‖z / w‖ := by
  rw [mul_div_assoc, norm_mul, norm_mul, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, one_mul,
    show -Complex.I * (γ : ℂ) * (n : ℂ) * (θ : ℂ) =
      ((-(γ * (n : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Absolute summability of the generalized Lerch–Newberger series for `γ ≠ 0`. -/
theorem summable_norm_lercheNewberger_genAnger {m : ℕ} (α β μ : ℂ) (_hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ : γ ≠ 0) (x y : Fin m → ℂ) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ)‖ := by
  obtain ⟨M, _, hM⟩ := norm_genAnger_uniform_strip α γ x y
  refine ((summable_norm_genAnger_strip_div β μ hγ x y).mul_left M).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [mul_div_assoc, norm_mul, norm_mul, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, one_mul]
  exact mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

/-- Fubini interchange (Eq. (17)): for `γ ≠ 0`, pulling the integral representation of
`A_{α - γ n}` outside the sum over `ℤ`. -/
theorem lercheNewberger_genAnger_eq17 {m : ℕ} (α β μ : ℂ) (_hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ : γ ≠ 0) (x y : Fin m → ℂ) :
    HasSum (fun n : ℤ ↦
        (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ))
      (∫ θ in (-Real.pi)..Real.pi, genAngerNormIntegrand α x y θ *
        ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-Complex.I * γ * n * θ) *
          genAnger (β + γ * n) x y / (n + μ)) := by
  let Kα : ℝ := (2 * Real.pi)⁻¹ * Real.exp (|α.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖))
  let c : ℤ → ℝ → ℂ := fun n θ ↦ genAngerNormIntegrand α x y θ *
    ((-1 : ℂ) ^ n * Complex.exp (-Complex.I * γ * n * θ) * genAnger (β + γ * n) x y / (n + μ))
  have hnorm_bound : ∀ n : ℤ, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      ‖c n θ‖ ≤ Kα * ‖genAnger (β + γ * n) x y / (n + μ)‖ := fun n ↦
    ae_of_all _ fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      dsimp [c]; rw [norm_mul, norm_mul_cexp_strip_div]
      exact mul_le_mul_of_nonneg_right (norm_genAngerNormIntegrand_le α x y
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)) (norm_nonneg _)
  have hs_θ (θ : ℝ) : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n *
      Complex.exp (-Complex.I * γ * n * θ) * genAnger (β + γ * n) x y / (n + μ) :=
    ((summable_norm_genAnger_strip_div β μ hγ x y).congr fun n ↦
      (norm_mul_cexp_strip_div γ n θ _ _).symm).of_norm
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (F := c)
    (fun n _ ↦ Kα * ‖genAnger (β + γ * n) x y / (n + μ)‖) (fun n ↦
      ((continuous_genAngerNormIntegrand α x y).mul (((continuous_const.mul
        (continuous_cexp_mul_real _)).mul continuous_const).div_const _)).aestronglyMeasurable)
    hnorm_bound (ae_of_all _ fun _ _ ↦ (summable_norm_genAnger_strip_div β μ hγ x y).mul_left _)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (hs_θ θ).hasSum.mul_left (genAngerNormIntegrand α x y θ))
  refine hdom.congr_fun fun n ↦ ?_
  simp_rw [show ∀ θ : ℝ, c n θ = ((-1 : ℂ) ^ n * genAnger (β + γ * n) x y / (n + μ)) *
      genAngerNormIntegrand (α - γ * n) x y θ from fun θ ↦ by
    dsimp [c]; rw [genAngerNormIntegrand_sub]; ring,
    intervalIntegral.integral_const_mul, ← genAnger_eq_integral_normIntegrand]; ring

private lemma ae_cos_mul_sub_ne_neg_one {γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) :
    ∀ᵐ φ ∂volume, Real.cos (γ * (φ - θ)) ≠ -1 := by
  have hsub : {φ : ℝ | Real.cos (γ * (φ - θ)) = -1} ⊆
      Set.range (fun k : ℤ ↦ θ + ((2 * k + 1 : ℤ) : ℝ) * Real.pi / γ) := by
    intro φ hφ; rw [Set.mem_ofPred_eq] at hφ
    have hsq : Real.cos (γ * (φ - θ)) = 2 * Real.cos (γ * (φ - θ) / 2) ^ 2 - 1 := by
      conv_lhs => rw [show γ * (φ - θ) = 2 * (γ * (φ - θ) / 2) by ring, Real.cos_two_mul]
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linarith))
    have h2 : γ * (φ - θ) = ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith
    exact ⟨k, by field_simp [hγ]; linarith⟩
  rw [ae_iff]; simp only [not_not]; exact ((Set.countable_range _).mono hsub).measure_zero volume

private lemma sum_Icc_neg_to_pos (f : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, f n =
      f 0 + (∑ k ∈ Finset.Icc 1 N, f k) + ∑ k ∈ Finset.Icc 1 N, f (-(k : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) = insert (-((N + 1 : ℕ) : ℤ))
        (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    push_cast; ring

private lemma continuous_cexp_lerch_sub (a b : ℂ) (γ θ : ℝ) :
    Continuous fun φ : ℝ ↦ a * Complex.exp (b * ((γ * (φ - θ) : ℝ) : ℂ)) :=
  continuous_const.mul (Complex.continuous_exp.comp' (by fun_prop))

/-- Second Fubini/dominated-convergence step (Eq. (18)): for `0 < γ ≤ 1` and
`θ ∈ (-π, π)`, interchanging the `ℤ`-sum with the `φ`-integral of `A_{β + γ n}`. -/
theorem lercheNewberger_genAnger_eq18 {m : ℕ} (β μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : Fin m → ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-Complex.I * γ * n * θ) *
        genAnger (β + γ * n) x y / (n + μ) =
      ∫ φ in (-Real.pi)..Real.pi,
        genAngerNormIntegrand β x y φ * lerchKernel μ (γ * (φ - θ)) := by
  let a : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * Complex.exp (-Complex.I * γ * n * θ) *
    genAnger (β + γ * n) x y / (n + μ)
  have ha_sum : Summable a := ((summable_norm_genAnger_strip_div β μ hγ0.ne' x y).congr
    fun n ↦ by dsimp [a]; rw [norm_mul_cexp_strip_div]).of_norm
  let G : ℕ → ℝ → ℂ := fun N φ ↦ genAngerNormIntegrand β x y φ * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
    (-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (Complex.I * n * ((γ * (φ - θ) : ℝ) : ℂ))
  have hpart_int (N : ℕ) : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n =
      ∫ φ in (-Real.pi)..Real.pi, G N φ := by
    have hint_n (n : ℤ) : a n = ∫ φ in (-Real.pi)..Real.pi, genAngerNormIntegrand β x y φ *
        ((-1 : ℂ) ^ n / ((n : ℂ) + μ) *
          Complex.exp (Complex.I * n * ((γ * (φ - θ) : ℝ) : ℂ))) := by
      rw [show a n = ((-1 : ℂ) ^ n / ((n : ℂ) + μ) * Complex.exp (-Complex.I * γ * n * θ)) *
            ∫ φ in (-Real.pi)..Real.pi, genAngerNormIntegrand (β + γ * n) x y φ by
          rw [← genAnger_eq_integral_normIntegrand]; dsimp [a]; ring,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [genAngerNormIntegrand_add, show Complex.I * n * ((γ * (φ - θ) : ℝ) : ℂ) =
          -Complex.I * γ * n * θ + Complex.I * ((γ : ℂ) * n) * φ by push_cast; ring,
        Complex.exp_add]; ring
    simp_rw [hint_n]; rw [← intervalIntegral.integral_finsetSum]
    · exact intervalIntegral.integral_congr fun φ _ ↦ by dsimp [G]; rw [Finset.mul_sum]
    · exact fun n _ ↦ ((continuous_genAngerNormIntegrand β x y).mul
        (continuous_cexp_lerch_sub _ _ γ θ)).intervalIntegrable _ _
  let Kβ : ℝ := (2 * Real.pi)⁻¹ * Real.exp (|β.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖))
  let Cμ : ℝ := ‖μ⁻¹‖ + (8 + 2 * Real.pi + 2 * Real.log 2 + Fourier.lerchRemainderNormSum μ +
    Fourier.lerchRemainderNormSum (-μ))
  let bound : ℝ → ℝ := fun φ ↦ Kβ * (|Real.log (1 + Real.cos (γ * (φ - θ))) + Real.log 2| + Cμ)
  have hbound_int : IntervalIntegrable bound volume (-Real.pi) Real.pi := by
    have hsub := ((Fourier.intervalIntegrable_abs_log_one_add_cos (γ * (-Real.pi) - γ * θ)
      (γ * Real.pi - γ * θ)).comp_sub_right (γ * θ)).comp_mul_left (c := γ)
    simp only [sub_add_cancel, mul_div_cancel_left₀ _ hγ0.ne'] at hsub
    exact ((hsub.congr fun φ ↦ by simp [mul_sub]).add intervalIntegrable_const).const_mul Kβ
  have hG_meas (N : ℕ) :
      AEStronglyMeasurable (G N) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    ((continuous_genAngerNormIntegrand β x y).mul (continuous_finsetSum _ fun n _ ↦
      continuous_cexp_lerch_sub _ _ γ θ)).aestronglyMeasurable
  have hG_bound (N : ℕ) : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc (-Real.pi) Real.pi → ‖G N φ‖ ≤ bound φ :=
    (ae_cos_mul_sub_ne_neg_one hγ0.ne' θ).mono fun φ hcos hφ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
      have hKβ := norm_genAngerNormIntegrand_le β x y (abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩)
      have hsplit := sum_Icc_neg_to_pos (fun n : ℤ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + μ) *
        Complex.exp (Complex.I * n * ((γ * (φ - θ) : ℝ) : ℂ))) N
      simp only [Int.cast_zero, zero_add, zpow_zero, zero_mul, mul_zero, Complex.exp_zero,
        mul_one, one_div, zpow_natCast, Int.cast_natCast, Int.cast_neg] at hsplit
      have hp := Fourier.norm_sum_pos_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N hcos
      have hn := Fourier.norm_sum_neg_neg_one_pow_div_add_mul_cexp_le_of_cos_ne hμ N hcos
      simp only [Int.cast_natCast] at hn; dsimp [G, bound]; rw [norm_mul]
      refine mul_le_mul hKβ (hsplit ▸ (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
        le_rfl).trans (by dsimp [Cμ]; linarith))) (norm_nonneg _) (by positivity)
  have hG_lim : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc (-Real.pi) Real.pi → Tendsto (fun N : ℕ ↦ G N φ)
      atTop (𝓝 (genAngerNormIntegrand β x y φ * lerchKernel μ (γ * (φ - θ)))) := by
    have hae : ∀ᵐ φ ∂volume,
        φ ∉ ({-Real.pi, Real.pi, θ + Real.pi / γ, θ - Real.pi / γ} : Set ℝ) := by
      rw [ae_iff]; simp only [not_not]; exact (by simp :
        ({-Real.pi, Real.pi, θ + Real.pi / γ, θ - Real.pi / γ} : Set ℝ).Countable).measure_zero _
    refine hae.mono fun φ hnot hφ ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
    obtain ⟨hne1, hne2, hne3, hne4⟩ : φ ≠ -Real.pi ∧ φ ≠ Real.pi ∧
        φ ≠ θ + Real.pi / γ ∧ φ ≠ θ - Real.pi / γ := by simpa [not_or] using hnot
    have hφ_Ioo : φ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_of_le_of_ne (by linarith [hφ.1]) hne1.symm, lt_of_le_of_ne hφ.2 hne2⟩
    have hu_Ioo : γ * (φ - θ) ∈ Set.Ioo (-3 * Real.pi) (3 * Real.pi) :=
      ⟨by nlinarith [hφ_Ioo.1, hθ.2, Real.pi_pos], by nlinarith [hφ_Ioo.2, hθ.1, Real.pi_pos]⟩
    simpa [G] using tendsto_const_nhds.mul (tendsto_symm_lerch_eq_lerchKernel hμ hu_Ioo
      (fun h ↦ hne4 (by field_simp [hγ0.ne']; linarith))
      (fun h ↦ hne3 (by field_simp [hγ0.ne']; linarith)))
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    bound (.of_forall hG_meas) (.of_forall hG_bound) hbound_int hG_lim
  simp_rw [← hpart_int] at htend
  exact tendsto_nhds_unique (tendsto_Icc_neg_to_pos_of_hasSum ha_sum.hasSum) htend

/-- Combined Fubini / dominated-convergence double integral (Eqs. (17)–(18)) for `0 < γ ≤ 1`. -/
theorem lercheNewberger_genAnger_fubini {m : ℕ} (α β μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : Fin m → ℂ) :
    HasSum (fun n : ℤ ↦
        (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ))
      (∫ θ in (-Real.pi)..Real.pi, genAngerNormIntegrand α x y θ *
        ∫ φ in (-Real.pi)..Real.pi,
          genAngerNormIntegrand β x y φ * lerchKernel μ (γ * (φ - θ))) := by
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have h_eq : (∫ θ in (-Real.pi)..Real.pi, genAngerNormIntegrand α x y θ * ∑' n : ℤ,
        (-1 : ℂ) ^ n * Complex.exp (-Complex.I * γ * n * θ) * genAnger (β + γ * n) x y /
        (n + μ)) = ∫ θ in (-Real.pi)..Real.pi, genAngerNormIntegrand α x y θ *
        ∫ φ in (-Real.pi)..Real.pi,
          genAngerNormIntegrand β x y φ * lerchKernel μ (γ * (φ - θ)) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
      rw [lercheNewberger_genAnger_eq18 β μ hμ hγ0 hγ1 x y hθ]
  simpa only [h_eq] using lercheNewberger_genAnger_eq17 α β μ hμ hγ0.ne' x y

/-- Generalized Lerche–Newberger formula for `0 < γ ≤ 1 / 2` as an unconditional `HasSum`
(Eq. (16)). -/
theorem lercheNewberger_genAnger_hasSum_le_half {m : ℕ} (α β : ℂ) {μ : ℂ}
    (hμ : ∀ k : ℤ, μ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (x y : Fin m → ℂ) :
    HasSum (fun n : ℤ ↦
        (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ))
      (Real.pi / Complex.sin (μ * Real.pi) *
        genAnger (α + γ * μ) x y * genAnger (β - γ * μ) x y) := by
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hinner {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
      (∫ φ in (-Real.pi)..Real.pi, genAngerNormIntegrand β x y φ * lerchKernel μ (γ * (φ - θ))) =
        Real.pi / Complex.sin (μ * Real.pi) * Complex.exp (Complex.I * γ * μ * θ) *
          genAnger (β - γ * μ) x y := by
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ by
        rw [lerchKernel_eq_of_mem_Ioo_pi ⟨by nlinarith [hφ.1, hθ.2],
            by nlinarith [hφ.2, hθ.1]⟩, mul_comm (Real.pi : ℂ) μ,
          show -Complex.I * μ * ((γ * (φ - θ) : ℝ) : ℂ) =
            Complex.I * γ * μ * θ + (-Complex.I * (γ * μ) * φ) by push_cast; ring,
          Complex.exp_add, show genAngerNormIntegrand β x y φ *
              (Real.pi / Complex.sin (μ * Real.pi) * (Complex.exp (Complex.I * γ * μ * θ) *
                Complex.exp (-Complex.I * (γ * μ) * φ))) =
            (Real.pi / Complex.sin (μ * Real.pi) * Complex.exp (Complex.I * γ * μ * θ)) *
              (Complex.exp (-Complex.I * (γ * μ) * φ) * genAngerNormIntegrand β x y φ) by ring,
          ← genAngerNormIntegrand_sub], ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      ← genAnger_eq_integral_normIntegrand]
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi, genAngerNormIntegrand α x y θ *
      ∫ φ in (-Real.pi)..Real.pi, genAngerNormIntegrand β x y φ * lerchKernel μ (γ * (φ - θ))) =
      Real.pi / Complex.sin (μ * Real.pi) *
        genAnger (α + γ * μ) x y * genAnger (β - γ * μ) x y := by
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
        rw [hinner hθ, show genAngerNormIntegrand α x y θ * (Real.pi / Complex.sin (μ * Real.pi) *
            Complex.exp (Complex.I * γ * μ * θ) * genAnger (β - γ * μ) x y) =
            (Real.pi / Complex.sin (μ * Real.pi) * genAnger (β - γ * μ) x y) *
              (Complex.exp (Complex.I * (γ * μ) * θ) * genAngerNormIntegrand α x y θ) by ring,
          ← genAngerNormIntegrand_add], ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      ← genAnger_eq_integral_normIntegrand]; ring
  simpa only [hint_eq] using lercheNewberger_genAnger_fubini α β μ hμ hγ0 (by linarith) x y

/-- Generalized Lerche–Newberger `tsum` formula for `0 < γ ≤ 1 / 2` (Eq. (16)). -/
theorem lercheNewberger_genAnger_tsum_le_half {m : ℕ} (α β : ℂ) {μ : ℂ}
    (hμ : ∀ k : ℤ, μ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (x y : Fin m → ℂ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ) =
      Real.pi / Complex.sin (μ * Real.pi) *
        genAnger (α + γ * μ) x y * genAnger (β - γ * μ) x y :=
  (lercheNewberger_genAnger_hasSum_le_half α β hμ hγ0 hγ1 x y).tsum_eq

/-- Generalized Lerche–Newberger formula for `0 ≤ γ ≤ 1 / 2` via symmetric partial sums
(Eq. (16), including the boundary `γ = 0` where unconditional `HasSum` fails). -/
theorem lercheNewberger_genAnger_le_half {m : ℕ} (α β : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (x y : Fin m → ℂ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ))
      atTop (𝓝 (Real.pi / Complex.sin (μ * Real.pi) *
        genAnger (α + γ * μ) x y * genAnger (β - γ * μ) x y)) := by
  rcases hγ0.eq_or_lt with rfl | hpos
  · simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
    have h0 := (Fourier.tendsto_sum_neg_one_pow_div_add_mul_cexp hμ
      (⟨by linarith [Real.pi_pos], Real.pi_pos⟩ : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi)).mul_const
      (genAnger α x y * genAnger β x y)
    rw [show (Real.pi : ℂ) / Complex.sin (Real.pi * μ) *
          Complex.exp (-Complex.I * μ * ((0 : ℝ) : ℂ)) * (genAnger α x y * genAnger β x y) =
        Real.pi / Complex.sin (μ * Real.pi) * genAnger α x y * genAnger β x y by
      simp [mul_comm (Real.pi : ℂ) μ]; ring] at h0
    refine h0.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [mul_zero, Complex.exp_zero]; ring
  · exact tendsto_Icc_neg_to_pos_of_hasSum
      (lercheNewberger_genAnger_hasSum_le_half α β hμ hpos hγ1 x y)

/-- Unconditional `Summable` / `HasSum` fails in Eq. (16) at the boundary `γ = 0` when
`A_α(x, y) A_β(x, y) ≠ 0`, so the `γ = 0` case holds only as a symmetric partial sum. -/
theorem erratum_eq16_gamma_zero_not_summable (m : ℕ) :
    ¬ Summable (fun n : ℤ ↦
      (-1 : ℂ) ^ n * genAnger (0 - (0 : ℝ) * n) (0 : Fin m → ℂ) 0 *
        genAnger (0 + (0 : ℝ) * n) (0 : Fin m → ℂ) 0 / (n + (1 / 2 : ℂ))) := by
  intro hsum
  apply (show ¬ Summable fun n : ℤ ↦ 1 / |(n : ℝ) + 1 / 2| ^ (1 : ℝ) by
    rw [Real.summable_one_div_int_add_rpow]; norm_num)
  refine hsum.norm.congr fun n ↦ ?_
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero, genAnger_zero_zero_zero,
    mul_one, norm_div, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, Real.rpow_one,
    show (n : ℂ) + 1 / 2 = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]

/-! ### 4. Triangle Decomposition and Repaired Eq. (22) (`1 / 2 < γ ≤ 1`, Eqs. (20)–(22)) -/

/-- Upper-left triangle `Δ_+(γ)` in `[-π, π]^2` bounded by `θ = -π`, `φ = π`, and
`γ (φ - θ) = π` (line 167). -/
def deltaPlus (γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧
    Real.pi ≤ γ * (p.2 - p.1)}

/-- Definitional expansion of `deltaPlus`. -/
theorem deltaPlus_def (γ : ℝ) : deltaPlus γ = {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ Real.pi ≤ γ * (p.2 - p.1)} := by rfl

/-- Membership characterization for `deltaPlus`. -/
@[simp]
theorem mem_deltaPlus {γ : ℝ} {p : ℝ × ℝ} : p ∈ deltaPlus γ ↔ -Real.pi ≤ p.1 ∧
    p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ Real.pi ≤ γ * (p.2 - p.1) := by rfl

/-- Lower-right triangle `Δ_-(γ)` in `[-π, π]^2` bounded by `θ = π`, `φ = -π`, and
`γ (φ - θ) = -π` (line 167). -/
def deltaMinus (γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧
    γ * (p.2 - p.1) ≤ -Real.pi}

/-- Definitional expansion of `deltaMinus`. -/
theorem deltaMinus_def (γ : ℝ) : deltaMinus γ = {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ γ * (p.2 - p.1) ≤ -Real.pi} := by rfl

/-- Membership characterization for `deltaMinus`. -/
@[simp]
theorem mem_deltaMinus {γ : ℝ} {p : ℝ × ℝ} : p ∈ deltaMinus γ ↔ -Real.pi ≤ p.1 ∧
    p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ γ * (p.2 - p.1) ≤ -Real.pi := by rfl

private lemma measurableSet_box_inter {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    MeasurableSet {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧
      -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p ∈ s} := by
  have heq : {p : ℝ × ℝ | -Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi ∧ -Real.pi ≤ p.2 ∧ p.2 ≤ Real.pi ∧
      p ∈ s} = (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) ∩ s := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, and_assoc]
  rw [heq]; exact (measurableSet_Icc.prod measurableSet_Icc).inter hs

/-- `deltaPlus γ` is measurable. -/
theorem measurableSet_deltaPlus (γ : ℝ) : MeasurableSet (deltaPlus γ) :=
  measurableSet_box_inter (measurableSet_le measurable_const
    (measurable_const.mul (measurable_snd.sub measurable_fst)))

/-- `deltaMinus γ` is measurable. -/
theorem measurableSet_deltaMinus (γ : ℝ) : MeasurableSet (deltaMinus γ) :=
  measurableSet_box_inter (measurableSet_le
    (measurable_const.mul (measurable_snd.sub measurable_fst)) measurable_const)

/-- Corner check for Figure 1: for `1 / 2 < γ ≤ 1`, `Δ_+(γ)` contains the upper-left corner
`(-π, π)` and `Δ_-(γ)` contains the lower-right corner `(π, -π)`, whereas `(π, π)` and
`(-π, -π)` (where the schematic Figure 1 mistakenly places the `Δ_±` labels) satisfy
`γ (φ - θ) = 0 ∈ (-π, π)` and lie outside both triangles. -/
theorem fig1_triangle_corners {γ : ℝ} (hγ0 : 1 / 2 < γ) :
    (-Real.pi, Real.pi) ∈ deltaPlus γ ∧ (Real.pi, -Real.pi) ∈ deltaMinus γ ∧
      (Real.pi, Real.pi) ∉ deltaPlus γ ∧ (-Real.pi, -Real.pi) ∉ deltaMinus γ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by simp [hpi.le]; nlinarith, by simp [hpi.le]; nlinarith,
    fun h ↦ by rw [mem_deltaPlus] at h; linarith [h.2.2.2.2],
    fun h ↦ by rw [mem_deltaMinus] at h; linarith [h.2.2.2.2]⟩

/-- Double-integral representation (Eq. (21)) for `0 < γ ≤ 1` and arbitrary `α, β : ℂ`. -/
theorem lercheNewberger_genAnger_doubleIntegral {m : ℕ} (α β μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : Fin m → ℂ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ) =
      ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi,
        lerchKernel μ (γ * (p.2 - p.1)) *
          genAngerNormIntegrand α x y p.1 * genAngerNormIntegrand β x y p.2 := by
  rw [(lercheNewberger_genAnger_fubini α β μ hμ hγ0 hγ1 x y).tsum_eq]
  let S : Set ℝ := Set.Icc (-Real.pi) Real.pi
  let F : ℝ × ℝ → ℂ := fun p ↦ lerchKernel μ (γ * (p.2 - p.1)) *
    genAngerNormIntegrand α x y p.1 * genAngerNormIntegrand β x y p.2
  have hF_meas : AEStronglyMeasurable F volume := ((((measurable_lerchKernel μ).comp
    (measurable_const.mul (measurable_snd.sub measurable_fst))).mul
    ((continuous_genAngerNormIntegrand α x y).measurable.comp measurable_fst)).mul
    ((continuous_genAngerNormIntegrand β x y).measurable.comp
      measurable_snd)).aestronglyMeasurable
  let BK : ℝ := ‖Real.pi / Complex.sin (Real.pi * μ)‖ * Real.exp (‖μ‖ * (4 * Real.pi))
  have hF_int : IntegrableOn F (S ×ˢ S) volume := by
    refine Measure.integrableOn_of_bounded ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
      hF_meas (M := BK * ((2 * Real.pi)⁻¹ *
        Real.exp (|α.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖))) * ((2 * Real.pi)⁻¹ *
        Real.exp (|β.im| * Real.pi + ∑ k : Fin m, (‖x k‖ + ‖y k‖))))
      ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp ↦ ?_)
    simp only [Set.mem_prod, Set.mem_Icc] at hp
    have hu_abs : |γ * (p.2 - p.1)| ≤ 2 * Real.pi := by
      have hd : |p.2 - p.1| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hγ0]; nlinarith [Real.pi_pos]
    have hexp_le (v : ℝ) (hv : |v| ≤ 4 * Real.pi) :
        ‖Complex.exp (-Complex.I * μ * v)‖ ≤ Real.exp (‖μ‖ * (4 * Real.pi)) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      simpa [norm_mul, Complex.norm_real] using mul_le_mul_of_nonneg_left hv (norm_nonneg μ)
    have hK_le : ‖lerchKernel μ (γ * (p.2 - p.1))‖ ≤ BK := by
      rw [lerchKernel_apply]; split_ifs <;> rw [norm_mul]
      · rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        exact mul_le_mul_of_nonneg_left (hexp_le _ ((abs_add_le _ _).trans
          (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith))) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hexp_le _ (by linarith [hu_abs, Real.pi_pos]))
          (norm_nonneg _)
      · rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        exact mul_le_mul_of_nonneg_left (hexp_le _ ((abs_sub _ _).trans
          (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith))) (norm_nonneg _)
    dsimp [F]; rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hK_le (norm_genAngerNormIntegrand_le α x y
        (abs_le.mpr ⟨hp.1.1, hp.1.2⟩)) (norm_nonneg _) (by positivity))
      (norm_genAngerNormIntegrand_le β x y (abs_le.mpr ⟨hp.2.1, hp.2.2⟩))
      (norm_nonneg _) (by positivity)
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod F hF_int,
    intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun φ _ ↦ by dsimp [F]; ring

private lemma volume_prod_line_eq_zero {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) :
    (volume.prod volume) {p : ℝ × ℝ | γ * (p.2 - p.1) = c} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | γ * (p.2 - p.1) = c} := measurableSet_eq_fun
    (measurable_const.mul (measurable_snd.sub measurable_fst)) measurable_const
  rw [Measure.prod_apply hm]
  have hslice (x : ℝ) : volume {a : ℝ | γ * (a - x) = c} = 0 := by
    rw [show {a : ℝ | γ * (a - x) = c} = {x + c / γ} by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by field_simp [hγ] at h ⊢; linarith,
        fun h ↦ by subst h; field_simp [hγ]; ring⟩, Real.volume_singleton]
  simp [hslice]

private lemma integrableOn_genAngerNormIntegrand_prod {m : ℕ} (α β : ℂ) (x y : Fin m → ℂ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      genAngerNormIntegrand α x y p.1 * genAngerNormIntegrand β x y p.2)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
  (((continuous_genAngerNormIntegrand α x y).comp continuous_fst).mul
    ((continuous_genAngerNormIntegrand β x y).comp
      continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Repaired Eq. (22) for arbitrary complex orders `α, β : ℂ` and `0 < γ ≤ 1`:
the boundary correction factors are `2 π i exp(± i π μ)`, not `2 π i exp(± 2 i π μ)`. -/
theorem lercheNewberger_genAnger_gt_half_complex {m : ℕ} (α β : ℂ) {μ : ℂ}
    (hμ : ∀ k : ℤ, μ ≠ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : Fin m → ℂ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * genAnger (α - γ * n) x y * genAnger (β + γ * n) x y / (n + μ) =
      Real.pi / Complex.sin (Real.pi * μ) *
          genAnger (α + γ * μ) x y * genAnger (β - γ * μ) x y +
        2 * Real.pi * Complex.I * Complex.exp (Complex.I * Real.pi * μ) *
          (∫ p in deltaPlus γ, genAngerNormIntegrand (α + γ * μ) x y p.1 *
            genAngerNormIntegrand (β - γ * μ) x y p.2) -
        2 * Real.pi * Complex.I * Complex.exp (-Complex.I * Real.pi * μ) *
          (∫ p in deltaMinus γ, genAngerNormIntegrand (α + γ * μ) x y p.1 *
            genAngerNormIntegrand (β - γ * μ) x y p.2) := by
  have hsin_ne : Complex.sin (Real.pi * μ) ≠ 0 := fun h ↦ by
    rcases Complex.sin_eq_zero_iff.mp h with ⟨k, hk⟩
    exact hμ k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (hk.trans (mul_comm _ _)))
  let S : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let P : ℝ × ℝ → ℂ := fun p ↦
    genAngerNormIntegrand (α + γ * μ) x y p.1 * genAngerNormIntegrand (β - γ * μ) x y p.2
  have hP_int : IntegrableOn P S volume :=
    integrableOn_genAngerNormIntegrand_prod (α + γ * μ) (β - γ * μ) x y
  set e : ℂ := Complex.exp (Complex.I * Real.pi * μ)
  have he_sin : Complex.sin (Real.pi * μ) = (e - e⁻¹) / (2 * Complex.I) := by
    rw [csin_eq_sub_exp_div, show Complex.I * ((Real.pi : ℂ) * μ) =
        Complex.I * Real.pi * μ by ring,
      show -Complex.I * ((Real.pi : ℂ) * μ) = -(Complex.I * Real.pi * μ) by ring, Complex.exp_neg]
  have hne' : e - e⁻¹ ≠ 0 := fun h ↦ hsin_ne (by rw [he_sin, h, zero_div])
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hplus_id : (Real.pi : ℂ) / Complex.sin (Real.pi * μ) *
      (Complex.exp (2 * Complex.I * Real.pi * μ) - 1) = 2 * Real.pi * Complex.I * e := by
    have he2 : Complex.exp (2 * Complex.I * Real.pi * μ) = e ^ 2 := by
      dsimp [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [he_sin, show Complex.exp (2 * Complex.I * Real.pi * μ) - 1 = (e - e⁻¹) * e by
        rw [he2, sq, sub_mul, inv_mul_cancel₀ he_ne], div_div_eq_mul_div,
      show (Real.pi : ℂ) * (2 * Complex.I) / (e - e⁻¹) * ((e - e⁻¹) * e) =
        2 * Real.pi * Complex.I * e * ((e - e⁻¹) / (e - e⁻¹)) by ring, div_self hne', mul_one]
  have hminus_id : (Real.pi : ℂ) / Complex.sin (Real.pi * μ) *
      (Complex.exp (-2 * Complex.I * Real.pi * μ) - 1) = -(2 * Real.pi * Complex.I * e⁻¹) := by
    have he2 : Complex.exp (-2 * Complex.I * Real.pi * μ) = (e ^ 2)⁻¹ := by
      dsimp [e]; rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
    rw [he_sin, show Complex.exp (-2 * Complex.I * Real.pi * μ) - 1 = -(e - e⁻¹) * e⁻¹ by
        rw [he2, sq, mul_inv_rev, neg_mul, sub_mul, mul_inv_cancel₀ he_ne]; ring,
      div_div_eq_mul_div, show (Real.pi : ℂ) * (2 * Complex.I) / (e - e⁻¹) *
        (-(e - e⁻¹) * e⁻¹) = -(2 * Real.pi * Complex.I * e⁻¹) * ((e - e⁻¹) / (e - e⁻¹)) by
        ring, div_self hne', mul_one]
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ S →
      lerchKernel μ (γ * (p.2 - p.1)) * genAngerNormIntegrand α x y p.1 *
          genAngerNormIntegrand β x y p.2 =
        (Real.pi / Complex.sin (Real.pi * μ)) * P p +
          (2 * Real.pi * Complex.I * e) * (deltaPlus γ).indicator P p -
          (2 * Real.pi * Complex.I * e⁻¹) * (deltaMinus γ).indicator P p := by
    have hlines : ∀ᵐ p : ℝ × ℝ ∂volume,
        γ * (p.2 - p.1) ≠ Real.pi ∧ γ * (p.2 - p.1) ≠ -Real.pi :=
      (ae_iff.mpr (by simpa [Measure.volume_eq_prod] using
        volume_prod_line_eq_zero hγ0.ne' Real.pi)).and (ae_iff.mpr
        (by simpa [Measure.volume_eq_prod] using volume_prod_line_eq_zero hγ0.ne' (-Real.pi)))
    refine hlines.mono fun p ⟨hne_pos, hne_neg⟩ hpS ↦ ?_
    set Q : ℂ := Complex.exp (-Complex.I * μ * ((γ : ℂ) * ((p.2 : ℂ) - p.1))) *
      genAngerNormIntegrand α x y p.1 * genAngerNormIntegrand β x y p.2
    have hP_eq : Q = P p := by
      dsimp [Q, P]; rw [genAngerNormIntegrand_add, genAngerNormIntegrand_sub,
        show -Complex.I * μ * ((γ : ℂ) * ((p.2 : ℂ) - p.1)) =
          Complex.I * (γ * μ) * p.1 + (-Complex.I * (γ * μ) * p.2) by ring, Complex.exp_add]; ring
    rcases lt_or_gt_of_ne hne_neg with hlt | hgt
    · rw [show lerchKernel μ (γ * (p.2 - p.1)) = Real.pi / Complex.sin (Real.pi * μ) *
          (Complex.exp (-2 * Complex.I * Real.pi * μ) * Complex.exp (-Complex.I * μ *
            ((γ : ℂ) * ((p.2 : ℂ) - p.1)))) by
          rw [lerchKernel_apply, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), ← Complex.exp_add]
          congr 2; push_cast; ring, Set.indicator_of_notMem (s := deltaPlus γ)
          (fun hp ↦ not_le.mpr (by linarith [Real.pi_pos]) hp.2.2.2.2),
        Set.indicator_of_mem (s := deltaMinus γ) ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, hlt.le⟩,
        ← hP_eq]; linear_combination Q * hminus_id
    · rcases lt_or_gt_of_ne hne_pos with hlt2 | hgt2
      · rw [show lerchKernel μ (γ * (p.2 - p.1)) = Real.pi / Complex.sin (Real.pi * μ) *
            Complex.exp (-Complex.I * μ * ((γ : ℂ) * ((p.2 : ℂ) - p.1))) by
            simp only [lerchKernel_apply]; split_ifs <;> first | (push_cast; rfl) | linarith,
          Set.indicator_of_notMem (s := deltaPlus γ) (fun hp ↦ not_le.mpr hlt2 hp.2.2.2.2),
          Set.indicator_of_notMem (s := deltaMinus γ) (fun hp ↦ not_le.mpr hgt hp.2.2.2.2),
          ← hP_eq]; ring
      · rw [show lerchKernel μ (γ * (p.2 - p.1)) = Real.pi / Complex.sin (Real.pi * μ) *
            (Complex.exp (2 * Complex.I * Real.pi * μ) * Complex.exp (-Complex.I * μ *
              ((γ : ℂ) * ((p.2 : ℂ) - p.1)))) by
            rw [show lerchKernel μ (γ * (p.2 - p.1)) = Real.pi / Complex.sin (Real.pi * μ) *
                Complex.exp (-Complex.I * μ * ((γ * (p.2 - p.1) : ℝ) - 2 * Real.pi)) by
              simp only [lerchKernel_apply]; split_ifs <;> first | rfl | linarith,
              ← Complex.exp_add]; congr 2; push_cast; ring,
          Set.indicator_of_mem (s := deltaPlus γ) ⟨hpS.1.1, hpS.1.2, hpS.2.1, hpS.2.2, hgt2.le⟩,
          Set.indicator_of_notMem (s := deltaMinus γ)
            (fun hp ↦ not_le.mpr (by linarith [Real.pi_pos]) hp.2.2.2.2),
          ← hP_eq]; linear_combination Q * hplus_id
  have hI1 : IntegrableOn (fun p ↦ (Real.pi / Complex.sin (Real.pi * μ)) * P p) S volume :=
    hP_int.const_mul _
  have hI2 : IntegrableOn (fun p ↦ (2 * Real.pi * Complex.I * e) * (deltaPlus γ).indicator P p)
      S volume := (hP_int.indicator (measurableSet_deltaPlus γ)).const_mul _
  have hI12 : IntegrableOn (fun p ↦ (Real.pi / Complex.sin (Real.pi * μ)) * P p +
      (2 * Real.pi * Complex.I * e) * (deltaPlus γ).indicator P p) S volume := hI1.add hI2
  rw [lercheNewberger_genAnger_doubleIntegral α β μ hμ hγ0 hγ1 x y,
    MeasureTheory.setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) hae,
    MeasureTheory.integral_sub hI12 ((hP_int.indicator (measurableSet_deltaMinus γ)).const_mul _),
    MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    show ∫ p in S, P p = genAnger (α + γ * μ) x y * genAnger (β - γ * μ) x y by
      dsimp [S, P]; have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        ← genAnger_eq_integral_normIntegrand, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle, ← genAnger_eq_integral_normIntegrand],
    MeasureTheory.setIntegral_indicator (measurableSet_deltaPlus γ),
    Set.inter_eq_self_of_subset_right (show deltaPlus γ ⊆ S from
      fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩),
    MeasureTheory.setIntegral_indicator (measurableSet_deltaMinus γ),
    Set.inter_eq_self_of_subset_right (show deltaMinus γ ⊆ S from
      fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩),
    show e⁻¹ = Complex.exp (-Complex.I * Real.pi * μ) by
      dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring]
  ring

/-- Repaired Eq. (22) for `α, β : ℤ` and `1 / 2 < γ ≤ 1`: the boundary correction factors are
`2 π i exp(± i π μ)`, not `2 π i exp(± 2 i π μ)`. -/
theorem lercheNewberger_genAnger_gt_half {m : ℕ} (α β : ℤ) {μ : ℂ} (hμ : ∀ k : ℤ, μ ≠ k)
    {γ : ℝ} (hγ0 : 1 / 2 < γ) (hγ1 : γ ≤ 1) (x y : Fin m → ℂ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * genAnger ((α : ℂ) - γ * n) x y *
        genAnger ((β : ℂ) + γ * n) x y / (n + μ) =
      Real.pi / Complex.sin (Real.pi * μ) *
          genAnger ((α : ℂ) + γ * μ) x y * genAnger ((β : ℂ) - γ * μ) x y +
        2 * Real.pi * Complex.I * Complex.exp (Complex.I * Real.pi * μ) *
          (∫ p in deltaPlus γ, genAngerNormIntegrand ((α : ℂ) + γ * μ) x y p.1 *
            genAngerNormIntegrand ((β : ℂ) - γ * μ) x y p.2) -
        2 * Real.pi * Complex.I * Complex.exp (-Complex.I * Real.pi * μ) *
          (∫ p in deltaMinus γ, genAngerNormIntegrand ((α : ℂ) + γ * μ) x y p.1 *
            genAngerNormIntegrand ((β : ℂ) - γ * μ) x y p.2) :=
  lercheNewberger_genAnger_gt_half_complex (α : ℂ) (β : ℂ) hμ (by linarith) hγ1 x y

private lemma cexp_I_pi_div_two : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) = Complex.I := by
  rw [show Complex.I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]; simp

private lemma cexp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * (Real.pi : ℂ) / 2) = -Complex.I := by
  rw [show -Complex.I * (Real.pi : ℂ) / 2 = -(Complex.I * (Real.pi : ℂ) / 2) by ring,
    Complex.exp_neg, cexp_I_pi_div_two, inv_I]

private lemma integral_deltaPlus_one_half (m : ℕ) :
    (∫ p in deltaPlus 1,
      genAngerNormIntegrand (1 / 2 : ℂ) (0 : Fin m → ℂ) 0 p.1 *
        genAngerNormIntegrand (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 p.2) =
      (2 - (Real.pi : ℂ) - 2 * Complex.I) / (2 * (Real.pi : ℂ) ^ 2) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let P : ℝ × ℝ → ℂ := fun p ↦ genAngerNormIntegrand (1 / 2 : ℂ) (0 : Fin m → ℂ) 0 p.1 *
    genAngerNormIntegrand (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 p.2
  have hP_int : IntegrableOn P S volume :=
    integrableOn_genAngerNormIntegrand_prod (1 / 2 : ℂ) (-(1 / 2 : ℂ)) 0 0
  have hdp_sub : deltaPlus 1 ⊆ S := fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  rw [← Set.inter_eq_self_of_subset_right hdp_sub,
    ← MeasureTheory.setIntegral_indicator (measurableSet_deltaPlus 1), Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (hP_int.indicator (measurableSet_deltaPlus 1))]
  let c : ℂ := (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹
  have hθ_eq : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (∫ φ in Set.Icc (-Real.pi) Real.pi, (deltaPlus 1).indicator P (θ, φ)) =
        (Set.Icc (-Real.pi) 0).indicator
          (fun θ ↦ c * (2 * (Complex.exp (Complex.I / 2 * θ) - 1))) θ := by
    intro θ hθ; by_cases hθ0 : θ ≤ 0
    · rw [Set.indicator_of_mem (s := Set.Icc (-Real.pi) 0) ⟨hθ.1, hθ0⟩]
      have hind : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi, (deltaPlus 1).indicator P (θ, φ) =
          (Set.Icc (θ + Real.pi) Real.pi).indicator (fun φ ↦ P (θ, φ)) φ := fun φ hφ ↦ by
        by_cases hmem : θ + Real.pi ≤ φ
        · rw [Set.indicator_of_mem (s := deltaPlus 1) ⟨hθ.1, hθ.2, hφ.1, hφ.2, by linarith⟩,
            Set.indicator_of_mem (s := Set.Icc (θ + Real.pi) Real.pi) ⟨hmem, hφ.2⟩]
        · rw [Set.indicator_of_notMem (s := deltaPlus 1) (fun h ↦ hmem (by linarith [h.2.2.2.2])),
            Set.indicator_of_notMem (s := Set.Icc (θ + Real.pi) Real.pi) (fun h ↦ hmem h.1)]
      have hP_rw (φ : ℝ) : P (θ, φ) =
          (c * Complex.exp (Complex.I / 2 * θ)) * Complex.exp (-Complex.I / 2 * φ) := by
        dsimp [P, c]; simp only [genAngerNormIntegrand_apply, genAngerIntegrand_apply,
          genAngerPhase_zero, sub_zero]
        rw [show Complex.I * ((1 / 2 : ℂ) * θ) = Complex.I / 2 * θ by ring,
          show Complex.I * (-(1 / 2 : ℂ) * φ) = -Complex.I / 2 * φ by ring]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hind,
        MeasureTheory.setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc_left (by linarith [hθ.1])),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : θ + Real.pi ≤ Real.pi)]
      simp_rw [hP_rw, intervalIntegral.integral_const_mul]
      rw [integral_cexp_mul_real_eq _ _ (show (-Complex.I / 2 : ℂ) ≠ 0 by simp),
        show (-Complex.I / 2 : ℂ)⁻¹ = 2 * Complex.I from
          inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq),
        show -Complex.I / 2 * (Real.pi : ℂ) = -Complex.I * (Real.pi : ℂ) / 2 by ring,
        cexp_neg_I_pi_div_two, show Complex.exp (-Complex.I / 2 * ((θ + Real.pi : ℝ) : ℂ)) =
            -Complex.I * Complex.exp (-Complex.I / 2 * θ) by
          rw [show -Complex.I / 2 * ((θ + Real.pi : ℝ) : ℂ) = -Complex.I * (Real.pi : ℂ) / 2 +
            (-Complex.I / 2 * θ) by push_cast; ring, Complex.exp_add, cexp_neg_I_pi_div_two] ]
      have hexp_inv : Complex.exp (Complex.I / 2 * θ) * Complex.exp (-Complex.I / 2 * θ) = 1 := by
        rw [← Complex.exp_add, show Complex.I / 2 * (θ : ℂ) + -Complex.I / 2 * θ = 0 by ring,
          Complex.exp_zero]
      linear_combination 2 * c * Complex.exp (Complex.I / 2 * θ) *
        (Complex.exp (-Complex.I / 2 * θ) - 1) * Complex.I_sq - 2 * c * hexp_inv
    · rw [Set.indicator_of_notMem (s := Set.Icc (-Real.pi) 0) (fun h ↦ hθ0 h.2),
        MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun φ hφ ↦
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2.2.2.2, hφ.2]) _),
        MeasureTheory.integral_zero]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hθ_eq,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right Real.pi_pos.le),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≤ 0),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuous_cexp_mul_real (Complex.I / 2)).intervalIntegrable
      _ _) intervalIntegrable_const,
    integral_cexp_mul_real_eq _ _ (show (Complex.I / 2 : ℂ) ≠ 0 by simp),
    intervalIntegral.integral_const, show (Complex.I / 2 : ℂ)⁻¹ = -2 * Complex.I from
      inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq),
    show Complex.I / 2 * ((0 : ℝ) : ℂ) = 0 by simp, show Complex.I / 2 * ((-Real.pi : ℝ) : ℂ) =
      -Complex.I * (Real.pi : ℂ) / 2 by push_cast; ring, Complex.exp_zero, cexp_neg_I_pi_div_two]
  simp only [Complex.real_smul, zero_sub, Complex.ofReal_neg, mul_one]; dsimp [c]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; linear_combination -2 * Complex.I_sq

/-- Counterexample refuting the literal Eq. (22) with `exp(± 2 i π μ)` factors:
at `x = y = 0`, `α = β = 0`, `γ = 1`, `μ = 1 / 2`, the true sum is `2`, whereas the literal
Eq. (22) right-hand side evaluates to `0`. -/
theorem erratum_eq22_counterexample (m : ℕ) :
    let x : Fin m → ℂ := 0; let y : Fin m → ℂ := 0
    let α : ℤ := 0; let β : ℤ := 0; let γ : ℝ := 1; let μ : ℂ := 1 / 2
    (∑' n : ℤ, (-1 : ℂ) ^ n * genAnger ((α : ℂ) - γ * n) x y *
        genAnger ((β : ℂ) + γ * n) x y / (n + μ) = 2) ∧
      (Real.pi / Complex.sin (Real.pi * μ) *
          genAnger ((α : ℂ) + γ * μ) x y * genAnger ((β : ℂ) - γ * μ) x y +
        2 * Real.pi * Complex.I * Complex.exp (2 * Complex.I * Real.pi * μ) *
          (∫ p in deltaPlus γ, genAngerNormIntegrand ((α : ℂ) + γ * μ) x y p.1 *
            genAngerNormIntegrand ((β : ℂ) - γ * μ) x y p.2) -
        2 * Real.pi * Complex.I * Complex.exp (-2 * Complex.I * Real.pi * μ) *
          (∫ p in deltaMinus γ, genAngerNormIntegrand ((α : ℂ) + γ * μ) x y p.1 *
            genAngerNormIntegrand ((β : ℂ) - γ * μ) x y p.2) = 0) ∧
      (∑' n : ℤ, (-1 : ℂ) ^ n * genAnger ((α : ℂ) - γ * n) x y *
          genAnger ((β : ℂ) + γ * n) x y / (n + μ) ≠
        Real.pi / Complex.sin (Real.pi * μ) *
          genAnger ((α : ℂ) + γ * μ) x y * genAnger ((β : ℂ) - γ * μ) x y +
        2 * Real.pi * Complex.I * Complex.exp (2 * Complex.I * Real.pi * μ) *
          (∫ p in deltaPlus γ, genAngerNormIntegrand ((α : ℂ) + γ * μ) x y p.1 *
            genAngerNormIntegrand ((β : ℂ) - γ * μ) x y p.2) -
        2 * Real.pi * Complex.I * Complex.exp (-2 * Complex.I * Real.pi * μ) *
          (∫ p in deltaMinus γ, genAngerNormIntegrand ((α : ℂ) + γ * μ) x y p.1 *
            genAngerNormIntegrand ((β : ℂ) - γ * μ) x y p.2)) := by
  dsimp only
  have hlhs : ∑' n : ℤ, (-1 : ℂ) ^ n * genAnger (((0 : ℤ) : ℂ) - (1 : ℝ) * n)
      (0 : Fin m → ℂ) 0 * genAnger (((0 : ℤ) : ℂ) + (1 : ℝ) * n) (0 : Fin m → ℂ) 0 /
      (n + (1 / 2 : ℂ)) = 2 := by
    simp_rw [show ∀ n : ℤ, (-1 : ℂ) ^ n * genAnger (((0 : ℤ) : ℂ) - (1 : ℝ) * n)
        (0 : Fin m → ℂ) 0 * genAnger (((0 : ℤ) : ℂ) + (1 : ℝ) * n) (0 : Fin m → ℂ) 0 /
        (n + (1 / 2 : ℂ)) = if n = 0 then (2 : ℂ) else 0 from fun n ↦ by
      rw [show ((0 : ℤ) : ℂ) - ((1 : ℝ) : ℂ) * n = ((-n : ℤ) : ℂ) by push_cast; ring,
        show ((0 : ℤ) : ℂ) + ((1 : ℝ) : ℂ) * n = (n : ℂ) by push_cast; ring,
        genAnger_int_zero_zero (-n), genAnger_int_zero_zero n]
      by_cases hn : n = 0 <;> simp [hn, neg_ne_zero.mpr], tsum_ite_eq]
  have hμ : ∀ k : ℤ, (1 / 2 : ℂ) ≠ k := fun k hk ↦ by
    have : (1 : ℤ) = 2 * k := by exact_mod_cast (by linear_combination 2 * hk : (1 : ℂ) = 2 * k)
    omega
  have hrep := lercheNewberger_genAnger_gt_half (0 : ℤ) (0 : ℤ) hμ
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl (0 : Fin m → ℂ) 0
  have hsin : Complex.sin (Real.pi * (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = Real.pi / 2 by ring, Complex.sin_pi_div_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA1 : genAnger (1 / 2 : ℂ) (0 : Fin m → ℂ) 0 = 2 / Real.pi := by
    rw [genAnger_zero_zero_of_ne_zero (by norm_num), hsin]; field_simp [hpi]
  have hA2 : genAnger (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 = 2 / Real.pi := by
    rw [genAnger_zero_zero_of_ne_zero (by norm_num), show (Real.pi : ℂ) * -(1 / 2 : ℂ) =
      -(Real.pi / 2) by ring, Complex.sin_neg, Complex.sin_pi_div_two]; field_simp [hpi]
  have hIp := integral_deltaPlus_one_half m
  simp only [Int.cast_zero, Complex.ofReal_one, one_mul, zero_add, zero_sub] at hlhs hrep ⊢
  rw [hlhs, hsin, hA1, hA2, show Complex.I * (Real.pi : ℂ) * (1 / 2 : ℂ) =
      Complex.I * Real.pi / 2 by ring, cexp_I_pi_div_two, show -Complex.I * (Real.pi : ℂ) *
      (1 / 2 : ℂ) = -Complex.I * Real.pi / 2 by ring, cexp_neg_I_pi_div_two] at hrep
  erw [hIp] at hrep
  set Im := ∫ p in deltaMinus 1, genAngerNormIntegrand (1 / 2 : ℂ) (0 : Fin m → ℂ) 0 p.1 *
    genAngerNormIntegrand (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 p.2
  have hIm_eq : Im = (2 - (Real.pi : ℂ) + 2 * Complex.I) / (2 * (Real.pi : ℂ) ^ 2) := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) ((?_ :
        2 * (Real.pi : ℂ) * Im = (2 - (Real.pi : ℂ) + 2 * Complex.I) / (Real.pi : ℂ)).trans
      (by field_simp [hpi]))
    rw [show (2 - (Real.pi : ℂ) + 2 * Complex.I) / (Real.pi : ℂ) = (Real.pi : ℂ) / 1 *
        (2 / Real.pi) * (2 / Real.pi) + 2 * (Real.pi : ℂ) * Complex.I * Complex.I *
        ((2 - (Real.pi : ℂ) - 2 * Complex.I) / (2 * (Real.pi : ℂ) ^ 2)) - 2 by
      rw [mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]; field_simp [hpi]; ring]
    linear_combination hrep + 2 * (Real.pi : ℂ) * Im * Complex.I_sq
  have hlit : (Real.pi : ℂ) / Complex.sin (Real.pi * (1 / 2 : ℂ)) *
        genAnger (1 / 2 : ℂ) (0 : Fin m → ℂ) 0 * genAnger (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 +
      2 * Real.pi * Complex.I * Complex.exp (2 * Complex.I * Real.pi * (1 / 2 : ℂ)) *
        (∫ p in deltaPlus 1, genAngerNormIntegrand (1 / 2 : ℂ) (0 : Fin m → ℂ) 0 p.1 *
          genAngerNormIntegrand (-(1 / 2 : ℂ)) (0 : Fin m → ℂ) 0 p.2) -
      2 * Real.pi * Complex.I *
        Complex.exp (-2 * Complex.I * Real.pi * (1 / 2 : ℂ)) * Im = 0 := by
    rw [hsin, hA1, hA2, hIm_eq, show 2 * Complex.I * (Real.pi : ℂ) * (1 / 2 : ℂ) =
        Real.pi * Complex.I by ring, Complex.exp_pi_mul_I,
      show -2 * Complex.I * (Real.pi : ℂ) * (1 / 2 : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    erw [hIp]; field_simp [hpi]; linear_combination 4 * Complex.I_sq
  refine ⟨hlhs, hlit, ?_⟩; rw [hlhs]; erw [hlit]; norm_num

end Papers.arxiv_2201_00630
