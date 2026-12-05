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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2212_11949.AiryCases
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Scaled Modified Bessel Functions and Bateman–Macdonald and Bessel-Exponential 2-OPS
Scaled modified Bessel functions (`scaledBesselI`, `scaledBesselK`), Bateman–Macdonald
(`batemanW0`, `batemanW1`), and Bessel-exponential (`caseIIW0`, `caseIIW1`) 2-OPS weights on
`(0, ∞)` under standard Lean axioms. Source discrepancies: None. -/
public section
noncomputable section
namespace Papers.arxiv_2212_11949
open Filter MeasureTheory Polynomial Set
open scoped Nat Topology
/-! ### Scaled Modified Bessel Functions -/
section ScaledBessel
/-- Scaled Bessel function `ω_ν(x) = x ^ (ν / 2) * I_ν(2 * √x)` under standard Lean axioms. -/
def scaledBesselI (ν x : ℝ) : ℝ := x ^ (ν / 2) * Real.besselI ν (2 * Real.sqrt x)
/-- Definitional unfolding of `scaledBesselI` under standard Lean axioms. -/
theorem scaledBesselI_def : scaledBesselI = fun ν x ↦
    x ^ (ν / 2) * Real.besselI ν (2 * Real.sqrt x) := by rfl
@[simp] theorem scaledBesselI_apply (ν x : ℝ) :
    scaledBesselI ν x = x ^ (ν / 2) * Real.besselI ν (2 * Real.sqrt x) := by rfl
/-- Scaled Bessel function `ρ_ν(x) = 2 * x ^ (ν / 2) * K_ν(2 * √x)` under standard Lean axioms. -/
def scaledBesselK (ν x : ℝ) : ℝ := 2 * x ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt x)
/-- Definitional unfolding of `scaledBesselK` under standard Lean axioms. -/
theorem scaledBesselK_def : scaledBesselK = fun ν x ↦
    2 * x ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt x) := by rfl
@[simp] theorem scaledBesselK_apply (ν x : ℝ) :
    scaledBesselK ν x = 2 * x ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt x) := by rfl
/-- Positivity of `scaledBesselI ν x` for `-1 < ν` and `0 < x` under standard Lean axioms. -/
theorem scaledBesselI_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) : 0 < scaledBesselI ν x :=
  mul_pos (Real.rpow_pos_of_pos hx _)
    (Real.besselI_pos hν (mul_pos two_pos (Real.sqrt_pos.mpr hx)))
/-- Positivity of `scaledBesselK ν x` for `0 < x` under standard Lean axioms. -/
theorem scaledBesselK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < scaledBesselK ν x :=
  mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hx _))
    (Real.besselK_pos ν (mul_pos two_pos (Real.sqrt_pos.mpr hx)))
private lemma hasDerivAt_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) ((Real.sqrt x)⁻¹) x := by
  refine (((Real.hasDerivAt_rpow_const (x := x) (p := 1 / 2)
    (Or.inl hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall Real.sqrt_eq_rpow)).const_mul 2).congr_deriv ?_
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring
private lemma rpow_sub_one_eq_mul_inv {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ (a - 1) = x ^ a * x⁻¹ := by rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, sub_eq_add_neg]
/-- Recurrence `x * ω_{ν-1}(x) = ν * ω_ν(x) + ω_{ν+1}(x)` (`0 < x`) under standard Lean axioms. -/
theorem mul_scaledBesselI_sub_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x * scaledBesselI (ν - 1) x = ν * scaledBesselI ν x + scaledBesselI (ν + 1) x := by
  simp only [scaledBesselI_apply]; rw [← mul_assoc x,
    show x * x ^ ((ν - 1) / 2) = x ^ (ν / 2) * Real.sqrt x by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]; congr 1; ring,
    show x ^ ((ν + 1) / 2) = x ^ (ν / 2) * Real.sqrt x by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; congr 1; ring]
  linear_combination -x ^ (ν / 2) / 2 * Real.two_mul_self_mul_besselI ν (2 * Real.sqrt x)
/-- Derivative identity `(ω_ν)'(x) = ω_{ν - 1}(x)` for `0 < x` under standard Lean axioms. -/
theorem hasDerivAt_scaledBesselI (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (scaledBesselI ν) (scaledBesselI (ν - 1) x) x := by
  have h2sx : 2 * Real.sqrt x ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr hx)).ne'
  refine (((Real.hasDerivAt_rpow_const (x := x) (p := ν / 2) (Or.inl hx.ne')).mul
    ((Real.hasDerivAt_besselI ν h2sx).comp x (hasDerivAt_two_mul_sqrt hx))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (scaledBesselI_apply ν t).symm)).congr_deriv ?_
  dsimp only [Function.comp_apply]; have hrec := mul_scaledBesselI_sub_one ν hx
  simp only [scaledBesselI_apply] at hrec ⊢; rw [rpow_sub_one_eq_mul_inv hx (ν / 2)]
  have hp_up : x ^ (ν / 2) * (Real.sqrt x)⁻¹ = x⁻¹ * x ^ ((ν + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, mul_comm x⁻¹,
      ← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
  rw [show ν / (2 * Real.sqrt x) = ν * 2⁻¹ * (Real.sqrt x)⁻¹ by
        rw [div_eq_mul_inv, mul_inv, mul_assoc],
    show x ^ (ν / 2) * ((Real.besselI (ν + 1) (2 * Real.sqrt x) +
        ν * 2⁻¹ * (Real.sqrt x)⁻¹ * Real.besselI ν (2 * Real.sqrt x)) * (Real.sqrt x)⁻¹) =
      (x ^ (ν / 2) * (Real.sqrt x)⁻¹) * Real.besselI (ν + 1) (2 * Real.sqrt x) +
        ν / 2 * ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) * x ^ (ν / 2) *
          Real.besselI ν (2 * Real.sqrt x) by ring,
    show (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ = x⁻¹ by rw [← mul_inv, Real.mul_self_sqrt hx.le],
    hp_up, show ν / 2 * (x ^ (ν / 2) * x⁻¹) * Real.besselI ν (2 * Real.sqrt x) +
        (x⁻¹ * x ^ ((ν + 1) / 2) * Real.besselI (ν + 1) (2 * Real.sqrt x) +
          ν / 2 * x⁻¹ * x ^ (ν / 2) * Real.besselI ν (2 * Real.sqrt x)) =
      x⁻¹ * (ν * (x ^ (ν / 2) * Real.besselI ν (2 * Real.sqrt x)) +
        x ^ ((ν + 1) / 2) * Real.besselI (ν + 1) (2 * Real.sqrt x)) by ring,
    ← hrec, inv_mul_cancel_left₀ hx.ne']
/-- Explicit `deriv` form of `hasDerivAt_scaledBesselI` on `(0, ∞)` under standard Lean axioms. -/
theorem deriv_scaledBesselI (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (scaledBesselI ν) x = scaledBesselI (ν - 1) x := (hasDerivAt_scaledBesselI ν hx).deriv
/-- Derivative of `t ↦ t ^ (β + 1) * ρ_{α - β}(t)` on `(0, ∞)` under standard Lean axioms. -/
theorem hasDerivAt_rpow_mul_scaledBesselK (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (β + 1) * scaledBesselK (α - β) t)
      ((α + 1) * x ^ β * scaledBesselK (α - β) x - x ^ β * scaledBesselK (α - β + 1) x) x := by
  let μ : ℝ := (α + β) / 2 + 1
  have h2sx : 0 < 2 * Real.sqrt x := mul_pos two_pos (Real.sqrt_pos.mpr hx)
  have hcongr : (fun t : ℝ ↦ t ^ (β + 1) * scaledBesselK (α - β) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ 2 * t ^ μ * Real.besselK (α - β) (2 * Real.sqrt t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht; simp only [scaledBesselK_apply]
    linear_combination 2 * Real.besselK (α - β) (2 * Real.sqrt t) *
      (by rw [← Real.rpow_add ht]; congr 1; dsimp [μ]; ring :
        t ^ (β + 1) * t ^ ((α - β) / 2) = t ^ μ)
  have hdK := (Real.hasDerivAt_besselK (α - β) h2sx).congr_deriv
    ((Real.hasDerivAt_besselK (α - β) h2sx).deriv.symm.trans (Real.deriv_besselK (α - β) h2sx))
  refine ((((Real.hasDerivAt_rpow_const (x := x) (p := μ) (Or.inl hx.ne')).const_mul 2).mul
    (hdK.comp x (hasDerivAt_two_mul_sqrt hx))).congr_of_eventuallyEq hcongr).congr_deriv ?_
  dsimp only [Function.comp_apply]; simp only [scaledBesselK_apply]
  have hp1 : x ^ (μ - 1) = x ^ β * x ^ ((α - β) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; dsimp [μ]; ring
  rw [show (α - β) / (2 * Real.sqrt x) = (α - β) * 2⁻¹ * (Real.sqrt x)⁻¹ by
      rw [div_eq_mul_inv, mul_inv, mul_assoc],
    show 2 * (μ * x ^ (μ - 1)) * Real.besselK (α - β) (2 * Real.sqrt x) +
      2 * x ^ μ * (((α - β) * 2⁻¹ * (Real.sqrt x)⁻¹ * Real.besselK (α - β) (2 * Real.sqrt x) -
        Real.besselK (α - β + 1) (2 * Real.sqrt x)) * (Real.sqrt x)⁻¹) =
    2 * μ * x ^ (μ - 1) * Real.besselK (α - β) (2 * Real.sqrt x) + (α - β) *
      (x ^ μ * ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹)) * Real.besselK (α - β) (2 * Real.sqrt x) -
      2 * (x ^ μ * (Real.sqrt x)⁻¹) * Real.besselK (α - β + 1) (2 * Real.sqrt x) by ring,
    show x ^ μ * ((Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) = x ^ (μ - 1) by
      rw [← mul_inv, Real.mul_self_sqrt hx.le, rpow_sub_one_eq_mul_inv hx μ], hp1,
    show x ^ μ * (Real.sqrt x)⁻¹ = x ^ β * x ^ ((α - β + 1) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1; dsimp [μ]; ring]; dsimp [μ]; ring
end ScaledBessel
/-! ### Bateman–Macdonald Classical 2-OPS Weights -/
section BatemanMacdonald
/-- Primary Bateman–Macdonald weight `w_0^{α,β}(x)` under standard Lean axioms. -/
def batemanW0 (α β x : ℝ) : ℝ :=
  (Real.Gamma (1 + α) * Real.Gamma (1 + β))⁻¹ * x ^ β * scaledBesselK (α - β) x
/-- Definitional unfolding of `batemanW0` under standard Lean axioms. -/
theorem batemanW0_def : batemanW0 = fun α β x ↦
    (Real.Gamma (1 + α) * Real.Gamma (1 + β))⁻¹ * x ^ β * scaledBesselK (α - β) x := by rfl
@[simp] theorem batemanW0_apply (α β x : ℝ) : batemanW0 α β x =
    (Real.Gamma (1 + α) * Real.Gamma (1 + β))⁻¹ * x ^ β * scaledBesselK (α - β) x := by rfl
/-- Secondary Bateman–Macdonald weight `w_1^{α,β}(x)` under standard Lean axioms. -/
def batemanW1 (α β x : ℝ) : ℝ := -(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹ *
  ((α + 1) * x ^ β * scaledBesselK (α - β) x - x ^ β * scaledBesselK (α - β + 1) x)
/-- Definitional unfolding of `batemanW1` under standard Lean axioms. -/
theorem batemanW1_def : batemanW1 = fun α β x ↦ -(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹ *
    ((α + 1) * x ^ β * scaledBesselK (α - β) x - x ^ β * scaledBesselK (α - β + 1) x) := by rfl
@[simp] theorem batemanW1_apply (α β x : ℝ) : batemanW1 α β x =
    -(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹ *
      ((α + 1) * x ^ β * scaledBesselK (α - β) x - x ^ β * scaledBesselK (α - β + 1) x) := by rfl
/-- Derivative form of `batemanW1 α β` on `(0, ∞)` under standard Lean axioms. -/
theorem batemanW1_eq_neg_mul_deriv (α β : ℝ) {x : ℝ} (hx : 0 < x) : batemanW1 α β x =
    -(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹ *
      deriv (fun t : ℝ ↦ t ^ (β + 1) * scaledBesselK (α - β) t) x := by
  rw [batemanW1_apply, (hasDerivAt_rpow_mul_scaledBesselK α β hx).deriv]
private lemma integrableOn_and_integral_rpow_mul_scaledBesselK {μ ν : ℝ}
    (h : |ν| < 2 * μ + ν + 2) :
    IntegrableOn (fun x : ℝ ↦ x ^ μ * scaledBesselK ν x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ μ * scaledBesselK ν x =
        Real.Gamma (μ + 1) * Real.Gamma (μ + ν + 1) := by
  let s : ℝ := 2 * μ + ν + 2; let f : ℝ → ℝ := fun u ↦ u ^ (s - 1) * Real.besselK ν u
  have hf : IntegrableOn (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1) • f (2 * x ^ (1 / 2 : ℝ))) (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff' (fun y ↦ f (2 * y)) (by norm_num : (1 / 2 : ℝ) ≠ 0)).mpr
      ((integrableOn_Ioi_comp_mul_left_iff f 0 two_pos).mpr
        (by simpa using Real.integrableOn_rpow_mul_besselK h))
  have hpoint : ∀ x ∈ Ioi (0 : ℝ), x ^ μ * scaledBesselK ν x = (2 : ℝ) ^ (3 - s) *
      (((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) • f (2 * x ^ (1 / 2 : ℝ))) := fun x (hx : 0 < x) ↦ by
    dsimp only [f, smul_eq_mul]; rw [scaledBesselK_apply, Real.sqrt_eq_rpow,
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    have h1 : (2 : ℝ) ^ (3 - s) * (2 : ℝ) ^ (s - 1) = 4 := by
      rw [← Real.rpow_add two_pos, show 3 - s + (s - 1) = 2 by ring]; norm_num
    have hp_x : x ^ ((1 / 2 : ℝ) - 1) * x ^ ((1 / 2 : ℝ) * (s - 1)) = x ^ μ * x ^ (ν / 2) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; dsimp [s]; ring
    rw [mul_assoc 2, ← mul_assoc, ← mul_assoc]
    linear_combination (1 / 2 : ℝ) * (x ^ ((1 / 2 : ℝ) - 1) * x ^ ((1 / 2 : ℝ) * (s - 1))) *
      Real.besselK ν (2 * x ^ (1 / 2 : ℝ)) * (-h1) +
      2 * Real.besselK ν (2 * x ^ (1 / 2 : ℝ)) * (-hp_x)
  refine ⟨IntegrableOn.congr_fun ((hf.const_mul (1 / 2)).const_mul ((2 : ℝ) ^ (3 - s)))
    (fun x hx ↦ by simpa only [smul_eq_mul, mul_assoc] using (hpoint x hx).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_comp_rpow_Ioi_of_pos (g := fun y ↦ f (2 * y)) (by norm_num : (0 : ℝ) < 1 / 2),
    integral_comp_mul_left_Ioi f 0 two_pos, mul_zero, smul_eq_mul]
  dsimp only [f]; rw [Real.integral_rpow_mul_besselK h,
    show (s - ν) / 2 = μ + 1 by dsimp [s]; ring, show (s + ν) / 2 = μ + ν + 1 by dsimp [s]; ring]
  linear_combination Real.Gamma (μ + 1) * Real.Gamma (μ + ν + 1) * (2 : ℝ)⁻¹ *
    (by rw [← Real.rpow_add two_pos, show 3 - s + (s - 2) = 1 by ring, Real.rpow_one] :
      (2 : ℝ) ^ (3 - s) * (2 : ℝ) ^ (s - 2) = 2)
private lemma pow_mul_rpow_scaledBesselK_props {β ν : ℝ} (hβ : -1 < β) (hν : -1 < β + ν) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (x ^ β * scaledBesselK ν x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ n * (x ^ β * scaledBesselK ν x) =
        Real.Gamma ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + β + ν + 1) := by
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      x ^ n * (x ^ β * scaledBesselK ν x) = x ^ ((n : ℝ) + β) * scaledBesselK ν x :=
    fun x (hx : 0 < x) ↦ by rw [← mul_assoc, ← Real.rpow_natCast x n, ← Real.rpow_add hx]
  have h0 := integrableOn_and_integral_rpow_mul_scaledBesselK (μ := (n : ℝ) + β) (ν := ν)
    (abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],
      by linarith [Nat.cast_nonneg (α := ℝ) n]⟩)
  exact ⟨IntegrableOn.congr_fun h0.1 (fun x hx ↦ (hpt x hx).symm) measurableSet_Ioi,
    by rw [setIntegral_congr_fun measurableSet_Ioi hpt, h0.2, add_assoc]⟩
/-- Moment integrability of `batemanW0 α β` on `(0, ∞)` under standard Lean axioms. -/
theorem integrableOn_pow_mul_batemanW0 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * batemanW0 α β x) (Ioi 0) :=
  IntegrableOn.congr_fun (((pow_mul_rpow_scaledBesselK_props hβ (ν := α - β) (by linarith)
    n).1).const_mul (Real.Gamma (1 + α) * Real.Gamma (1 + β))⁻¹)
    (fun x _ ↦ by simp only [batemanW0_apply]; ring) measurableSet_Ioi
/-- Moment integrability of `batemanW1 α β` on `(0, ∞)` under standard Lean axioms. -/
theorem integrableOn_pow_mul_batemanW1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * batemanW1 α β x) (Ioi 0) :=
  IntegrableOn.congr_fun ((((pow_mul_rpow_scaledBesselK_props hβ (ν := α - β) (by linarith)
      n).1.const_mul (α + 1)).sub (pow_mul_rpow_scaledBesselK_props hβ (ν := α - β + 1)
      (by linarith) n).1).const_mul (-(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹))
    (fun x _ ↦ by dsimp only [Pi.sub_apply]; rw [batemanW1_apply]; ring) measurableSet_Ioi
private lemma gamma_nat_add_eq_prod {a : ℝ} (ha : -1 < a) (n : ℕ) : Real.Gamma ((n : ℝ) + a + 1) =
    Real.Gamma (1 + a) * ∏ j ∈ Finset.range n, (a + (j : ℝ) + 1) := by
  induction n with
  | zero => simp [add_comm]
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + a + 1 = ((m : ℝ) + a + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m]), ih, Finset.prod_range_succ]
    ring
/-- Exact `n`-th moment of `batemanW0 α β` on `(0, ∞)` under standard Lean axioms. -/
theorem integral_pow_mul_batemanW0 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * batemanW0 α β x =
      ∏ j ∈ Finset.range n, (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1) := by
  rw [show (fun x : ℝ ↦ x ^ n * batemanW0 α β x) = fun x : ℝ ↦
      (Real.Gamma (1 + α) * Real.Gamma (1 + β))⁻¹ * (x ^ n * (x ^ β * scaledBesselK (α - β) x))
      from funext fun x ↦ by simp only [batemanW0_apply]; ring,
    integral_const_mul, (pow_mul_rpow_scaledBesselK_props hβ (ν := α - β) (by linarith) n).2,
    show (n : ℝ) + β + (α - β) + 1 = (n : ℝ) + α + 1 by ring,
    gamma_nat_add_eq_prod hβ n, gamma_nat_add_eq_prod hα n, Finset.prod_mul_distrib]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < 1 + α)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + β)).ne']
/-- Exact `m`-th moment of `batemanW1 α β` on `(0, ∞)` under standard Lean axioms. -/
theorem integral_pow_mul_batemanW1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ m * batemanW1 α β x = ((m : ℝ) / ((1 + α) * (1 + β))) *
      ∏ j ∈ Finset.range m, (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1) := by
  have hm0 := pow_mul_rpow_scaledBesselK_props hβ (ν := α - β) (by linarith) m
  have hm1 := pow_mul_rpow_scaledBesselK_props hβ (ν := α - β + 1) (by linarith) m
  rw [show (fun x : ℝ ↦ x ^ m * batemanW1 α β x) = fun x : ℝ ↦
      -(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹ *
        ((α + 1) * (x ^ m * (x ^ β * scaledBesselK (α - β) x)) -
          (x ^ m * (x ^ β * scaledBesselK (α - β + 1) x))) from
      funext fun x ↦ by simp only [batemanW1_apply]; ring,
    integral_const_mul, integral_sub (hm0.1.const_mul (α + 1)) hm1.1, integral_const_mul,
    hm0.2, hm1.2, show (m : ℝ) + β + (α - β) + 1 = (m : ℝ) + α + 1 by ring,
    show (m : ℝ) + β + (α - β + 1) + 1 = ((m : ℝ) + α + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) + α + 1 ≠ 0),
    show 2 + α = (1 + α) + 1 by ring, Real.Gamma_add_one (by linarith : 1 + α ≠ 0),
    show 2 + β = (1 + β) + 1 by ring, Real.Gamma_add_one (by linarith : 1 + β ≠ 0),
    gamma_nat_add_eq_prod hβ m, gamma_nat_add_eq_prod hα m, Finset.prod_mul_distrib]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < 1 + α)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + β)).ne',
    (by linarith : 1 + α ≠ 0), (by linarith : 1 + β ≠ 0)]; ring
private lemma alt_binomial_sum_step (N : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (N + 2), (-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℝ) * f k) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * (f (k + 1) - f k) := by
  let a : ℕ → ℝ := fun k ↦ if k ≤ N then (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) else 0
  have hlhs : (∑ k ∈ Finset.range (N + 2),
        (-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℝ) * f k) =
      ((∑ j ∈ Finset.range N, a j * f (j + 1)) - ∑ j ∈ Finset.range N, a (j + 1) * f (j + 1)) +
        (-1 : ℝ) ^ (N + 1) * f 0 + f (N + 1) := by
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ' _ N]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, mul_one, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < N := Finset.mem_range.mp hj
    simp only [a, hjlt.le, Nat.succ_le_of_lt hjlt, ↓reduceIte, Nat.succ_sub_succ_eq_sub,
      Nat.choose_succ_succ, Nat.cast_add]
    rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ']; ring
  have hrhs : (∑ k ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * (f (k + 1) - f k)) =
      (∑ k ∈ Finset.range (N + 1), a k * f (k + 1)) - ∑ k ∈ Finset.range (N + 1), a k * f k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by
      simp only [a, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]; ring
  rw [hlhs, hrhs, Finset.sum_range_succ (fun k ↦ a k * f (k + 1)) N,
    Finset.sum_range_succ' (fun k ↦ a k * f k) N]
  simp only [a, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.zero_le, Nat.sub_zero, Nat.choose_zero_right, mul_one, pow_succ']; ring
private lemma taylor_diff_deg_and_coeff {Q : ℝ[X]} (hd : 1 ≤ Q.natDegree) :
    (Polynomial.taylor 1 Q - Q).natDegree < Q.natDegree ∧
      (Polynomial.taylor 1 Q - Q).coeff (Q.natDegree - 1) =
        (Q.natDegree : ℝ) * Q.leadingCoeff := by
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hd
  have hd_eq := Polynomial.degree_taylor Q 1
  have hlt := degree_sub_lt_left hd_eq ((Polynomial.taylor_eq_zero 1 Q).not.mpr hQ0)
    (Polynomial.leadingCoeff_taylor 1 Q)
  rw [hd_eq, degree_eq_natDegree hQ0] at hlt
  refine ⟨by by_cases h0 : Polynomial.taylor 1 Q - Q = 0
             · rw [h0, natDegree_zero]; exact hd
             · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Q.natDegree = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [hm, Nat.add_sub_cancel, coeff_sub, Polynomial.taylor_coeff,
    eval_eq_sum_range' (Nat.lt_succ_of_le (by simpa [hm] using natDegree_hasseDeriv_le Q m)),
    Finset.sum_range_succ, Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff]
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one, pow_one,
    add_comm 1 m, Nat.choose_succ_self_right,
    show Q.coeff (m + 1) = Q.leadingCoeff by rw [← hm]; rfl]; push_cast; ring
private lemma alt_binomial_eval_poly (N : ℕ) : ∀ Q : ℝ[X],
    (Q.natDegree < N →
      ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * Q.eval (k : ℝ) = 0) ∧
    (Q.natDegree ≤ N → ∑ k ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * Q.eval (k : ℝ) = (N ! : ℝ) * Q.coeff N) := by
  induction N with
  | zero =>
    intro Q; refine ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]; simp
  | succ N ih =>
    intro Q; let ΔQ : ℝ[X] := Polynomial.taylor 1 Q - Q
    have hstep : (∑ k ∈ Finset.range (N + 2),
          (-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℝ) * Q.eval (k : ℝ)) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * ΔQ.eval (k : ℝ) := by
      rw [alt_binomial_sum_step N (fun k ↦ Q.eval (k : ℝ))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [ΔQ, Polynomial.taylor_eval]
    have hΔ0 : Q.natDegree = 0 → ΔQ = 0 := fun hd0 ↦ by
      rw [show ΔQ = Polynomial.taylor 1 Q - Q from rfl, eq_C_of_natDegree_eq_zero hd0,
        Polynomial.taylor_apply, C_comp, sub_self]
    refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · rw [hstep]; rcases Nat.eq_zero_or_pos Q.natDegree with hd0 | hdpos
      · simp [hΔ0 hd0]
      · exact (ih ΔQ).1
          (lt_of_lt_of_le (taylor_diff_deg_and_coeff hdpos).1 (Nat.lt_succ_iff.mp hlt))
    · rcases lt_or_eq_of_le hle with hlt | heq
      · rw [hstep]; rcases Nat.eq_zero_or_pos Q.natDegree with hd0 | hdpos
        · simp [hΔ0 hd0, coeff_eq_zero_of_natDegree_lt hlt]
        · rw [(ih ΔQ).1 (lt_of_lt_of_le (taylor_diff_deg_and_coeff hdpos).1
            (Nat.lt_succ_iff.mp hlt)), coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · have hΔ := taylor_diff_deg_and_coeff (by omega : 1 ≤ Q.natDegree)
        have h1 := hΔ.2; rw [heq, Nat.add_sub_cancel, ← Polynomial.coeff_natDegree, heq] at h1
        rw [hstep, (ih ΔQ).2 (by linarith [hΔ.1]), h1, Nat.factorial_succ, Nat.cast_mul]; ring
private lemma pochhammer_split_prod (a : ℝ) {k N : ℕ} (hk : k ≤ N) (m : ℕ) :
    (∏ j ∈ Finset.range (k + m), (a + (j : ℝ) + 1)) * (∏ j ∈ Finset.Ico k N, (a + (j : ℝ) + 1)) =
      (∏ j ∈ Finset.range N, (a + (j : ℝ) + 1)) *
        ∏ i ∈ Finset.range m, (a + (k : ℝ) + (i : ℝ) + 1) := by
  rw [Finset.prod_range_add _ k m, Finset.range_eq_Ico k, Finset.range_eq_Ico N]
  have hconsec := Finset.prod_Ico_consecutive (fun j : ℕ ↦ a + (j : ℝ) + 1) (Nat.zero_le k) hk
  rw [show (∏ x ∈ Finset.range m, (a + ((k + x : ℕ) : ℝ) + 1)) =
      ∏ i ∈ Finset.range m, (a + (k : ℝ) + (i : ℝ) + 1) from
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring]
  linear_combination (∏ i ∈ Finset.range m, (a + (k : ℝ) + (i : ℝ) + 1)) * hconsec
private lemma bateman_X_pow_eval_pair {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m N : ℕ) :
    let R := (∏ i ∈ Finset.range m, (X + C (α + (i : ℝ) + 1))) *
      (∏ i ∈ Finset.range m, (X + C (β + (i : ℝ) + 1)))
    weightFunctional (Ioi 0) (batemanW0 α β) (integrableOn_pow_mul_batemanW0 hα hβ)
        (X ^ m * monicBatemanPoly α β N) =
      (∏ j ∈ Finset.range N, (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1)) *
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * R.eval (k : ℝ) ∧
    weightFunctional (Ioi 0) (batemanW1 α β) (integrableOn_pow_mul_batemanW1 hα hβ)
        (X ^ m * monicBatemanPoly α β N) =
      ((1 + α) * (1 + β))⁻¹ * (∏ j ∈ Finset.range N, (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1)) *
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * ((X + C (m : ℝ)) * R).eval (k : ℝ) := by
  intro R
  have hexp : X ^ m * monicBatemanPoly α β N = ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * (∏ j ∈ Finset.Ico k N, (α + (j : ℝ) + 1)) *
        (∏ j ∈ Finset.Ico k N, (β + (j : ℝ) + 1))) • X ^ (k + m) := by
    rw [monicBatemanPoly_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul, pow_add]; ring
  have hR : ∀ k : ℕ, R.eval (k : ℝ) = (∏ i ∈ Finset.range m, (α + (k : ℝ) + (i : ℝ) + 1)) *
      ∏ i ∈ Finset.range m, (β + (k : ℝ) + (i : ℝ) + 1) := fun k ↦ by
    simp only [R, eval_mul, eval_prod]; congr 1 <;>
      exact Finset.prod_congr rfl fun i _ ↦ by simp; ring
  have hsplit : ∀ k ≤ N, (∏ j ∈ Finset.Ico k N, (α + (j : ℝ) + 1)) *
        (∏ j ∈ Finset.Ico k N, (β + (j : ℝ) + 1)) *
        (∏ j ∈ Finset.range (k + m), (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1)) =
      (∏ j ∈ Finset.range N, (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1)) * R.eval (k : ℝ) :=
    fun k hkN ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hR k]
      linear_combination (∏ j ∈ Finset.range N, (β + (j : ℝ) + 1)) *
        (∏ i ∈ Finset.range m, (β + (k : ℝ) + (i : ℝ) + 1)) * pochhammer_split_prod α hkN m +
        (∏ j ∈ Finset.range (k + m), (α + (j : ℝ) + 1)) *
        (∏ j ∈ Finset.Ico k N, (α + (j : ℝ) + 1)) * pochhammer_split_prod β hkN m
  refine ⟨?_, ?_⟩ <;> rw [hexp, map_sum, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun k hk ↦ ?_
  · rw [map_smul, smul_eq_mul, weightFunctional_apply]; simp only [eval_X_pow,
      integral_pow_mul_batemanW0 hα hβ (k + m)]
    linear_combination (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) *
      hsplit k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · rw [map_smul, smul_eq_mul, weightFunctional_apply]; simp only [eval_X_pow,
      integral_pow_mul_batemanW1 hα hβ (k + m), div_eq_mul_inv, eval_mul, eval_add, eval_X,
      eval_C, Nat.cast_add]
    linear_combination ((1 + α) * (1 + β))⁻¹ * (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) *
      ((k : ℝ) + (m : ℝ)) * hsplit k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
private lemma monic_and_natDegree_prod_shift (a : ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (X + C (a + (i : ℝ) + 1))).Monic ∧
      (∏ i ∈ Finset.range m, (X + C (a + (i : ℝ) + 1))).natDegree = m := by
  have hmon : ∀ i ∈ Finset.range m, (X + C (a + (i : ℝ) + 1)).Monic := fun _ _ ↦ monic_X_add_C _
  refine ⟨monic_prod_of_monic _ _ hmon, ?_⟩
  rw [natDegree_prod_of_monic _ _ hmon, Finset.sum_congr rfl fun i _ ↦ natDegree_X_add_C _,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
/-- 2-orthogonality of `monicBatemanPoly α β` with respect to `(batemanW0 α β, batemanW1 α β)` on
`(0, ∞)` for `-1 < α` and `-1 < β` under standard Lean axioms. -/
theorem isDOrthogonal_monicBatemanPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let u₀ := weightFunctional (Ioi 0) (batemanW0 α β) (integrableOn_pow_mul_batemanW0 hα hβ)
    let u₁ := weightFunctional (Ioi 0) (batemanW1 α β) (integrableOn_pow_mul_batemanW1 hα hβ)
    IsDOrthogonal 2 (monicBatemanPoly α β) ![u₀, u₁] := by
  intro u₀ u₁; rw [isDOrthogonal_iff_X_pow]
  have hprod_pos : ∀ N : ℕ, 0 < ∏ j ∈ Finset.range N, (α + (j : ℝ) + 1) * (β + (j : ℝ) + 1) :=
    fun N ↦ Finset.prod_pos fun j _ ↦ mul_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  let R : ℕ → ℝ[X] := fun m ↦ (∏ i ∈ Finset.range m, (X + C (α + (i : ℝ) + 1))) *
    ∏ i ∈ Finset.range m, (X + C (β + (i : ℝ) + 1))
  have hR_props : ∀ m : ℕ, (R m).Monic ∧ (R m).natDegree = 2 * m := fun m ↦ by
    obtain ⟨h1, d1⟩ := monic_and_natDegree_prod_shift α m
    obtain ⟨h2, d2⟩ := monic_and_natDegree_prod_shift β m
    exact ⟨h1.mul h2, by dsimp [R]; rw [h1.natDegree_mul' h2.ne_zero, d1, d2]; omega⟩
  refine ⟨by decide, isMonicDegSeq_monicBatemanPoly α β, fun r m N hmN ↦ ?_, fun r m ↦ ?_⟩
  · obtain ⟨hRm, hRd⟩ := hR_props m; obtain ⟨he0, he1⟩ := bateman_X_pow_eval_pair hα hβ m N
    fin_cases r
    · change u₀ (X ^ m * monicBatemanPoly α β N) = 0
      rw [he0, (alt_binomial_eval_poly N (R m)).1 (by rw [hRd]; simpa using hmN), mul_zero]
    · change u₁ (X ^ m * monicBatemanPoly α β N) = 0
      have hdeg : ((X + C (m : ℝ)) * R m).natDegree < N := by
        rw [(monic_X_add_C (m : ℝ)).natDegree_mul' hRm.ne_zero, natDegree_X_add_C, hRd]
        have : 2 * m + 1 < N := by simpa using hmN
        omega
      rw [he1, (alt_binomial_eval_poly N ((X + C (m : ℝ)) * R m)).1 hdeg, mul_zero]
  · obtain ⟨hRm, hRd⟩ := hR_props m; fin_cases r
    · change u₀ (X ^ m * monicBatemanPoly α β (2 * m)) ≠ 0
      rw [(bateman_X_pow_eval_pair hα hβ m (2 * m)).1,
        (alt_binomial_eval_poly (2 * m) (R m)).2 hRd.le,
        show (R m).coeff (2 * m) = 1 by rw [← hRd, hRm.coeff_natDegree], mul_one]
      exact mul_ne_zero (hprod_pos (2 * m)).ne' (by positivity)
    · change u₁ (X ^ m * monicBatemanPoly α β (2 * m + 1)) ≠ 0
      have hQm : ((X + C (m : ℝ)) * R m).Monic := (monic_X_add_C (m : ℝ)).mul hRm
      have hQd : ((X + C (m : ℝ)) * R m).natDegree = 2 * m + 1 := by
        rw [(monic_X_add_C (m : ℝ)).natDegree_mul' hRm.ne_zero, natDegree_X_add_C, hRd]; omega
      have hc : ((X + C (m : ℝ)) * R m).coeff (2 * m + 1) = 1 := by
        rw [← hQd, hQm.coeff_natDegree]
      rw [(bateman_X_pow_eval_pair hα hβ m (2 * m + 1)).2,
        (alt_binomial_eval_poly (2 * m + 1) _).2 hQd.le, hc, mul_one]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero (by linarith) (by linarith)))
        (hprod_pos (2 * m + 1)).ne') (by positivity)
private lemma ortho_iff_of_combo {w₀ w₁ g₀ g₁ : ℝ → ℝ}
    (hw₀ : ∀ n : ℕ, IntegrableOn (fun x ↦ x ^ n * w₀ x) (Ioi 0))
    (hw₁ : ∀ n : ℕ, IntegrableOn (fun x ↦ x ^ n * w₁ x) (Ioi 0))
    (hg₀ : ∀ n : ℕ, IntegrableOn (fun x ↦ x ^ n * g₀ x) (Ioi 0))
    (hg₁ : ∀ n : ℕ, IntegrableOn (fun x ↦ x ^ n * g₁ x) (Ioi 0))
    (c₀ c₁ a b : ℝ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hb : b ≠ 0) (h₀ : ∀ x, w₀ x = c₀ * g₀ x)
    (h₁ : ∀ x, w₁ x = c₁ * (a * g₀ x + b * g₁ x)) (m : ℕ) (P : ℝ[X]) :
    (weightFunctional (Ioi 0) w₀ hw₀ (X ^ m * P) = 0 ∧
      weightFunctional (Ioi 0) w₁ hw₁ (X ^ m * P) = 0) ↔
      (∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * g₀ x = 0 ∧
        ∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * g₁ x = 0) := by
  let I₀ : ℝ := ∫ x in Ioi (0 : ℝ), (X ^ m * P).eval x * g₀ x
  let I₁ : ℝ := ∫ x in Ioi (0 : ℝ), (X ^ m * P).eval x * g₁ x
  have hu₀ : weightFunctional (Ioi 0) w₀ hw₀ (X ^ m * P) = c₀ * I₀ := by
    simp only [weightFunctional_apply, h₀, I₀, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hu₁ : weightFunctional (Ioi 0) w₁ hw₁ (X ^ m * P) = c₁ * (a * I₀ + b * I₁) := by
    simp only [weightFunctional_apply]
    rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ (by rw [h₁]; ring :
          (X ^ m * P).eval x * w₁ x =
            c₁ * (a * ((X ^ m * P).eval x * g₀ x) + b * ((X ^ m * P).eval x * g₁ x))),
      integral_const_mul, integral_add ((integrableOn_eval_mul hg₀ (X ^ m * P)).const_mul a)
        ((integrableOn_eval_mul hg₁ (X ^ m * P)).const_mul b),
      integral_const_mul, integral_const_mul]
  rw [hu₀, hu₁, show (∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * g₀ x) = I₀ from
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp,
    show (∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * g₁ x) = I₁ from
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp]
  refine ⟨fun ⟨e0, e1⟩ ↦ ?_, fun ⟨e0, e1⟩ ↦ by simp [e0, e1]⟩
  have h0' : I₀ = 0 := (mul_eq_zero.mp e0).resolve_left hc₀
  have h1' : a * I₀ + b * I₁ = 0 := (mul_eq_zero.mp e1).resolve_left hc₁
  rw [h0', mul_zero, zero_add] at h1'; exact ⟨h0', (mul_eq_zero.mp h1').resolve_left hb⟩
/-- Positive-weight Macdonald orthogonality equivalence for `(batemanW0 α β, batemanW1 α β)` on
`(0, ∞)` under standard Lean axioms. -/
theorem bateman_ortho_iff_pos_weights {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (P : ℝ[X]) :
    let u₀ := weightFunctional (Ioi 0) (batemanW0 α β) (integrableOn_pow_mul_batemanW0 hα hβ)
    let u₁ := weightFunctional (Ioi 0) (batemanW1 α β) (integrableOn_pow_mul_batemanW1 hα hβ)
    (u₀ (X ^ m * P) = 0 ∧ u₁ (X ^ m * P) = 0) ↔
      (∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * (x ^ β * scaledBesselK (α - β) x) = 0 ∧
        ∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * (x ^ β * scaledBesselK (α - β + 1) x) = 0) :=
  ortho_iff_of_combo (integrableOn_pow_mul_batemanW0 hα hβ) (integrableOn_pow_mul_batemanW1 hα hβ)
    (fun n ↦ (pow_mul_rpow_scaledBesselK_props hβ (ν := α - β) (by linarith) n).1)
    (fun n ↦ (pow_mul_rpow_scaledBesselK_props hβ (ν := α - β + 1) (by linarith) n).1)
    (Real.Gamma (1 + α) * Real.Gamma (1 + β))⁻¹ (-(Real.Gamma (2 + α) * Real.Gamma (2 + β))⁻¹)
    (α + 1) (-1)
    (inv_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'))
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')))
    (neg_ne_zero.mpr one_ne_zero) (fun x ↦ by simp only [batemanW0_apply]; ring)
    (fun x ↦ by simp only [batemanW1_apply]; ring) m P
end BatemanMacdonald
/-! ### Bessel-Exponential 2-OPS Weights -/
section CaseII
/-- Primary Bessel-exponential weight `w_0(x, α)` under standard Lean axioms. -/
def caseIIW0 (α x : ℝ) : ℝ := scaledBesselI α x * Real.exp (-x - 1)
/-- Definitional unfolding of `caseIIW0` under standard Lean axioms. -/
theorem caseIIW0_def : caseIIW0 = fun α x ↦ scaledBesselI α x * Real.exp (-x - 1) := by rfl
@[simp] theorem caseIIW0_apply (α x : ℝ) : caseIIW0 α x = scaledBesselI α x * Real.exp (-x - 1) :=
  by rfl
/-- Secondary Bessel-exponential weight `w_1(x, α)` under standard Lean axioms. -/
def caseIIW1 (α x : ℝ) : ℝ := (scaledBesselI (α + 1) x - scaledBesselI α x) * Real.exp (-x - 1)
/-- Definitional unfolding of `caseIIW1` under standard Lean axioms. -/
theorem caseIIW1_def : caseIIW1 = fun α x ↦
    (scaledBesselI (α + 1) x - scaledBesselI α x) * Real.exp (-x - 1) := by rfl
@[simp] theorem caseIIW1_apply (α x : ℝ) :
    caseIIW1 α x = (scaledBesselI (α + 1) x - scaledBesselI α x) * Real.exp (-x - 1) := by rfl
private lemma hasDerivAt_scaledBesselI_mul_exp (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ scaledBesselI ν t * Real.exp (-t - 1))
      ((scaledBesselI (ν - 1) x - scaledBesselI ν x) * Real.exp (-x - 1)) x :=
  ((hasDerivAt_scaledBesselI ν hx).mul
    (by simpa using (((hasDerivAt_id x).neg.sub_const 1).exp))).congr_deriv (by ring)
/-- Derivative form of `caseIIW1 α` on `(0, ∞)` under standard Lean axioms. -/
theorem caseIIW1_eq_neg_deriv (α : ℝ) {x : ℝ} (hx : 0 < x) :
    caseIIW1 α x = -deriv (fun t : ℝ ↦ scaledBesselI (α + 1) t * Real.exp (-t - 1)) x := by
  have hd := (hasDerivAt_scaledBesselI_mul_exp (α + 1) hx).deriv
  rw [add_sub_cancel_right] at hd; rw [hd, caseIIW1_apply]; ring
private lemma pow_mul_scaledBesselI_exp_props {ν : ℝ} (hν : -1 < ν) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (scaledBesselI ν x * Real.exp (-x))) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * (scaledBesselI ν x * Real.exp (-x))) atTop (𝓝 0) := by
  obtain ⟨_, c₂, _, _, hbd⟩ := Real.exists_besselI_bounds hν
  let A : ℝ := c₂ * 2 ^ ν * Real.exp 2; have hc2 : (0 : ℝ) < 1 / 2 := by norm_num
  let B : ℝ → ℝ := fun x ↦ A * (x ^ ((n : ℝ) + ν + 1 - 1) * Real.exp (-(1 / 2 * x))) +
    2 * A * (x ^ ((n : ℝ) + ν + 3 / 2 - 1) * Real.exp (-(1 / 2 * x)))
  have hB_int : IntegrableOn B (Ioi 0) :=
    ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      hc2 le_rfl).const_mul A).add ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hc2 le_rfl).const_mul (2 * A))
  have hB_top : Tendsto B atTop (𝓝 0) := by
    have ht : ∀ s : ℝ, Tendsto (fun x : ℝ ↦ x ^ s * Real.exp (-(1 / 2 * x))) atTop (𝓝 0) :=
      fun s ↦ by simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / 2) hc2
    simpa [B] using ((ht _).const_mul A).add ((ht _).const_mul (2 * A))
  have hle : ∀ x : ℝ, 0 < x → 0 ≤ x ^ n * (scaledBesselI ν x * Real.exp (-x)) ∧
      x ^ n * (scaledBesselI ν x * Real.exp (-x)) ≤ B x := fun x hx ↦ by
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hbI := (hbd (2 * Real.sqrt x) (mul_pos two_pos hsx)).2
    have h1r : (1 + 2 * Real.sqrt x) ^ (-ν - 1 / 2) ≤ 1 + 2 * Real.sqrt x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + 2 * Real.sqrt x)
        (by linarith : -ν - 1 / 2 ≤ 1)
    have hexp_le :
        Real.exp (2 * Real.sqrt x) * Real.exp (-x) ≤ Real.exp 2 * Real.exp (-(1 / 2 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (Real.sqrt x - 2), Real.sq_sqrt hx.le]
    have hp_nu : x ^ (ν / 2) * (2 * Real.sqrt x) ^ ν = 2 ^ ν * x ^ ν := by
      rw [Real.mul_rpow zero_le_two hsx.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
        mul_left_comm (x ^ (ν / 2)), ← Real.rpow_add hx]; congr 2; ring
    refine ⟨mul_nonneg (pow_nonneg hx.le n) (mul_nonneg (scaledBesselI_pos hν hx).le
      (Real.exp_nonneg _)), ?_⟩
    calc x ^ n * (scaledBesselI ν x * Real.exp (-x))
        ≤ x ^ n * (x ^ (ν / 2) * (c₂ * (2 * Real.sqrt x) ^ ν *
            (1 + 2 * Real.sqrt x) ^ (-ν - 1 / 2) * Real.exp (2 * Real.sqrt x)) *
            Real.exp (-x)) := by rw [scaledBesselI_apply]; gcongr
      _ = c₂ * (2 ^ ν * x ^ ν) * (x ^ n * (1 + 2 * Real.sqrt x) ^ (-ν - 1 / 2) *
            (Real.exp (2 * Real.sqrt x) * Real.exp (-x))) := by rw [← hp_nu]; ring
      _ ≤ c₂ * (2 ^ ν * x ^ ν) * (x ^ n * (1 + 2 * Real.sqrt x) *
            (Real.exp 2 * Real.exp (-(1 / 2 * x)))) := by
          have := Real.rpow_pos_of_pos two_pos ν
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h1r
            (pow_nonneg hx.le n)) hexp_le (by positivity) (by positivity)) (by positivity)
      _ = B x := by
          dsimp only [A, B]
          rw [← (by rw [← Real.rpow_natCast x n, ← Real.rpow_add hx]; congr 1; ring :
                x ^ n * x ^ ν = x ^ ((n : ℝ) + ν + 1 - 1)),
            ← (by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_natCast x n,
                      ← Real.rpow_add hx]; congr 1; ring :
                x ^ n * (x ^ ν * Real.sqrt x) = x ^ ((n : ℝ) + ν + 3 / 2 - 1))]; ring
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ x ^ n * (scaledBesselI ν x * Real.exp (-x))) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦ ((continuous_pow n).continuousAt.mul
      ((hasDerivAt_scaledBesselI ν hx).continuousAt.mul (Real.continuous_exp.comp
        continuous_neg).continuousAt)).continuousWithinAt) measurableSet_Ioi
  refine ⟨hB_int.mono' hmeas (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                                 rw [Real.norm_of_nonneg (hle x hx).1]; exact (hle x hx).2),
    squeeze_zero' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (hle x hx).1)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (hle x hx).2) hB_top⟩
private lemma caseII_term_props {ν : ℝ} (hν : -1 < ν) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (scaledBesselI ν x * Real.exp (-x - 1))) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * (scaledBesselI ν x * Real.exp (-x - 1))) atTop (𝓝 0) := by
  have hp := pow_mul_scaledBesselI_exp_props hν n
  rw [show (fun x : ℝ ↦ x ^ n * (scaledBesselI ν x * Real.exp (-x - 1))) = fun x : ℝ ↦
    Real.exp (-1) * (x ^ n * (scaledBesselI ν x * Real.exp (-x))) from funext fun x ↦ by
      rw [show -x - 1 = -x + -1 by ring, Real.exp_add]; ring]
  exact ⟨hp.1.const_mul _, by simpa using hp.2.const_mul (Real.exp (-1))⟩
/-- Moment integrability of `caseIIW0 α` on `(0, ∞)` under standard Lean axioms. -/
theorem integrableOn_pow_mul_caseIIW0 {α : ℝ} (hα : -1 < α) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * caseIIW0 α x) (Ioi 0) := (caseII_term_props hα n).1
/-- Moment integrability of `caseIIW1 α` on `(0, ∞)` under standard Lean axioms. -/
theorem integrableOn_pow_mul_caseIIW1 {α : ℝ} (hα : -1 < α) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * caseIIW1 α x) (Ioi 0) :=
  IntegrableOn.congr_fun ((caseII_term_props (by linarith : -1 < α + 1) n).1.sub
    (caseII_term_props hα n).1)
    (fun x _ ↦ by dsimp only [Pi.sub_apply]; rw [caseIIW1_apply]; ring) measurableSet_Ioi
/-- Total integral normalization `∫ x in Ioi 0, caseIIW0 α x = 1` under standard Lean axioms. -/
theorem integral_caseIIW0 {α : ℝ} (hα : -1 < α) : ∫ x in Ioi (0 : ℝ), caseIIW0 α x = 1 := by
  let g : ℕ → ℝ → ℝ := fun j x ↦ (Real.exp (-1) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + α + 1))) *
    (x ^ ((j : ℝ) + α + 1 - 1) * Real.exp (-(1 * x)))
  have hg_nn : ∀ j : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ g j x := fun j x hx ↦ by
    have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j] : 0 < (j : ℝ) + α + 1)
    dsimp only [g]; positivity
  have hg_int : ∀ j : ℕ, IntegrableOn (g j) (Ioi 0) := fun j ↦
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) zero_lt_one le_rfl).const_mul _
  have hhasSum : ∀ x : ℝ, 0 < x → HasSum (fun j ↦ g j x) (caseIIW0 α x) := fun x hx ↦
    (((Real.hasSum_besselI α (2 * Real.sqrt x)).mul_left (x ^ (α / 2))).mul_right
      (Real.exp (-x - 1))).congr_fun fun j ↦ by
      have hp : x ^ (α / 2) * (Real.sqrt x) ^ (2 * (j : ℝ) + α) = x ^ ((j : ℝ) + α + 1 - 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]; congr 1; ring
      dsimp only [g]; rw [show 2 * Real.sqrt x / 2 = Real.sqrt x by ring,
        show Real.exp (-x - 1) = Real.exp (-1) * Real.exp (-(1 * x)) by
          rw [← Real.exp_add]; congr 1; ring, ← hp]; ring
  have hw0_int : IntegrableOn (caseIIW0 α) (Ioi 0) := IntegrableOn.congr_fun
    (integrableOn_pow_mul_caseIIW0 hα 0) (fun x _ ↦ by rw [pow_zero, one_mul]) measurableSet_Ioi
  have hofReal_I : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), caseIIW0 α x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hw0_int (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (scaledBesselI_pos hα hx).le (Real.exp_nonneg _)),
      setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [← (hhasSum x hx).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j x hx) (hhasSum x hx).summable],
      MeasureTheory.lintegral_tsum fun j ↦
        (hg_int j).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hterm : ∀ j : ℕ, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g j x) =
        ENNReal.ofReal (Real.exp (-1) * (1 ^ j / (j ! : ℝ))) := fun j ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int j)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hg_nn j x hx)]
      congr 1; dsimp only [g]; rw [integral_const_mul, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) zero_lt_one, Real.one_rpow, one_mul, one_pow]
      field_simp [(Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : 0 < (j : ℝ) + α + 1)).ne']
    simp_rw [hterm]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
      ((Real.summable_pow_div_factorial 1).mul_left (Real.exp (-1))), tsum_mul_left,
      show (∑' j : ℕ, (1 : ℝ) ^ j / (j ! : ℝ)) = Real.exp 1 by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
  have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), caseIIW0 α x := setIntegral_nonneg measurableSet_Ioi
    fun x hx ↦ mul_nonneg (scaledBesselI_pos hα hx).le (Real.exp_nonneg _)
  exact (ENNReal.toReal_ofReal hnn).symm.trans
    ((congrArg ENNReal.toReal hofReal_I).trans (ENNReal.toReal_ofReal zero_le_one))
private lemma tendsto_rpow_mul_scaledBesselI_nhdsGT_zero {ν s : ℝ} (hs : 0 < s + ν) :
    Tendsto (fun x : ℝ ↦ x ^ s * scaledBesselI ν x) (𝓝[>] 0) (𝓝 0) := by
  have h2sqrt : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun x : ℝ ↦ 2 * Real.sqrt x) :=
        continuous_const.mul Real.continuous_sqrt
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx ↦ mul_pos two_pos (Real.sqrt_pos.mpr hx)⟩
  have hr : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ ν * x ^ (s + ν)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hs.ne'] using (((Real.continuousAt_rpow_const 0 (s + ν)
      (Or.inr hs.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul
      ((2 : ℝ) ^ ν))
  have hmul := hr.mul ((Real.tendsto_rpow_neg_mul_besselI_nhdsGT ν).comp h2sqrt)
  rw [zero_mul] at hmul; refine hmul.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [scaledBesselI_apply, ← mul_assoc, show (2 : ℝ) ^ ν * x ^ (s + ν) *
      (2 * Real.sqrt x) ^ (-ν) = x ^ s * x ^ (ν / 2) by
    rw [Real.mul_rpow zero_le_two (Real.sqrt_pos.mpr hx).le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hx),
      show (2 : ℝ) ^ ν * x ^ (s + ν) * ((2 : ℝ) ^ (-ν) * x ^ (1 / 2 * -ν)) =
        ((2 : ℝ) ^ ν * (2 : ℝ) ^ (-ν)) * (x ^ (s + ν) * x ^ (1 / 2 * -ν)) by ring,
      ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul,
      ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring, mul_assoc]
private lemma caseII_system1_deriv_and_ode (α : ℝ) :
    let w₀' : ℝ → ℝ := fun x ↦ (scaledBesselI (α - 1) x - scaledBesselI α x) * Real.exp (-x - 1)
    let w₀'' : ℝ → ℝ := fun x ↦ (scaledBesselI (α - 2) x - 2 * scaledBesselI (α - 1) x +
      scaledBesselI α x) * Real.exp (-x - 1)
    (∀ x ∈ Ioi (0 : ℝ), HasDerivAt (caseIIW0 α) (w₀' x) x) ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀' (w₀'' x) x) ∧
      (∀ x ∈ Ioi (0 : ℝ), -x * w₀' x = ((-α + x) * scaledBesselI α x -
        scaledBesselI (α + 1) x) * Real.exp (-x - 1)) ∧
      (∀ x ∈ Ioi (0 : ℝ), -x * w₀'' x + (-2 * x + α - 1) * w₀' x + (-x + α) * caseIIW0 α x = 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), (-1 : ℝ) * caseIIW1 α x = -x * w₀' x + (-x + α + 1) * caseIIW0 α x := by
  intro w₀' w₀''; refine ⟨fun x hx ↦ hasDerivAt_scaledBesselI_mul_exp α hx, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (((hasDerivAt_scaledBesselI_mul_exp (α - 1) hx).sub
      (hasDerivAt_scaledBesselI_mul_exp α hx)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp [w₀']; ring)).congr_deriv ?_
    dsimp [w₀'']; rw [show α - 1 - 1 = α - 2 by ring]; ring
  · dsimp only [w₀']; linear_combination -(mul_scaledBesselI_sub_one α hx) * Real.exp (-x - 1)
  · dsimp only [w₀', w₀'']; rw [caseIIW0_apply]
    have hr2 := mul_scaledBesselI_sub_one (α - 1) hx
    rw [show α - 1 - 1 = α - 2 by ring, show α - 1 + 1 = α by ring] at hr2
    linear_combination -hr2 * Real.exp (-x - 1)
  · dsimp only [w₀']; rw [caseIIW0_apply, caseIIW1_apply]
    linear_combination (mul_scaledBesselI_sub_one α hx) * Real.exp (-x - 1)
/-- Identification of `(caseIIW0 α, caseIIW1 α)` functionals on `(0, ∞)` with `dualSeq` for
`-1 < α` under standard Lean axioms. -/
theorem caseII_eq_dualSeq {α : ℝ} (hα : -1 < α) :
    let u₀ := weightFunctional (Ioi 0) (caseIIW0 α) (integrableOn_pow_mul_caseIIW0 hα)
    let u₁ := weightFunctional (Ioi 0) (caseIIW1 α) (integrableOn_pow_mul_caseIIW1 hα)
    u₀ = dualSeq 0 (-1) (α + 2) (α + 3) 1 0 ∧ u₁ = dualSeq 0 (-1) (α + 2) (α + 3) 1 1 := by
  intro u₀ u₁; let pP := phiPoly (0 : ℝ) (-1) (α + 2) (α + 3) 1
  let pV := varthetaPoly (-1 : ℝ) (α + 2) (α + 3)
  let pC := chiPoly (α + 2 : ℝ); let pR := varrhoPoly (0 : ℝ) (-1) (α + 2)
  have hpPhi : ∀ x : ℝ, pP.eval x = -x := fun x ↦ by simp [pP, phiPoly_def]; ring
  have hpPhi' : ∀ x : ℝ, pP.derivative.eval x = -1 := fun _ ↦ by simp [pP, phiPoly_def]
  have hpVartheta : ∀ x : ℝ, pV.eval x = -2 * x + α + 1 := fun x ↦ by
    simp [pV, varthetaPoly_def]; ring
  have hpVartheta' : ∀ x : ℝ, pV.derivative.eval x = -2 := fun _ ↦ by simp [pV, varthetaPoly_def]
  have hpChi : ∀ x : ℝ, pC.eval x = -x + α + 2 := fun x ↦ by simp [pC, chiPoly_def]; ring
  have hpVarrho : ∀ x : ℝ, pR.eval x = -x + α + 2 := fun x ↦ by simp [pR, varrhoPoly_def]; ring
  obtain ⟨hw₀, hw₀', hxw₀', hode0, hrel0⟩ := caseII_system1_deriv_and_ode α
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-x - 1)) (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (-x - 1)) :=
      Real.continuous_exp.comp (continuous_neg.sub continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_xω : Tendsto (fun x : ℝ ↦ x * scaledBesselI α x) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_scaledBesselI_nhdsGT_zero (ν := α) (s := 1) (by linarith)).congr'
      (eventually_nhdsWithin_of_forall fun x _ ↦ by rw [Real.rpow_one])
  have hlim_ω1 : Tendsto (scaledBesselI (α + 1)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_scaledBesselI_nhdsGT_zero (ν := α + 1) (s := 0) (by linarith)).congr'
      (eventually_nhdsWithin_of_forall fun x _ ↦ by rw [Real.rpow_zero, one_mul])
  have hlim0_φ : Tendsto (fun x : ℝ ↦ pP.eval x * caseIIW0 α x) (𝓝[>] 0) (𝓝 0) := by
    have hm := hlim_xω.neg.mul hexp0; rw [neg_zero, zero_mul] at hm
    exact hm.congr fun x ↦ by rw [hpPhi, caseIIW0_apply]; ring
  have hlim0_J : Tendsto (fun x : ℝ ↦ pP.eval x *
      ((scaledBesselI (α - 1) x - scaledBesselI α x) * Real.exp (-x - 1)) +
        (pP.derivative.eval x + pV.eval x) * caseIIW0 α x) (𝓝[>] 0) (𝓝 0) := by
    have hm := (hlim_xω.neg.sub hlim_ω1).mul hexp0; rw [neg_zero, sub_zero, zero_mul] at hm
    exact hm.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
      dsimp only; rw [hpPhi, hpPhi', hpVartheta, hxw₀' x hx, caseIIW0_apply]; ring)
  have htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (pP.eval x *
      ((scaledBesselI (α - 1) x - scaledBesselI α x) * Real.exp (-x - 1)))) atTop (𝓝 0) :=
    fun n ↦ by
      have hm := (((caseII_term_props hα n).2.const_mul (-α)).add
        (caseII_term_props hα (n + 1)).2).sub (caseII_term_props (by linarith : -1 < α + 1) n).2
      simp only [mul_zero, add_zero, sub_zero] at hm
      exact hm.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
                          rw [hpPhi, hxw₀' x hx, pow_succ']; ring)
  have hsys := @system1_of_Ioi_dirac pP pV pC pR
    (natDegree_phiPoly_le_one 0 (-1) (α + 2) (α + 3) 1) (caseIIW0 α)
    (fun x ↦ (scaledBesselI (α - 1) x - scaledBesselI α x) * Real.exp (-x - 1))
    (fun x ↦ (scaledBesselI (α - 2) x - 2 * scaledBesselI (α - 1) x + scaledBesselI α x) *
      Real.exp (-x - 1)) (caseIIW1 α) (etaParam 0 (α + 3) 1) 0 0 0 0 hw₀ hw₀'
    (integrableOn_pow_mul_caseIIW0 hα) (integrableOn_pow_mul_caseIIW1 hα) hlim0_φ hlim0_J
    (fun n ↦ (caseII_term_props hα n).2) htop₀'
    (fun x hx ↦ by
      rw [hpPhi, hpVartheta, hpPhi', hpChi, hpVartheta']; linear_combination hode0 x hx)
    (fun x hx ↦ by rw [show etaParam (0 : ℝ) (α + 3) 1 = -1 by simp [etaParam_def],
                     hpPhi, hpVarrho, hpPhi']; linear_combination hrel0 x hx)
    (by simp) (by simp) (by simp) (by simp)
  dsimp only at hsys; rw [diracIntegralFunctional_zero_right,
    diracIntegralFunctional_zero_right] at hsys
  exact eq_dualSeq_of_system1 one_ne_zero (by simp [deltaSeq_def]) (by simp [etaParam_def])
    (by simp only [u₀, weightFunctional_apply, eval_one, one_mul]; exact integral_caseIIW0 hα)
    hsys.1 hsys.2
/-- 2-orthogonality of `polySeq 0 (-1) (α + 2) (α + 3) 1` on `(0, ∞)` (`-1 < α`) under standard
Lean axioms. -/
theorem caseII_isDOrthogonal {α : ℝ} (hα : -1 < α) :
    let u₀ := weightFunctional (Ioi 0) (caseIIW0 α) (integrableOn_pow_mul_caseIIW0 hα)
    let u₁ := weightFunctional (Ioi 0) (caseIIW1 α) (integrableOn_pow_mul_caseIIW1 hα)
    IsDOrthogonal 2 (polySeq 0 (-1) (α + 2) (α + 3) 1) ![u₀, u₁] := by
  intro u₀ u₁; obtain ⟨h0, h1⟩ := caseII_eq_dualSeq hα
  refine isDOrthogonal_of_eq_dualSeq h0 h1 fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]; simp only [mul_zero, sub_zero, zero_mul, zero_add]; positivity
/-- Positive-weight orthogonality equivalence for `(caseIIW0 α, caseIIW1 α)` (`-1 < α`) under
standard Lean axioms. -/
theorem caseII_ortho_iff_pos_weights {α : ℝ} (hα : -1 < α) (m : ℕ) (P : ℝ[X]) :
    let u₀ := weightFunctional (Ioi 0) (caseIIW0 α) (integrableOn_pow_mul_caseIIW0 hα)
    let u₁ := weightFunctional (Ioi 0) (caseIIW1 α) (integrableOn_pow_mul_caseIIW1 hα)
    (u₀ (X ^ m * P) = 0 ∧ u₁ (X ^ m * P) = 0) ↔
      (∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * (Real.exp (-x) * scaledBesselI α x) = 0 ∧
        ∫ x in Ioi (0 : ℝ), x ^ m * P.eval x * (Real.exp (-x) * scaledBesselI (α + 1) x) = 0) :=
  ortho_iff_of_combo (integrableOn_pow_mul_caseIIW0 hα) (integrableOn_pow_mul_caseIIW1 hα)
    (fun n ↦ IntegrableOn.congr_fun (pow_mul_scaledBesselI_exp_props hα n).1 (fun x _ ↦ by ring)
      measurableSet_Ioi) (fun n ↦ IntegrableOn.congr_fun (pow_mul_scaledBesselI_exp_props
      (by linarith : -1 < α + 1) n).1 (fun x _ ↦ by ring) measurableSet_Ioi)
    (Real.exp (-1)) (Real.exp (-1)) (-1) 1 (Real.exp_pos (-1 : ℝ)).ne'
    (Real.exp_pos (-1 : ℝ)).ne' one_ne_zero
    (fun x ↦ by rw [caseIIW0_apply, show -x - 1 = -x + -1 by ring, Real.exp_add]; ring)
    (fun x ↦ by rw [caseIIW1_apply, show -x - 1 = -x + -1 by ring, Real.exp_add]; ring) m P
end CaseII
end Papers.arxiv_2212_11949
end
