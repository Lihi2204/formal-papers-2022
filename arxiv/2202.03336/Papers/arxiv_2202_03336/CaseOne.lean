module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.Nodal

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case (i) (`h, H ∈ ℝ`): Equation (15), Uniqueness (Theorem 1), Reconstruction, and Example 1

This module formalizes Section 3.1 of `main.tex`
(`arXiv:2202.03336`) for finite Bitsadze–Samarskii boundary parameters `h, H ∈ ℝ`:

* Congruence-class limiting functions `caseOneLimitFn` (even class `m ≡ 0`) and
  `caseOneLimitFnOdd` (odd class `m ≡ 1`) modulo `caseOnePeriod ξ₀ ξ₁ = 2 * ξ₀.den * ξ₁.den`,
  together with Equation (15) convergence (`tendsto_caseOne_eq15_even`, `tendsto_caseOne_eq15_odd`).
* The Wronskian / Green-identity bridge at `x = 0` (`eq16_boundary_relation_at_zero`,
  `caseOne_boundary_params_eq_of_eq16`), deriving `γ₀ = γ₀'` and `h = h'` from Equation (16).
* Uniqueness (`theorem1_shift`, `theorem1`), the reconstruction algorithm
  (`corollary1_reconstruction`), and Example 1 (`ex1_nodal_asymp`, `example1`,
  `example1_theorem1_nonvacuous`) verifying joint intended-domain non-vacuity.

## Main declarations

* `Papers.arxiv_2202_03336.caseOnePeriod`: period `2 * ξ₀.den * ξ₁.den`.
* `Papers.arxiv_2202_03336.caseOneLimitFn`,
  `Papers.arxiv_2202_03336.caseOneLimitFn_deriv_reconstruction`: even-residue limit function and
  derivative potential reconstruction formula.
* `Papers.arxiv_2202_03336.caseOneLimitFnOdd`: odd-residue limit function.
* `Papers.arxiv_2202_03336.tendsto_caseOne_eq15_even`,
  `Papers.arxiv_2202_03336.tendsto_caseOne_eq15_odd`: Equation (15) nodal limit theorems.
* `Papers.arxiv_2202_03336.eq16_boundary_relation_at_zero`,
  `Papers.arxiv_2202_03336.caseOne_boundary_params_eq_of_eq16`: Equation (16) Wronskian limit
  at `0` and recovery of `γ₀, h`.
* `Papers.arxiv_2202_03336.caseOneLimitFn_eq_of_dense`,
  `Papers.arxiv_2202_03336.caseOneLimitFnOdd_eq_of_dense`,
  `Papers.arxiv_2202_03336.theorem1_shift`, `Papers.arxiv_2202_03336.theorem1`:
  uniqueness up to mean-zero shift and under `∫₀¹ q = 0`.
* `Papers.arxiv_2202_03336.corollary1_reconstruction`: Corollary 1 reconstruction algorithm.
* `Papers.arxiv_2202_03336.ex1Pot`, `Papers.arxiv_2202_03336.ex1_nodal_asymp`,
  `Papers.arxiv_2202_03336.example1`, `Papers.arxiv_2202_03336.example1_theorem1_nonvacuous`:
  Example 1 and joint non-vacuity.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 3.1 (`lines 548–752`):
  Eq. (15) (`lines 585–595`), Step 2 / Eq. (16) (`lines 600–648`), Theorem 1 (`lines 564–687`),
  Corollary 1 (`lines 689–703`), and Example 1 (`lines 705–752`).

## Formalization Notes

* `main.tex:545, 565` assumes an arbitrary dense nodal subset `X₀`, whereas uniqueness fails
  without density along both `m ≡ 0` and `m ≡ 1` modulo `2 * ξ₀.den * ξ₁.den`.
* `main.tex:586–588, 737` writes `x_m^j - j / m` instead of `x_m^j - (j + 1 / 2) / m` (for
  0-based `j : Fin m`) and omits `- Q(1)` in the `x` coefficient when `∫₀¹ q ≠ 0`.
* `main.tex:600–686` evaluates Eq. (16) at `ξ₀, ξ₁` and divides by `cos(n π ξ₀)`, `γ₁`, and
  `sin(n π ξ₁)` (which vanishes along `m = 2 r₀ r₁ n`). Here Eq. (16) at `a = 0` along
  `m ≡ 0, 1` recovers `(γ₀, h)` without division, and the even/odd Eq. (15) limits at `x = 1`
  recover `(γ₁, H)` via `1 + cos(π ξ₁) > 0` without assuming `γ₀ ≠ 0` or `γ₁ ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Period and Limiting Nodal Shift Functions -/

section PeriodAndLimitFn

/-- Congruence modulus `2 * ξ₀.den * ξ₁.den` synchronizing parity and trigonometric phases
`n * π * ξ₀` and `n * π * ξ₁` for rational points `ξ₀, ξ₁ : ℚ`. -/
def caseOnePeriod (ξ₀ ξ₁ : ℚ) : ℕ :=
  2 * ξ₀.den * ξ₁.den

/-- Definitional unfolding of `caseOnePeriod`. -/
theorem caseOnePeriod_def (ξ₀ ξ₁ : ℚ) :
    caseOnePeriod ξ₀ ξ₁ = 2 * ξ₀.den * ξ₁.den := by
  rfl

/-- Positivity of `caseOnePeriod ξ₀ ξ₁`. -/
theorem caseOnePeriod_pos (ξ₀ ξ₁ : ℚ) : 0 < caseOnePeriod ξ₀ ξ₁ := by
  rw [caseOnePeriod_def]
  exact mul_pos (mul_pos (by norm_num) ξ₀.pos) ξ₁.pos

private lemma two_le_caseOnePeriod (ξ₀ ξ₁ : ℚ) : 2 ≤ caseOnePeriod ξ₀ ξ₁ := by
  rw [caseOnePeriod_def]
  have h0 : 1 ≤ ξ₀.den := ξ₀.pos
  have h1 : 1 ≤ ξ₁.den := ξ₁.pos
  nlinarith

/-- Even-residue (`m ≡ 0 [MOD caseOnePeriod ξ₀ ξ₁]`) limiting nodal shift function
`(h - H - Q(1) + γ₁ - γ₀) * x + Q(x) - h + γ₀`. -/
def caseOneLimitFn (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) (x : ℝ) : ℝ :=
  (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * x + ODE.sturmHalfInt q x - h + γ₀

/-- Definitional unfolding of `caseOneLimitFn`. -/
theorem caseOneLimitFn_def (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) :
    caseOneLimitFn q h H γ₀ γ₁ = fun x ↦
      (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * x + ODE.sturmHalfInt q x - h + γ₀ := by
  rfl

/-- Pointwise evaluation formula for `caseOneLimitFn`. -/
@[simp, grind =]
theorem caseOneLimitFn_apply (q : ℝ → ℝ) (h H γ₀ γ₁ x : ℝ) :
    caseOneLimitFn q h H γ₀ γ₁ x =
      (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * x + ODE.sturmHalfInt q x - h + γ₀ := by
  rfl

/-- Value of `caseOneLimitFn` at `x = 0`. -/
theorem caseOneLimitFn_zero (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) :
    caseOneLimitFn q h H γ₀ γ₁ 0 = γ₀ - h := by
  rw [caseOneLimitFn_apply, ODE.sturmHalfInt_zero]
  ring

/-- Value of `caseOneLimitFn` at `x = 1`. -/
theorem caseOneLimitFn_one (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) :
    caseOneLimitFn q h H γ₀ γ₁ 1 = γ₁ - H := by
  rw [caseOneLimitFn_apply]
  ring

/-- Invariance of `caseOneLimitFn` on `[0, 1]` under shifting `q` to `meanZeroPot q`. -/
theorem caseOneLimitFn_eq_meanZeroPot {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    caseOneLimitFn q h H γ₀ γ₁ x = caseOneLimitFn (meanZeroPot q) h H γ₀ γ₁ x := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [caseOneLimitFn_apply, caseOneLimitFn_apply, sturmHalfInt_meanZeroPot hq h1,
    sturmHalfInt_meanZeroPot hq hx]
  ring

private lemma sturmHalfInt_clamp_eq {q : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, ODE.sturmClampPot q u = ODE.sturmHalfInt q s := by
  rw [ODE.sturmHalfInt_def]
  congr 1
  exact intervalIntegral.integral_congr fun u hu ↦
    ODE.sturmClampPot_of_mem q
      ⟨(uIcc_of_le hs.1 ▸ hu).1, (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩

private lemma hasDerivWithinAt_sturmHalfInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (ODE.sturmHalfInt q) ((1 / 2 : ℝ) * q t) (Icc 0 1) t := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, ODE.sturmClampPot q u
  have hc := ODE.continuous_sturmClampPot hq
  have hg : HasDerivAt g ((1 / 2 : ℝ) * ODE.sturmClampPot q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (1 / 2 : ℝ)
  have hg' : HasDerivWithinAt g ((1 / 2 : ℝ) * q t) (Icc 0 1) t :=
    ODE.sturmClampPot_of_mem q ht ▸ hg.hasDerivWithinAt
  exact hg'.congr (fun s hs ↦ (sturmHalfInt_clamp_eq hs).symm) (sturmHalfInt_clamp_eq ht).symm

private lemma continuousOn_sturmHalfInt {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1)) :
    ContinuousOn (ODE.sturmHalfInt q) (Icc 0 1) :=
  fun _ ht ↦ (hasDerivWithinAt_sturmHalfInt hq ht).continuousWithinAt

/-- Within-`[0, 1]` derivative of `caseOneLimitFn q h H γ₀ γ₁`. -/
theorem hasDerivWithinAt_caseOneLimitFn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (caseOneLimitFn q h H γ₀ γ₁)
      ((h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) + (1 / 2 : ℝ) * q x) (Icc 0 1) x := by
  have heq : caseOneLimitFn q h H γ₀ γ₁ = fun t ↦
      (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * t + ODE.sturmHalfInt q t - h + γ₀ :=
    funext (caseOneLimitFn_apply q h H γ₀ γ₁)
  rw [heq]
  have hd_lin : HasDerivWithinAt (fun t : ℝ ↦ (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * t)
      (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) (Icc 0 1) x :=
    ((hasDerivWithinAt_id x (Icc 0 1)).const_mul
      (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀)).congr_deriv (mul_one _)
  exact (((hd_lin.add (hasDerivWithinAt_sturmHalfInt hq hx)).sub_const h).add_const γ₀)

/-- Interior derivative of `caseOneLimitFn q h H γ₀ γ₁` on `(0, 1)`. -/
theorem hasDerivAt_caseOneLimitFn {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (caseOneLimitFn q h H γ₀ γ₁)
      ((h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) + (1 / 2 : ℝ) * q x) x :=
  (hasDerivWithinAt_caseOneLimitFn hq h H γ₀ γ₁ (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Derivative potential reconstruction formula on `(0, 1)`:
`2 * (deriv f x + f 0 - f 1) = meanZeroPot q x` for `f = caseOneLimitFn q h H γ₀ γ₁`. -/
theorem caseOneLimitFn_deriv_reconstruction {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (deriv (caseOneLimitFn q h H γ₀ γ₁) x + caseOneLimitFn q h H γ₀ γ₁ 0 -
        caseOneLimitFn q h H γ₀ γ₁ 1) =
      meanZeroPot q x := by
  rw [(hasDerivAt_caseOneLimitFn hq h H γ₀ γ₁ hx).deriv,
    caseOneLimitFn_zero, caseOneLimitFn_one, ODE.sturmHalfInt_def, meanZeroPot_apply]
  ring

/-- Potential reconstruction formula on `(0, 1)` when `∫ t in 0..1, q t = 0`:
`2 * (deriv f x + f 0 - f 1) = q x`. -/
theorem caseOneLimitFn_deriv_reconstruction_of_integral_zero {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hq_int : ∫ t in (0 : ℝ)..1, q t = 0)
    (h H γ₀ γ₁ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (deriv (caseOneLimitFn q h H γ₀ γ₁) x + caseOneLimitFn q h H γ₀ γ₁ 0 -
        caseOneLimitFn q h H γ₀ γ₁ 1) =
      q x := by
  rw [caseOneLimitFn_deriv_reconstruction hq h H γ₀ γ₁ hx, meanZeroPot_apply, hq_int, sub_zero]

/-- Odd-residue (`m ≡ 1 [MOD caseOnePeriod ξ₀ ξ₁]`) limiting nodal shift function
`(h - H - Q(1) - γ₁ cos(π ξ₁) - γ₀ cos(π ξ₀)) * x + Q(x) - h + γ₀ cos(π ξ₀)`. -/
def caseOneLimitFnOdd (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) (ξ₀ ξ₁ : ℚ) (x : ℝ) : ℝ :=
  (h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * ξ₁) - γ₀ * Real.cos (π * ξ₀)) * x +
    ODE.sturmHalfInt q x - h + γ₀ * Real.cos (π * ξ₀)

/-- Definitional unfolding of `caseOneLimitFnOdd`. -/
theorem caseOneLimitFnOdd_def (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) (ξ₀ ξ₁ : ℚ) :
    caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ = fun x ↦
      (h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * ξ₁) - γ₀ * Real.cos (π * ξ₀)) * x +
        ODE.sturmHalfInt q x - h + γ₀ * Real.cos (π * ξ₀) := by
  rfl

/-- Pointwise evaluation formula for `caseOneLimitFnOdd`. -/
@[simp, grind =]
theorem caseOneLimitFnOdd_apply (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) (ξ₀ ξ₁ : ℚ) (x : ℝ) :
    caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ x =
      (h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * ξ₁) - γ₀ * Real.cos (π * ξ₀)) * x +
        ODE.sturmHalfInt q x - h + γ₀ * Real.cos (π * ξ₀) := by
  rfl

/-- Value of `caseOneLimitFnOdd` at `x = 0`. -/
theorem caseOneLimitFnOdd_zero (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) (ξ₀ ξ₁ : ℚ) :
    caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ 0 = -h + γ₀ * Real.cos (π * ξ₀) := by
  rw [caseOneLimitFnOdd_apply, ODE.sturmHalfInt_zero]
  ring

/-- Value of `caseOneLimitFnOdd` at `x = 1`. -/
theorem caseOneLimitFnOdd_one (q : ℝ → ℝ) (h H γ₀ γ₁ : ℝ) (ξ₀ ξ₁ : ℚ) :
    caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ 1 = -H - γ₁ * Real.cos (π * ξ₁) := by
  rw [caseOneLimitFnOdd_apply]
  ring

end PeriodAndLimitFn

/-! ### Equation (15) Convergence Along Congruence Subsequences -/

section Eq15Convergence

private lemma cos_nat_mul_pi_one_sub (n : ℕ) (θ : ℝ) :
    Real.cos ((n : ℝ) * π * (1 - θ)) = (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * π * θ) := by
  rw [show (n : ℝ) * π * (1 - θ) = -((n : ℝ) * π * θ) + (n : ℝ) * π by ring,
    Real.cos_add_nat_mul_pi, Real.cos_neg, mul_comm]

private lemma cos_nat_mul_pi_rat_of_mod_eq {n r k : ℕ} {ξ : ℚ}
    (hn : n = 2 * ξ.den * k + r) :
    Real.cos ((n : ℝ) * π * (ξ : ℝ)) = Real.cos ((r : ℝ) * π * (ξ : ℝ)) := by
  have hden : (ξ.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ξ.den_nz
  let z : ℤ := (k : ℤ) * ξ.num
  have harg : (n : ℝ) * π * (ξ : ℝ) = (r : ℝ) * π * (ξ : ℝ) + (z : ℝ) * (2 * π) := by
    rw [hn, Rat.cast_def]
    push_cast [z]
    field_simp [hden]
    ring
  rw [harg]
  exact Real.cos_periodic.int_mul z ((r : ℝ) * π * (ξ : ℝ))

private lemma trig_phases_of_mod_zero {n : ℕ} {ξ₀ ξ₁ : ℚ}
    (hmod : n % caseOnePeriod ξ₀ ξ₁ = 0) :
    (-1 : ℝ) ^ n = 1 ∧
      Real.cos ((n : ℝ) * π * (ξ₀ : ℝ)) = 1 ∧
      Real.cos ((n : ℝ) * π * (ξ₁ : ℝ)) = 1 ∧
      Real.cos ((n : ℝ) * π * (1 - (ξ₀ : ℝ))) = 1 := by
  let m : ℕ := n / caseOnePeriod ξ₀ ξ₁
  have hdiv : n = 2 * ξ₀.den * ξ₁.den * m := by
    have h := Nat.div_add_mod n (caseOnePeriod ξ₀ ξ₁)
    have hm_eq : n = caseOnePeriod ξ₀ ξ₁ * m := by dsimp only [m]; omega
    rwa [caseOnePeriod_def] at hm_eq
  have heven : Even n := ⟨ξ₀.den * ξ₁.den * m, by rw [hdiv]; ring⟩
  have h0 : n = 2 * ξ₀.den * (ξ₁.den * m) + 0 := by rw [hdiv]; ring
  have h1 : n = 2 * ξ₁.den * (ξ₀.den * m) + 0 := by rw [hdiv]; ring
  have hc0 : Real.cos ((n : ℝ) * π * (ξ₀ : ℝ)) = 1 := by
    simpa only [Nat.cast_zero, zero_mul, Real.cos_zero] using cos_nat_mul_pi_rat_of_mod_eq h0
  have hc1 : Real.cos ((n : ℝ) * π * (ξ₁ : ℝ)) = 1 := by
    simpa only [Nat.cast_zero, zero_mul, Real.cos_zero] using cos_nat_mul_pi_rat_of_mod_eq h1
  refine ⟨heven.neg_one_pow, hc0, hc1, ?_⟩
  rw [cos_nat_mul_pi_one_sub, heven.neg_one_pow, hc0, one_mul]

private lemma trig_phases_of_mod_one {n : ℕ} {ξ₀ ξ₁ : ℚ}
    (hmod : n % caseOnePeriod ξ₀ ξ₁ = 1) :
    (-1 : ℝ) ^ n = -1 ∧
      Real.cos ((n : ℝ) * π * (ξ₀ : ℝ)) = Real.cos (π * (ξ₀ : ℝ)) ∧
      Real.cos ((n : ℝ) * π * (ξ₁ : ℝ)) = Real.cos (π * (ξ₁ : ℝ)) ∧
      Real.cos ((n : ℝ) * π * (1 - (ξ₀ : ℝ))) = -Real.cos (π * (ξ₀ : ℝ)) := by
  let m : ℕ := n / caseOnePeriod ξ₀ ξ₁
  have hdiv : n = 2 * ξ₀.den * ξ₁.den * m + 1 := by
    have h := Nat.div_add_mod n (caseOnePeriod ξ₀ ξ₁)
    have hm_eq : n = caseOnePeriod ξ₀ ξ₁ * m + 1 := by dsimp only [m]; omega
    rwa [caseOnePeriod_def] at hm_eq
  have hodd : Odd n := ⟨ξ₀.den * ξ₁.den * m, by rw [hdiv]; ring⟩
  have h0 : n = 2 * ξ₀.den * (ξ₁.den * m) + 1 := by rw [hdiv]; ring
  have h1 : n = 2 * ξ₁.den * (ξ₀.den * m) + 1 := by rw [hdiv]; ring
  have hc0 : Real.cos ((n : ℝ) * π * (ξ₀ : ℝ)) = Real.cos (π * (ξ₀ : ℝ)) := by
    simpa only [Nat.cast_one, one_mul] using cos_nat_mul_pi_rat_of_mod_eq h0
  have hc1 : Real.cos ((n : ℝ) * π * (ξ₁ : ℝ)) = Real.cos (π * (ξ₁ : ℝ)) := by
    simpa only [Nat.cast_one, one_mul] using cos_nat_mul_pi_rat_of_mod_eq h1
  refine ⟨hodd.neg_one_pow, hc0, hc1, ?_⟩
  rw [cos_nat_mul_pi_one_sub, hodd.neg_one_pow, hc0, neg_one_mul]

private lemma tendsto_caseOne_eq15_core {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
      (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x)) :
    Tendsto (fun k ↦ ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) atTop (𝓝 x) ∧
      Tendsto (fun k ↦ ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ)
        γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k))) atTop (𝓝 (ODE.sturmHalfInt q x)) ∧
      Tendsto (fun k ↦
        ((idx k : ℝ) ^ 2 * π ^ 2) *
            (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
              (idx k) (j k) - ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
          ((h - H - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ idx k *
              (γ₁ * Real.cos ((idx k : ℝ) * π * (ξ₁ : ℝ)) -
                γ₀ * Real.cos ((idx k : ℝ) * π * (1 - (ξ₀ : ℝ))))) *
              (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) +
            (ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
              (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) - h +
              γ₀ * Real.cos ((idx k : ℝ) * π * (ξ₀ : ℝ)))))
        atTop (𝓝 0) := by
  have hξ₀_icc : (ξ₀ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hξ₀.1.le, by exact_mod_cast hξ₀.2.le⟩
  have hξ₁_icc : (ξ₁ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hξ₁.1.le, by exact_mod_cast hξ₁.2.le⟩
  obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseOne hq h H γ₀ γ₁ hξ₀_icc hξ₁_icc
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (q 0)).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  have hQ_bd : ∀ y ∈ Icc (0 : ℝ) 1, |ODE.sturmHalfInt q y| ≤ M₀ / 2 := fun y hy ↦ by
    rw [ODE.sturmHalfInt_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hi : ‖∫ t in (0 : ℝ)..y, q t‖ ≤ M₀ * |y - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hy.1] at ht
        exact (hM₀ t ⟨ht.1.le, ht.2.trans hy.2⟩).trans_eq rfl
    have habs : |y - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2
    have hi' : |∫ t in (0 : ℝ)..y, q t| ≤ M₀ := by
      simpa only [Real.norm_eq_abs] using
        hi.trans ((mul_le_mul_of_nonneg_left habs hM₀_nn).trans_eq (mul_one M₀))
    linarith
  let x_seq : ℕ → ℝ := fun k ↦
    nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)
  let A : ℕ → ℝ := fun n ↦
    h - H - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
      (γ₁ * Real.cos ((n : ℝ) * π * (ξ₁ : ℝ)) - γ₀ * Real.cos ((n : ℝ) * π * (1 - (ξ₀ : ℝ))))
  let B : ℕ → ℝ → ℝ := fun n y ↦
    ODE.sturmHalfInt q y - h + γ₀ * Real.cos ((n : ℝ) * π * (ξ₀ : ℝ))
  have hx_icc : ∀ᶠ k in atTop, x_seq k ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hidx.eventually (eventually_ge_atTop N₀)] with k hk
    exact Ioo_subset_Icc_self ((hL3 (idx k) hk).1.2.1 (j k))
  have hQ_lim : Tendsto (fun k ↦ ODE.sturmHalfInt q (x_seq k)) atTop
      (𝓝 (ODE.sturmHalfInt q x)) :=
    (continuousOn_sturmHalfInt hq.continuousOn x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim hx_icc)
  have hinv_idx : Tendsto (fun k ↦ (1 : ℝ) / (idx k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hidx)
  have herr_bd : ∀ᶠ k in atTop,
      |((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
          (A (idx k) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) + B (idx k) (x_seq k))| ≤
        (C * π ^ 2) * (1 / (idx k : ℝ)) := by
    filter_upwards [hidx.eventually (eventually_ge_atTop (max 1 N₀))] with k hk
    have hn1 : 1 ≤ idx k := (le_max_left 1 _).trans hk
    have hn_pos : (0 : ℝ) < idx k := Nat.cast_pos.2 hn1
    have hden_pos : 0 < (idx k : ℝ) ^ 2 * π ^ 2 := by positivity
    have h3 := (hL3 (idx k) ((le_max_right 1 _).trans hk)).2 (j k)
    have hid : ((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
          (A (idx k) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) + B (idx k) (x_seq k)) =
        ((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - (((j k : ℝ) + 1 / 2) / (idx k : ℝ) +
          (A (idx k) / ((idx k : ℝ) ^ 2 * π ^ 2)) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) +
          B (idx k) (x_seq k) / ((idx k : ℝ) ^ 2 * π ^ 2))) := by
      field_simp [hden_pos.ne']
      ring
    rw [hid, abs_mul, abs_of_pos hden_pos]
    calc ((idx k : ℝ) ^ 2 * π ^ 2) * |x_seq k - _|
        ≤ ((idx k : ℝ) ^ 2 * π ^ 2) * (C / (idx k : ℝ) ^ 3) := by gcongr
      _ = (C * π ^ 2) * (1 / (idx k : ℝ)) := by field_simp [hn_pos.ne']
  have herr_lim : Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
        (A (idx k) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) + B (idx k) (x_seq k))) atTop (𝓝 0) :=
    squeeze_zero_norm' herr_bd (by simpa only [mul_zero] using hinv_idx.const_mul (C * π ^ 2))
  let K_tot : ℝ := (|h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀| +
    (M₀ / 2 + |h| + |γ₀|) + C * π ^ 2) / π ^ 2
  have hgrid_bd : ∀ᶠ k in atTop,
      |((j k : ℝ) + 1 / 2) / (idx k : ℝ) - x_seq k| ≤ K_tot * (1 / (idx k : ℝ)) := by
    filter_upwards [hidx.eventually (eventually_ge_atTop (max 1 N₀)), hx_icc, herr_bd] with
        k hk hxk herr
    have hn1 : 1 ≤ idx k := (le_max_left 1 _).trans hk
    have hn_pos : (0 : ℝ) < idx k := Nat.cast_pos.2 hn1
    have hn_ge1 : (1 : ℝ) ≤ idx k := Nat.one_le_cast.2 hn1
    have hden_pos : 0 < (idx k : ℝ) ^ 2 * π ^ 2 := by positivity
    have hj_bd : |((j k : ℝ) + 1 / 2) / (idx k : ℝ)| ≤ 1 := by
      have hjlt : (j k : ℝ) + 1 ≤ idx k := by exact_mod_cast (j k).isLt
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one hn_pos]
      linarith
    have hA_bd : |A (idx k)| ≤ |h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀| := by
      dsimp only [A]
      have h1 : |(-1 : ℝ) ^ idx k * (γ₁ * Real.cos ((idx k : ℝ) * π * (ξ₁ : ℝ)) -
          γ₀ * Real.cos ((idx k : ℝ) * π * (1 - (ξ₀ : ℝ))))| ≤ |γ₁| + |γ₀| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |γ₁ * Real.cos _ - γ₀ * Real.cos _|
            ≤ |γ₁ * Real.cos _| + |γ₀ * Real.cos _| := abs_sub _ _
          _ ≤ |γ₁| * 1 + |γ₀| * 1 := by
              rw [abs_mul, abs_mul]; gcongr <;> exact Real.abs_cos_le_one _
          _ = |γ₁| + |γ₀| := by ring
      exact (abs_add_le _ _).trans ((add_le_add le_rfl h1).trans_eq (by ring))
    have hB_bd : |B (idx k) (x_seq k)| ≤ M₀ / 2 + |h| + |γ₀| := by
      dsimp only [B]
      have hc : |γ₀ * Real.cos ((idx k : ℝ) * π * (ξ₀ : ℝ))| ≤ |γ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hQ_bd _ hxk) le_rfl)) hc)
    have hmul_bd : |((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ))| ≤
        |h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀| + (M₀ / 2 + |h| + |γ₀|) + C * π ^ 2 := by
      have hid := abs_add_le
        (((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
          (A (idx k) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) + B (idx k) (x_seq k)))
        (A (idx k) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) + B (idx k) (x_seq k))
      rw [sub_add_cancel] at hid
      have hAB : |A (idx k) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) + B (idx k) (x_seq k)| ≤
          (|h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀|) * 1 + (M₀ / 2 + |h| + |γ₀|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hB_bd)
        rw [abs_mul]
        exact mul_le_mul hA_bd hj_bd (abs_nonneg _) (by positivity)
      have hC1 : (C * π ^ 2) * (1 / (idx k : ℝ)) ≤ C * π ^ 2 :=
        mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hn_ge1 hn_pos.le)
      linarith
    rw [abs_sub_comm]
    have hdiv_eq : |x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ)| =
        |((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - ((j k : ℝ) + 1 / 2) / (idx k : ℝ))| /
          ((idx k : ℝ) ^ 2 * π ^ 2) := by
      rw [abs_mul, abs_of_pos hden_pos, mul_div_cancel_left₀ _ hden_pos.ne']
    rw [hdiv_eq]
    have hsq_ge : (idx k : ℝ) * π ^ 2 ≤ (idx k : ℝ) ^ 2 * π ^ 2 := by
      have : (idx k : ℝ) ≤ (idx k : ℝ) ^ 2 := by nlinarith
      gcongr
    calc |((idx k : ℝ) ^ 2 * π ^ 2) * (x_seq k - _)| / ((idx k : ℝ) ^ 2 * π ^ 2)
        ≤ (|h - H - ODE.sturmHalfInt q 1| + |γ₁| + |γ₀| + (M₀ / 2 + |h| + |γ₀|) + C * π ^ 2) /
            ((idx k : ℝ) * π ^ 2) :=
          div_le_div₀ (by positivity) hmul_bd (by positivity) hsq_ge
      _ = K_tot * (1 / (idx k : ℝ)) := by dsimp only [K_tot]; ring
  have hgrid_sub_lim : Tendsto (fun k ↦ ((j k : ℝ) + 1 / 2) / (idx k : ℝ) - x_seq k) atTop (𝓝 0) :=
    squeeze_zero_norm' hgrid_bd (by simpa only [mul_zero] using hinv_idx.const_mul K_tot)
  have hgrid_lim : Tendsto (fun k ↦ ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) atTop (𝓝 x) := by
    have hsum := hgrid_sub_lim.add hx_lim
    rw [zero_add] at hsum
    exact hsum.congr fun k ↦ sub_add_cancel _ _
  exact ⟨hgrid_lim, hQ_lim, herr_lim⟩

/-- **Equation (15) convergence along `m ≡ 0 [MOD caseOnePeriod ξ₀ ξ₁]`**:
`m^2 π^2 (x_m^j - (j + 1 / 2) / m) → caseOneLimitFn q h H γ₀ γ₁ x`. -/
theorem tendsto_caseOne_eq15_even {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop)
    (hmod : ∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 0)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
      (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x)) :
    Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / (idx k : ℝ)))
      atTop (𝓝 (caseOneLimitFn q h H γ₀ γ₁ x)) := by
  obtain ⟨hgrid, hQ, herr⟩ := tendsto_caseOne_eq15_core hq h H γ₀ γ₁ hξ₀ hξ₁ hx j hidx hx_lim
  have herr' : Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
        ((h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) +
          (ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
            (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) - h + γ₀)))
      atTop (𝓝 0) := by
    refine herr.congr fun k ↦ ?_
    obtain ⟨hp, hc0, hc1, hc10⟩ := trig_phases_of_mod_zero (hmod k)
    simp only [hp, hc0, hc1, hc10, mul_one, one_mul]
    ring_nf
  have hmain : Tendsto (fun k ↦
      (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) +
        (ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) - h + γ₀))
      atTop (𝓝 (caseOneLimitFn q h H γ₀ γ₁ x)) := by
    have hlim := (hgrid.const_mul (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀)).add
      ((hQ.sub_const h).add_const γ₀)
    have htarget : (h - H - ODE.sturmHalfInt q 1 + γ₁ - γ₀) * x +
        (ODE.sturmHalfInt q x - h + γ₀) = caseOneLimitFn q h H γ₀ γ₁ x := by
      rw [caseOneLimitFn_apply]; ring
    rwa [htarget] at hlim
  simpa only [sub_add_cancel, zero_add] using herr'.add hmain

/-- **Equation (15) convergence along `m ≡ 1 [MOD caseOnePeriod ξ₀ ξ₁]`**:
`m^2 π^2 (x_m^j - (j + 1 / 2) / m) → caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ x`. -/
theorem tendsto_caseOne_eq15_odd {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℚ} (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {idx : ℕ → ℕ} (j : ∀ k, Fin (idx k))
    (hidx : Tendsto idx atTop atTop)
    (hmod : ∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 1)
    (hx_lim : Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
      (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x)) :
    Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / (idx k : ℝ)))
      atTop (𝓝 (caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ x)) := by
  obtain ⟨hgrid, hQ, herr⟩ := tendsto_caseOne_eq15_core hq h H γ₀ γ₁ hξ₀ hξ₁ hx j hidx hx_lim
  have herr' : Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / (idx k : ℝ)) -
        ((h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * (ξ₁ : ℝ)) -
            γ₀ * Real.cos (π * (ξ₀ : ℝ))) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) +
          (ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
            (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) - h + γ₀ * Real.cos (π * (ξ₀ : ℝ)))))
      atTop (𝓝 0) := by
    refine herr.congr fun k ↦ ?_
    obtain ⟨hp, hc0, hc1, hc10⟩ := trig_phases_of_mod_one (hmod k)
    simp only [hp, hc0, hc1, hc10]
    ring_nf
  have hmain : Tendsto (fun k ↦
      (h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * (ξ₁ : ℝ)) -
          γ₀ * Real.cos (π * (ξ₀ : ℝ))) * (((j k : ℝ) + 1 / 2) / (idx k : ℝ)) +
        (ODE.sturmHalfInt q (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) - h + γ₀ * Real.cos (π * (ξ₀ : ℝ))))
      atTop (𝓝 (caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ x)) := by
    have hlim := (hgrid.const_mul (h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * (ξ₁ : ℝ)) -
      γ₀ * Real.cos (π * (ξ₀ : ℝ)))).add ((hQ.sub_const h).add_const
      (γ₀ * Real.cos (π * (ξ₀ : ℝ))))
    have htarget : (h - H - ODE.sturmHalfInt q 1 - γ₁ * Real.cos (π * (ξ₁ : ℝ)) -
        γ₀ * Real.cos (π * (ξ₀ : ℝ))) * x +
        (ODE.sturmHalfInt q x - h + γ₀ * Real.cos (π * (ξ₀ : ℝ))) =
        caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ x := by
      rw [caseOneLimitFnOdd_apply]; ring
    rwa [htarget] at hlim
  simpa only [sub_add_cancel, zero_add] using herr'.add hmain

end Eq15Convergence

/-! ### Step 2 / Equation (16): Wronskian Bridge at `0` -/

section Eq16Wronskian

private lemma abs_cos_sub_cos_le' (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one t)
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma tendsto_sturmCos_sturmSin_eigenvalSeq {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H γ₀ γ₁ : ℝ) {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ ODE.sturmSin q ξ₀
      (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ODE.sturmCos q ξ₀
        (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
      (Real.cos ((n : ℝ) * π * ξ₀) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨N₀, C, hC, hL1⟩ := lemma1_caseOne hq h H γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨K₃, hK₃, hC0⟩ := ODE.norm_sturmCos_sub_cos_le hq.continuousOn
  obtain ⟨K₄, hK₄, hS0⟩ := ODE.norm_sturmSin_sub_sin_div_le hq.continuousOn
  let M_κ : ℝ := |ODE.sturmHalfInt q 1 + H - h| + |γ₁| + |γ₀|
  let B : ℝ := M_κ / π + C
  let N_cut : ℕ := max 1 (max N₀ (Nat.ceil (B + 2)))
  have hξ₀_bd : |ξ₀| ≤ 1 := abs_le.2 ⟨by linarith [hξ₀.1], hξ₀.2⟩
  have hinv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hfreq_bounds : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ≤ eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n ∧
      |eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n - (n : ℝ) * π| ≤
        B / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop N_cut] with n hn
    have hnc : Nat.ceil (B + 2) ≤ n := (le_max_right _ _).trans ((le_max_right 1 _).trans hn)
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
    have h1 := hL1 n ((le_max_left _ _).trans ((le_max_right 1 _).trans hn))
    have hκ : |kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n / ((n : ℝ) * π)| ≤ (M_κ / π) / (n : ℝ) := by
      rw [abs_div, abs_of_pos (mul_pos hn_pos Real.pi_pos)]
      exact (div_le_div₀ (by positivity) (abs_kappaCaseOne_le q h H γ₀ γ₁ ξ₀ ξ₁ n)
        (mul_pos hn_pos Real.pi_pos) le_rfl).trans_eq (by ring)
    have hC_le : C / (n : ℝ) ^ 2 ≤ C / (n : ℝ) :=
      div_le_div_of_nonneg_left hC hn_pos (by nlinarith)
    have hdif : |eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n - (n : ℝ) * π| ≤
        B / (n : ℝ) := by
      rw [show eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n - (n : ℝ) * π =
          (eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n -
            ((n : ℝ) * π + kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n / ((n : ℝ) * π))) +
          kappaCaseOne q h H γ₀ γ₁ ξ₀ ξ₁ n / ((n : ℝ) * π) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (h1.2.2.2.2.trans hC_le) hκ).trans_eq
        (by dsimp only [B]; ring))
    have hceil : B + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hnc)
    have hB_le : B / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (by linarith)
    have hpi2 : 2 * (n : ℝ) ≤ (n : ℝ) * π := by nlinarith [Real.two_le_pi]
    have hk_ge : (n : ℝ) ≤ eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n := by
      linarith [(abs_le.1 hdif).1]
    exact ⟨hk_ge, hdif⟩
  have hS_bd : ∀ᶠ n : ℕ in atTop,
      ‖ODE.sturmSin q ξ₀ (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n)‖ ≤
        (K₄ + 1) * (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max 1 N₀), hfreq_bounds] with n hn ⟨hk_ge, _⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
    have h1 := hL1 n ((le_max_right 1 _).trans hn)
    set k := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
    have hk1 : 1 ≤ ‖(k : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1.1] using hn_r.trans hk_ge
    have hs := hS0 (k : ℂ) hk1 ξ₀ hξ₀
    simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1.1] at hs
    have hsin_div : ‖Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ)‖ ≤ 1 / (n : ℝ) := by
      rw [norm_div, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1.1]
      exact div_le_div₀ (by positivity) (Real.abs_sin_le_one _)
        (Nat.cast_pos.2 hn1) hk_ge
    have hK₄_le : K₄ / k ^ 2 ≤ K₄ * (1 / (n : ℝ)) := by
      have hsq : (n : ℝ) ≤ k ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_left hK₄ (Nat.cast_pos.2 hn1) hsq).trans_eq (by ring)
    rw [h1.2.1]
    have htri := norm_add_le
      (ODE.sturmSin q ξ₀ ((k : ℂ) ^ 2) - Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ))
      (Complex.sin ((k : ℂ) * ξ₀) / (k : ℂ))
    rw [sub_add_cancel] at htri
    linarith
  have hC_bd : ∀ᶠ n : ℕ in atTop,
      ‖ODE.sturmCos q ξ₀ (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
        (Real.cos ((n : ℝ) * π * ξ₀) : ℂ)‖ ≤ (K₃ + B) * (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max 1 N₀), hfreq_bounds] with n hn ⟨hk_ge, hdif⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
    have h1 := hL1 n ((le_max_right 1 _).trans hn)
    set k := eigenFreq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
    have hk1 : 1 ≤ ‖(k : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1.1] using hn_r.trans hk_ge
    have hc := hC0 (k : ℂ) hk1 ξ₀ hξ₀
    simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1.1] at hc
    have hc_cos : ‖Complex.cos ((k : ℂ) * ξ₀) - (Real.cos ((n : ℝ) * π * ξ₀) : ℂ)‖ ≤
        B * (1 / (n : ℝ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      calc |Real.cos (k * ξ₀) - Real.cos ((n : ℝ) * π * ξ₀)|
          ≤ |k * ξ₀ - (n : ℝ) * π * ξ₀| := abs_cos_sub_cos_le' _ _
        _ = |k - (n : ℝ) * π| * |ξ₀| := by rw [← sub_mul, abs_mul]
        _ ≤ (B / (n : ℝ)) * 1 := mul_le_mul hdif hξ₀_bd (abs_nonneg _) (by positivity)
        _ = B * (1 / (n : ℝ)) := by ring
    have hK₃_le : K₃ / k ≤ K₃ * (1 / (n : ℝ)) :=
      (div_le_div_of_nonneg_left hK₃ (Nat.cast_pos.2 hn1) hk_ge).trans_eq (by ring)
    rw [h1.2.1]
    have htri := norm_add_le
      (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀))
      (Complex.cos ((k : ℂ) * ξ₀) - (Real.cos ((n : ℝ) * π * ξ₀) : ℂ))
    rw [show (ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - Complex.cos ((k : ℂ) * ξ₀)) +
        (Complex.cos ((k : ℂ) * ξ₀) - (Real.cos ((n : ℝ) * π * ξ₀) : ℂ)) =
      ODE.sturmCos q ξ₀ ((k : ℂ) ^ 2) - (Real.cos ((n : ℝ) * π * ξ₀) : ℂ) by ring] at htri
    linarith
  exact ⟨squeeze_zero_norm' hS_bd (by simpa only [mul_zero] using hinv_lim.const_mul (K₄ + 1)),
    squeeze_zero_norm' hC_bd (by simpa only [mul_zero] using hinv_lim.const_mul (K₃ + B))⟩

/-- **Equation (16) Wronskian boundary relation at `x = 0`**: when two Case (i) eigenfunctions
for the same potential `q` share zeros `x_seq k → 0` with `idx k → ∞`, their boundary values
satisfy `(-h + γ₀ * cos(idx k * π * ξ₀)) - (-h' + γ₀' * cos(idx k * π * ξ₀)) → 0`. -/
theorem eq16_boundary_relation_at_zero {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    {h H h' H' γ₀ γ₁ γ₀' γ₁' : ℝ} {ξ₀ ξ₁ : ℝ}
    (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1)
    {idx : ℕ → ℕ} {x_seq : ℕ → ℝ} (hidx : Tendsto idx atTop atTop)
    (hx_mem : ∀ᶠ k in atTop, x_seq k ∈ Icc (0 : ℝ) 1)
    (hx_lim : Tendsto x_seq atTop (𝓝 0))
    (hz₁ : ∀ᶠ k in atTop,
      eigenfn q (h : WithTop ℝ) γ₀ ξ₀ (x_seq k)
        (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (idx k)) = 0)
    (hz₂ : ∀ᶠ k in atTop,
      eigenfn q (h' : WithTop ℝ) γ₀' ξ₀ (x_seq k)
        (eigenvalSeq q (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' ξ₀ ξ₁ (idx k)) = 0) :
    Tendsto (fun k ↦
      (-h + γ₀ * Real.cos ((idx k : ℝ) * π * ξ₀)) -
        (-h' + γ₀' * Real.cos ((idx k : ℝ) * π * ξ₀)))
      atTop (𝓝 0) := by
  have hBase : lemma1BaseFreq (h : WithTop ℝ) (H : WithTop ℝ) =
      lemma1BaseFreq (h' : WithTop ℝ) (H' : WithTop ℝ) := by
    funext n; simp only [lemma1BaseFreq_coe_coe]
  have hW := tendsto_eigenfn_wronskian_zero_of_common_zeros hq
    (Or.inl WithTop.coe_ne_top) (Or.inl WithTop.coe_ne_top) hBase
    γ₀ γ₁ γ₀' γ₁' hξ₀ hξ₁ hξ₀ hξ₁ ⟨le_rfl, zero_le_one⟩ hidx hx_mem hx_lim hz₁ hz₂
  obtain ⟨hS₁, hC₁⟩ := tendsto_sturmCos_sturmSin_eigenvalSeq hq h H γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨hS₂, hC₂⟩ := tendsto_sturmCos_sturmSin_eigenvalSeq hq h' H' γ₀' γ₁' hξ₀ hξ₁
  have hS₁k : Tendsto (fun k ↦ ODE.sturmSin q ξ₀
      (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (idx k))) atTop (𝓝 0) :=
    hS₁.comp hidx
  have hS₂k : Tendsto (fun k ↦ ODE.sturmSin q ξ₀
      (eigenvalSeq q (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' ξ₀ ξ₁ (idx k))) atTop (𝓝 0) :=
    hS₂.comp hidx
  have hC₁k : Tendsto (fun k ↦ ODE.sturmCos q ξ₀
        (eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (idx k)) -
      (Real.cos ((idx k : ℝ) * π * ξ₀) : ℂ)) atTop (𝓝 0) :=
    hC₁.comp hidx
  have hC₂k : Tendsto (fun k ↦ ODE.sturmCos q ξ₀
        (eigenvalSeq q (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' ξ₀ ξ₁ (idx k)) -
      (Real.cos ((idx k : ℝ) * π * ξ₀) : ℂ)) atTop (𝓝 0) :=
    hC₂.comp hidx
  let lam₁ : ℕ → ℂ := fun k ↦ eigenvalSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ (idx k)
  let lam₂ : ℕ → ℂ := fun k ↦
    eigenvalSeq q (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' ξ₀ ξ₁ (idx k)
  let φ₁ : ℕ → ℂ := fun k ↦ eigenfn q (h : WithTop ℝ) γ₀ ξ₀ 0 (lam₁ k)
  let φ₁' : ℕ → ℂ := fun k ↦ eigenfnDeriv q (h : WithTop ℝ) γ₀ ξ₀ 0 (lam₁ k)
  let φ₂ : ℕ → ℂ := fun k ↦ eigenfn q (h' : WithTop ℝ) γ₀' ξ₀ 0 (lam₂ k)
  let φ₂' : ℕ → ℂ := fun k ↦ eigenfnDeriv q (h' : WithTop ℝ) γ₀' ξ₀ 0 (lam₂ k)
  let c : ℕ → ℝ := fun k ↦ Real.cos ((idx k : ℝ) * π * ξ₀)
  have hφ₁_sub : Tendsto (fun k ↦ φ₁ k - 1) atTop (𝓝 0) := by
    have heq : (fun k ↦ φ₁ k - 1) = fun k ↦ -(γ₀ : ℂ) * ODE.sturmSin q ξ₀ (lam₁ k) := by
      ext k
      dsimp only [φ₁]
      rw [eigenfn_zero, bdryLeft_coe, bdryLeftFinite_apply, ODE.sturmSin_zero,
        ODE.sturmSinDeriv_zero]
      ring
    rw [heq]
    have hmul := hS₁k.const_mul (-(γ₀ : ℂ))
    rw [mul_zero] at hmul
    exact hmul
  have hφ₂_sub : Tendsto (fun k ↦ φ₂ k - 1) atTop (𝓝 0) := by
    have heq : (fun k ↦ φ₂ k - 1) = fun k ↦ -(γ₀' : ℂ) * ODE.sturmSin q ξ₀ (lam₂ k) := by
      ext k
      dsimp only [φ₂]
      rw [eigenfn_zero, bdryLeft_coe, bdryLeftFinite_apply, ODE.sturmSin_zero,
        ODE.sturmSinDeriv_zero]
      ring
    rw [heq]
    have hmul := hS₂k.const_mul (-(γ₀' : ℂ))
    rw [mul_zero] at hmul
    exact hmul
  have hφ₁'_sub : Tendsto (fun k ↦ φ₁' k - ((-h + γ₀ * c k : ℝ) : ℂ)) atTop (𝓝 0) := by
    have heq : (fun k ↦ φ₁' k - ((-h + γ₀ * c k : ℝ) : ℂ)) =
        fun k ↦ (γ₀ : ℂ) * (ODE.sturmCos q ξ₀ (lam₁ k) - (c k : ℂ)) := by
      ext k
      dsimp only [φ₁', c]
      rw [eigenfnDeriv_zero, bdryLeft_coe, bdryLeftFinite_apply, ODE.sturmCos_zero,
        ODE.sturmCosDeriv_zero]
      push_cast; ring
    rw [heq]
    have hmul := hC₁k.const_mul (γ₀ : ℂ)
    rw [mul_zero] at hmul
    exact hmul
  have hφ₂'_sub : Tendsto (fun k ↦ φ₂' k - ((-h' + γ₀' * c k : ℝ) : ℂ)) atTop (𝓝 0) := by
    have heq : (fun k ↦ φ₂' k - ((-h' + γ₀' * c k : ℝ) : ℂ)) =
        fun k ↦ (γ₀' : ℂ) * (ODE.sturmCos q ξ₀ (lam₂ k) - (c k : ℂ)) := by
      ext k
      dsimp only [φ₂', c]
      rw [eigenfnDeriv_zero, bdryLeft_coe, bdryLeftFinite_apply, ODE.sturmCos_zero,
        ODE.sturmCosDeriv_zero]
      push_cast; ring
    rw [heq]
    have hmul := hC₂k.const_mul (γ₀' : ℂ)
    rw [mul_zero] at hmul
    exact hmul
  have hφ₁'_bd : ∀ᶠ k in atTop, ‖φ₁' k‖ ≤ |h| + |γ₀| + 1 := by
    filter_upwards [tendsto_zero_iff_norm_tendsto_zero.1 hφ₁'_sub |>.eventually
      (eventually_le_nhds zero_lt_one)] with k hk
    have hlead : ‖((-h + γ₀ * c k : ℝ) : ℂ)‖ ≤ |h| + |γ₀| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc1 : |γ₀ * c k| ≤ |γ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    calc ‖φ₁' k‖ = ‖(φ₁' k - ((-h + γ₀ * c k : ℝ) : ℂ)) + ((-h + γ₀ * c k : ℝ) : ℂ)‖ := by
          congr 1; ring
      _ ≤ ‖φ₁' k - ((-h + γ₀ * c k : ℝ) : ℂ)‖ + ‖((-h + γ₀ * c k : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + (|h| + |γ₀|) := add_le_add hk hlead
      _ = |h| + |γ₀| + 1 := by ring
  have hφ₂'_bd : ∀ᶠ k in atTop, ‖φ₂' k‖ ≤ |h'| + |γ₀'| + 1 := by
    filter_upwards [tendsto_zero_iff_norm_tendsto_zero.1 hφ₂'_sub |>.eventually
      (eventually_le_nhds zero_lt_one)] with k hk
    have hlead : ‖((-h' + γ₀' * c k : ℝ) : ℂ)‖ ≤ |h'| + |γ₀'| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc1 : |γ₀' * c k| ≤ |γ₀'| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    calc ‖φ₂' k‖ = ‖(φ₂' k - ((-h' + γ₀' * c k : ℝ) : ℂ)) + ((-h' + γ₀' * c k : ℝ) : ℂ)‖ := by
          congr 1; ring
      _ ≤ ‖φ₂' k - ((-h' + γ₀' * c k : ℝ) : ℂ)‖ + ‖((-h' + γ₀' * c k : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + (|h'| + |γ₀'|) := add_le_add hk hlead
      _ = |h'| + |γ₀'| + 1 := by ring
  have hp1 : Tendsto (fun k ↦ φ₁' k * (φ₂ k - 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.1 hφ₂_sub).const_mul (|h| + |γ₀| + 1))
    filter_upwards [hφ₁'_bd] with k hk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hp2 : Tendsto (fun k ↦ φ₂' k * (φ₁ k - 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.1 hφ₁_sub).const_mul (|h'| + |γ₀'| + 1))
    filter_upwards [hφ₂'_bd] with k hk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hcomb : Tendsto (fun k ↦
      (((-h + γ₀ * c k) - (-h' + γ₀' * c k) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have heq : (fun k ↦ (((-h + γ₀ * c k) - (-h' + γ₀' * c k) : ℝ) : ℂ)) =
        fun k ↦ (φ₁' k * φ₂ k - φ₂' k * φ₁ k) - φ₁' k * (φ₂ k - 1) + φ₂' k * (φ₁ k - 1) -
          (φ₁' k - ((-h + γ₀ * c k : ℝ) : ℂ)) + (φ₂' k - ((-h' + γ₀' * c k : ℝ) : ℂ)) := by
      ext k; push_cast; ring
    rw [heq]
    simpa only [sub_zero, add_zero] using (((hW.sub hp1).add hp2).sub hφ₁'_sub).add hφ₂'_sub
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomb
  rw [Complex.zero_re] at hre
  exact hre.congr fun k ↦ Complex.ofReal_re _

private lemma sturmClampPot_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1)) :
    ODE.sturmClampPot q₁ = ODE.sturmClampPot q₂ := by
  ext x
  rcases le_total x 0 with hx0 | hx0
  · rw [ODE.sturmClampPot_of_le_zero q₁ hx0, ODE.sturmClampPot_of_le_zero q₂ hx0]
    exact hq ⟨le_rfl, zero_le_one⟩
  · rcases le_total x 1 with hx1 | hx1
    · rw [ODE.sturmClampPot_of_mem q₁ ⟨hx0, hx1⟩, ODE.sturmClampPot_of_mem q₂ ⟨hx0, hx1⟩]
      exact hq ⟨hx0, hx1⟩
    · rw [ODE.sturmClampPot_of_one_le q₁ hx1, ODE.sturmClampPot_of_one_le q₂ hx1]
      exact hq ⟨zero_le_one, le_rfl⟩

private lemma sturmPropMat_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    ODE.sturmPropMat q₁ x lam = ODE.sturmPropMat q₂ x lam := by
  have hgen : ODE.sturmGenMat q₁ lam = ODE.sturmGenMat q₂ lam := by
    ext t i j
    rw [ODE.sturmGenMat_apply, ODE.sturmGenMat_apply, sturmClampPot_congr hq]
  rw [ODE.sturmPropMat_def, ODE.sturmPropMat_def, hgen]

private lemma sturmCos_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    ODE.sturmCos q₁ x lam = ODE.sturmCos q₂ x lam := by
  rw [ODE.sturmCos_def, ODE.sturmCos_def, sturmPropMat_congr hq x lam]

private lemma sturmCosDeriv_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    ODE.sturmCosDeriv q₁ x lam = ODE.sturmCosDeriv q₂ x lam := by
  rw [ODE.sturmCosDeriv_def, ODE.sturmCosDeriv_def, sturmPropMat_congr hq x lam]

private lemma sturmSin_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    ODE.sturmSin q₁ x lam = ODE.sturmSin q₂ x lam := by
  rw [ODE.sturmSin_def, ODE.sturmSin_def, sturmPropMat_congr hq x lam]

private lemma sturmSinDeriv_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (x : ℝ) (lam : ℂ) :
    ODE.sturmSinDeriv q₁ x lam = ODE.sturmSinDeriv q₂ x lam := by
  rw [ODE.sturmSinDeriv_def, ODE.sturmSinDeriv_def, sturmPropMat_congr hq x lam]

private lemma eigenvalSeq_coe_coe_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (h H γ₀ γ₁ ξ₀ ξ₁ : ℝ) (n : ℕ) :
    eigenvalSeq q₁ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n =
      eigenvalSeq q₂ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n := by
  have hcf : charFun q₁ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ =
      charFun q₂ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ := by
    ext lam
    rw [charFun_coe_coe, charFun_coe_coe, sturmCos_congr hq, sturmSin_congr hq,
      sturmCosDeriv_congr hq, sturmSinDeriv_congr hq, sturmCos_congr hq, sturmSin_congr hq,
      sturmCos_congr hq, sturmSin_congr hq]
  rw [eigenvalSeq_def, eigenvalSeq_def, hcf]

private lemma eigenfn_coe_congr {q₁ q₂ : ℝ → ℝ} (hq : EqOn q₁ q₂ (Icc 0 1))
    (h γ₀ ξ₀ x : ℝ) (lam : ℂ) :
    eigenfn q₁ (h : WithTop ℝ) γ₀ ξ₀ x lam = eigenfn q₂ (h : WithTop ℝ) γ₀ ξ₀ x lam := by
  rw [eigenfn_coe, eigenfn_coe, sturmCos_congr hq, sturmSin_congr hq, sturmCos_congr hq,
    sturmSin_congr hq]

private lemma one_sub_cos_pi_rat_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < 1 - Real.cos (π * (ξ : ℝ)) := by
  have h0 : (0 : ℝ) < π * (ξ : ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hξ.1)
  have hpi : π * (ξ : ℝ) < π := by
    nlinarith [Real.pi_pos, show (ξ : ℝ) < 1 from by exact_mod_cast hξ.2]
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
  rw [Real.cos_zero] at hlt
  linarith

private lemma one_add_cos_pi_rat_pos {ξ : ℚ} (hξ : ξ ∈ Ioo (0 : ℚ) 1) :
    0 < 1 + Real.cos (π * (ξ : ℝ)) := by
  have h0 : (0 : ℝ) < π * (ξ : ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hξ.1)
  have hpi : π * (ξ : ℝ) < π := by
    nlinarith [Real.pi_pos, show (ξ : ℝ) < 1 from by exact_mod_cast hξ.2]
  have hlt := Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
  rw [Real.cos_pi] at hlt
  linarith

/-- **Step 2 recovery of `γ₀, h` via Equation (16)**: once `meanZeroPot q` and `meanZeroPot q'`
agree on `[0, 1]`, dense common nodal zeros along `m ≡ 0` and `m ≡ 1` modulo
`caseOnePeriod ξ₀ ξ₁` near `x = 0` imply `γ₀ = γ₀'` and `h = h'`. -/
theorem caseOne_boundary_params_eq_of_eq16 {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h H h' H' γ₀ γ₁ γ₀' γ₁' : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hq_eq : EqOn (meanZeroPot q) (meanZeroPot q') (Icc 0 1))
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 0)
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n j =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n j) :
    γ₀ = γ₀' ∧ h = h' := by
  have hξ₀_icc : (ξ₀ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hξ₀.1.le, by exact_mod_cast hξ₀.2.le⟩
  have hξ₁_icc : (ξ₁ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hξ₁.1.le, by exact_mod_cast hξ₁.2.le⟩
  let q₀ := meanZeroPot q
  let q₀' := meanZeroPot q'
  have hq₀ : ContDiffOn ℝ 1 q₀ (Icc 0 1) := contDiffOn_meanZeroPot hq
  have hq₀' : ContDiffOn ℝ 1 q₀' (Icc 0 1) := contDiffOn_meanZeroPot hq'
  have hnod_ev : ∀ᶠ n in atTop,
      IsNodalZeroSeq q₀ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n
        (nodalZeroSeq q₀ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n) :=
    eventually_isNodalZeroSeq hq₀ (h : WithTop ℝ) (H : WithTop ℝ) (Or.inl WithTop.coe_ne_top)
      γ₀ γ₁ hξ₀_icc hξ₁_icc
  have hnod_ev' : ∀ᶠ n in atTop,
      IsNodalZeroSeq q₀' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n
        (nodalZeroSeq q₀' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n) :=
    eventually_isNodalZeroSeq hq₀' (h' : WithTop ℝ) (H' : WithTop ℝ) (Or.inl WithTop.coe_ne_top)
      γ₀' γ₁' hξ₀_icc hξ₁_icc
  have hshift := nodalZeroSeq_meanZeroPot_eventually hq (h : WithTop ℝ) (H : WithTop ℝ)
    (Or.inl WithTop.coe_ne_top) γ₀ γ₁ hξ₀_icc hξ₁_icc
  have hshift' := nodalZeroSeq_meanZeroPot_eventually hq' (h' : WithTop ℝ) (H' : WithTop ℝ)
    (Or.inl WithTop.coe_ne_top) γ₀' γ₁' hξ₀_icc hξ₁_icc
  have rel_of_res : ∀ (r : ℕ),
      IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
        (caseOnePeriod ξ₀ ξ₁) r →
      ∃ idx : ℕ → ℕ, (∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = r % caseOnePeriod ξ₀ ξ₁) ∧
        Tendsto (fun k ↦
          (-h + γ₀ * Real.cos ((idx k : ℝ) * π * (ξ₀ : ℝ))) -
            (-h' + γ₀' * Real.cos ((idx k : ℝ) * π * (ξ₀ : ℝ))))
          atTop (𝓝 0) := fun r hdr ↦ by
    obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
      exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hdr ⟨le_rfl, zero_le_one⟩
    have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
    let x_seq : ℕ → ℝ := fun k ↦
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)
    have hx_mem : ∀ᶠ k in atTop, x_seq k ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [hidx.eventually hshift, hidx.eventually hnod_ev] with k hk_sh hk_nod
      have hmem : nodalZeroSeq q₀ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
          (idx k) (j k) ∈ Ioo (0 : ℝ) 1 := hk_nod.2.1 (j k)
      have hxeq : x_seq k = nodalZeroSeq q₀ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) := by
        dsimp only [x_seq]; rw [← hk_sh]
      exact hxeq ▸ Ioo_subset_Icc_self hmem
    have hz₁ : ∀ᶠ k in atTop,
        eigenfn q₀ (h : WithTop ℝ) γ₀ (ξ₀ : ℝ) (x_seq k)
          (eigenvalSeq q₀ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k)) =
          0 := by
      filter_upwards [hidx.eventually hshift, hidx.eventually hnod_ev] with k hk_sh hk_nod
      have hxeq : x_seq k = nodalZeroSeq q₀ (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) := by
        dsimp only [x_seq]; rw [← hk_sh]
      rw [hxeq]
      exact (hk_nod.2.2 _ (hk_nod.2.1 (j k))).2 ⟨j k, rfl⟩
    have hz₂ : ∀ᶠ k in atTop,
        eigenfn q₀ (h' : WithTop ℝ) γ₀' (ξ₀ : ℝ) (x_seq k)
          (eigenvalSeq q₀ (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ)
            (idx k)) = 0 := by
      filter_upwards [hidx.eventually heq, hidx.eventually hshift', hidx.eventually hnod_ev'] with
          k hkeq hk_sh' hk_nod'
      have hxeq : x_seq k = nodalZeroSeq q₀' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁'
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) := by
        dsimp only [x_seq]; rw [hkeq (j k) (hjS k), ← hk_sh']
      rw [eigenfn_coe_congr hq_eq, eigenvalSeq_coe_coe_congr hq_eq, hxeq]
      exact (hk_nod'.2.2 _ (hk_nod'.2.1 (j k))).2 ⟨j k, rfl⟩
    exact ⟨idx, hmod, eq16_boundary_relation_at_zero hq₀ hξ₀_icc hξ₁_icc
      hidx hx_mem hlim hz₁ hz₂⟩
  obtain ⟨idx₀, hmod₀, hlim₀⟩ := rel_of_res 0 hd0
  obtain ⟨idx₁, hmod₁, hlim₁⟩ := rel_of_res 1 hd1
  have hconst₀ : (-h + γ₀) - (-h' + γ₀') = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (hlim₀.congr fun k ↦ ?_)
    have hm : idx₀ k % caseOnePeriod ξ₀ ξ₁ = 0 := by simpa using hmod₀ k
    rw [(trig_phases_of_mod_zero hm).2.1]
    ring
  have hconst₁ : (-h + γ₀ * Real.cos (π * (ξ₀ : ℝ))) -
      (-h' + γ₀' * Real.cos (π * (ξ₀ : ℝ))) = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (hlim₁.congr fun k ↦ ?_)
    have hm : idx₁ k % caseOnePeriod ξ₀ ξ₁ = 1 := by
      rw [hmod₁ k]
      exact Nat.mod_eq_of_lt (two_le_caseOnePeriod ξ₀ ξ₁)
    rw [(trig_phases_of_mod_one hm).2.1]
  have hγ₀_mul : (γ₀ - γ₀') * (1 - Real.cos (π * (ξ₀ : ℝ))) = 0 := by linarith
  have hγ₀ : γ₀ = γ₀' := by
    rcases mul_eq_zero.1 hγ₀_mul with h0 | h0
    · linarith
    · exact absurd h0 (one_sub_cos_pi_rat_pos hξ₀).ne'
  exact ⟨hγ₀, by linarith⟩

end Eq16Wronskian

/-! ### Theorem 1 (Uniqueness) and Corollary 1 (Reconstruction) -/

section UniquenessAndReconstruction

/-- Density along `m ≡ 0 [MOD caseOnePeriod ξ₀ ξ₁]` uniquely determines `caseOneLimitFn`
on `[0, 1]`. -/
theorem caseOneLimitFn_eq_of_dense {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h H h' H' γ₀ γ₁ γ₀' γ₁' : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 0)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n j =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n j) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      caseOneLimitFn q h H γ₀ γ₁ x = caseOneLimitFn q' h' H' γ₀' γ₁' x := by
  intro x hx
  obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
    exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd0 hx
  have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
  have hmod' : ∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 0 := fun k ↦ by simpa using hmod k
  have hL := tendsto_caseOne_eq15_even hq h H γ₀ γ₁ hξ₀ hξ₁ hx j hidx hmod' hlim
  have hev_eq : ∀ᶠ k in atTop,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁'
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) := by
    filter_upwards [hidx.eventually heq] with k hk
    exact hk (j k) (hjS k)
  have hlim' : Tendsto (fun k ↦ nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁'
      (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x) :=
    hlim.congr' hev_eq
  have hR := tendsto_caseOne_eq15_even hq' h' H' γ₀' γ₁' hξ₀ hξ₁ hx j hidx hmod' hlim'
  have hR_same : Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / (idx k : ℝ)))
      atTop (𝓝 (caseOneLimitFn q' h' H' γ₀' γ₁' x)) :=
    hR.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [← hk])
  exact tendsto_nhds_unique hL hR_same

/-- Density along `m ≡ 1 [MOD caseOnePeriod ξ₀ ξ₁]` uniquely determines `caseOneLimitFnOdd`
on `[0, 1]`. -/
theorem caseOneLimitFnOdd_eq_of_dense {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h H h' H' γ₀ γ₁ γ₀' γ₁' : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n j =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n j) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      caseOneLimitFnOdd q h H γ₀ γ₁ ξ₀ ξ₁ x = caseOneLimitFnOdd q' h' H' γ₀' γ₁' ξ₀ ξ₁ x := by
  intro x hx
  obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
    exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd1 hx
  have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
  have hmod' : ∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 1 := fun k ↦ by
    rw [hmod k]
    exact Nat.mod_eq_of_lt (two_le_caseOnePeriod ξ₀ ξ₁)
  have hL := tendsto_caseOne_eq15_odd hq h H γ₀ γ₁ hξ₀ hξ₁ hx j hidx hmod' hlim
  have hev_eq : ∀ᶠ k in atTop,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁'
          (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) := by
    filter_upwards [hidx.eventually heq] with k hk
    exact hk (j k) (hjS k)
  have hlim' : Tendsto (fun k ↦ nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁'
      (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x) :=
    hlim.congr' hev_eq
  have hR := tendsto_caseOne_eq15_odd hq' h' H' γ₀' γ₁' hξ₀ hξ₁ hx j hidx hmod' hlim'
  have hR_same : Tendsto (fun k ↦
      ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k) -
          ((j k : ℝ) + 1 / 2) / (idx k : ℝ)))
      atTop (𝓝 (caseOneLimitFnOdd q' h' H' γ₀' γ₁' ξ₀ ξ₁ x)) :=
    hR.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [← hk])
  exact tendsto_nhds_unique hL hR_same

/-- **Theorem 1 (Case (i) Uniqueness up to mean-zero shift)**: for `q, q' ∈ C¹([0, 1])` and
`ξ₀, ξ₁ ∈ (0, 1) ∩ ℚ`, if `nodalZeroSeq` agrees eventually on `S n` where `S` is dense in
`[0, 1]` along both `m ≡ 0` and `m ≡ 1` modulo `caseOnePeriod ξ₀ ξ₁`, then
`meanZeroPot q = meanZeroPot q'` on `[0, 1]` and `h = h'`, `H = H'`, `γ₀ = γ₀'`, `γ₁ = γ₁'`. -/
theorem theorem1_shift {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h H h' H' γ₀ γ₁ γ₀' γ₁' : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 0)
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n j =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n j) :
    (∀ x ∈ Icc (0 : ℝ) 1, meanZeroPot q x = meanZeroPot q' x) ∧
      h = h' ∧ H = H' ∧ γ₀ = γ₀' ∧ γ₁ = γ₁' := by
  have hf0 := caseOneLimitFn_eq_of_dense hq hq' hξ₀ hξ₁ hd0 heq
  have hf1 := caseOneLimitFnOdd_eq_of_dense hq hq' hξ₀ hξ₁ hd1 heq
  have hQ_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      ODE.sturmHalfInt (meanZeroPot q) x = ODE.sturmHalfInt (meanZeroPot q') x := fun x hx ↦ by
    have hfx := hf0 x hx
    have hf00 := hf0 0 ⟨le_rfl, zero_le_one⟩
    have hf01 := hf0 1 ⟨zero_le_one, le_rfl⟩
    rw [caseOneLimitFn_zero, caseOneLimitFn_zero] at hf00
    rw [caseOneLimitFn_one, caseOneLimitFn_one] at hf01
    rw [caseOneLimitFn_eq_meanZeroPot hq.continuousOn h H γ₀ γ₁ hx,
      caseOneLimitFn_eq_meanZeroPot hq'.continuousOn h' H' γ₀' γ₁' hx,
      caseOneLimitFn_apply, caseOneLimitFn_apply] at hfx
    have hQ1 : ODE.sturmHalfInt (meanZeroPot q) 1 = 0 := by
      rw [ODE.sturmHalfInt_def, integral_meanZeroPot hq.continuousOn, mul_zero]
    have hQ1' : ODE.sturmHalfInt (meanZeroPot q') 1 = 0 := by
      rw [ODE.sturmHalfInt_def, integral_meanZeroPot hq'.continuousOn, mul_zero]
    rw [hQ1, hQ1'] at hfx
    linear_combination hfx - (hf01 - hf00) * x - hf00
  have hq_shift : EqOn (meanZeroPot q) (meanZeroPot q') (Icc 0 1) := fun x hx ↦ by
    have hd1_m := hasDerivWithinAt_sturmHalfInt (continuousOn_meanZeroPot hq.continuousOn) hx
    have hd2_m := (hasDerivWithinAt_sturmHalfInt (continuousOn_meanZeroPot hq'.continuousOn)
      hx).congr (fun s hs ↦ hQ_eq s hs) (hQ_eq x hx)
    have huniq := (uniqueDiffOn_Icc_zero_one x hx).eq hd1_m hd2_m
    have heq_d : (1 / 2 : ℝ) * meanZeroPot q x = (1 / 2 : ℝ) * meanZeroPot q' x := by
      simpa using congrArg (· (1 : ℝ)) huniq
    linarith
  obtain ⟨hγ₀, hh⟩ := caseOne_boundary_params_eq_of_eq16 hq hq' hξ₀ hξ₁ hq_shift hd0 hd1 heq
  have hev1 : γ₁ - H = γ₁' - H' := by
    have h1 := hf0 1 ⟨zero_le_one, le_rfl⟩
    rwa [caseOneLimitFn_one, caseOneLimitFn_one] at h1
  have hodd1 : -H - γ₁ * Real.cos (π * (ξ₁ : ℝ)) = -H' - γ₁' * Real.cos (π * (ξ₁ : ℝ)) := by
    have h1 := hf1 1 ⟨zero_le_one, le_rfl⟩
    rwa [caseOneLimitFnOdd_one, caseOneLimitFnOdd_one] at h1
  have hγ₁_mul : (γ₁ - γ₁') * (1 + Real.cos (π * (ξ₁ : ℝ))) = 0 := by linarith
  have hγ₁ : γ₁ = γ₁' := by
    rcases mul_eq_zero.1 hγ₁_mul with h0 | h0
    · linarith
    · exact absurd h0 (one_add_cos_pi_rat_pos hξ₁).ne'
  have hH : H = H' := by linarith
  exact ⟨hq_shift, hh, hH, hγ₀, hγ₁⟩

/-- **Theorem 1 (Case (i) Uniqueness)**: under the mean-zero normalization
`∫ t in 0..1, q t = 0` and `∫ t in 0..1, q' t = 0`, dense common nodal zeros along `m ≡ 0` and
`m ≡ 1` modulo `caseOnePeriod ξ₀ ξ₁` uniquely determine `q` on `[0, 1]` and `h, H, γ₀, γ₁`. -/
theorem theorem1 {q q' : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    (hq_int : ∫ t in (0 : ℝ)..1, q t = 0) (hq'_int : ∫ t in (0 : ℝ)..1, q' t = 0)
    {h H h' H' γ₀ γ₁ γ₀' γ₁' : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 0)
    (hd1 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 1)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ) n j =
        nodalZeroSeq q' (h' : WithTop ℝ) (H' : WithTop ℝ) γ₀' γ₁' (ξ₀ : ℝ) (ξ₁ : ℝ) n j) :
    (∀ x ∈ Icc (0 : ℝ) 1, q x = q' x) ∧
      h = h' ∧ H = H' ∧ γ₀ = γ₀' ∧ γ₁ = γ₁' := by
  obtain ⟨hq_shift, hh, hH, hγ₀, hγ₁⟩ := theorem1_shift hq hq' hξ₀ hξ₁ hd0 hd1 heq
  refine ⟨fun x hx ↦ ?_, hh, hH, hγ₀, hγ₁⟩
  simpa only [meanZeroPot_apply, hq_int, hq'_int, sub_zero] using hq_shift x hx

/-- **Corollary 1 (Reconstruction algorithm)**: if `f : ℝ → ℝ` agrees on `[0, 1]` with the
Equation (15) limit of `nodalZeroSeq q` along `m ≡ 0 [MOD caseOnePeriod ξ₀ ξ₁]`, then `f`
reconstructs `meanZeroPot q` on `(0, 1)` as well as `γ₀ - h` and `γ₁ - H`. -/
theorem corollary1_reconstruction {q f : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    {h H γ₀ γ₁ : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 0)
    (hf_lim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ (idx : ℕ → ℕ) (j : ∀ k, Fin (idx k)),
      Tendsto idx atTop atTop → (∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 0) →
      (∀ k, j k ∈ S (idx k)) →
      Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
        (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x) →
      Tendsto (fun k ↦ ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
          (idx k) (j k) - ((j k : ℝ) + 1 / 2) / (idx k : ℝ))) atTop (𝓝 (f x))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv f x + f 0 - f 1) = meanZeroPot q x) ∧
      γ₀ - h = f 0 ∧ γ₁ - H = f 1 ∧
      γ₀ = f 0 + h ∧ γ₁ = f 1 + H ∧ h = γ₀ - f 0 ∧ H = γ₁ - f 1 := by
  have hf_eq : ∀ x ∈ Icc (0 : ℝ) 1, f x = caseOneLimitFn q h H γ₀ γ₁ x := fun x hx ↦ by
    obtain ⟨idx, j, hmono, hmod, hjS, hlim⟩ :=
      exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod hd0 hx
    have hidx : Tendsto idx atTop atTop := hmono.tendsto_atTop
    have hmod' : ∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 0 := fun k ↦ by simpa using hmod k
    exact tendsto_nhds_unique (hf_lim x hx idx j hidx hmod' hjS hlim)
      (tendsto_caseOne_eq15_even hq h H γ₀ γ₁ hξ₀ hξ₁ hx j hidx hmod' hlim)
  have hf0 : f 0 = γ₀ - h :=
    (hf_eq 0 ⟨le_rfl, zero_le_one⟩).trans (caseOneLimitFn_zero q h H γ₀ γ₁)
  have hf1 : f 1 = γ₁ - H :=
    (hf_eq 1 ⟨zero_le_one, le_rfl⟩).trans (caseOneLimitFn_one q h H γ₀ γ₁)
  refine ⟨fun x hx ↦ ?_, hf0.symm, hf1.symm, by linarith, by linarith, by linarith, by linarith⟩
  have hderiv : deriv f x = deriv (caseOneLimitFn q h H γ₀ γ₁) x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ hf_eq y hy)
  rw [hderiv, hf0, hf1, ← caseOneLimitFn_zero q h H γ₀ γ₁, ← caseOneLimitFn_one q h H γ₀ γ₁]
  exact caseOneLimitFn_deriv_reconstruction hq.continuousOn h H γ₀ γ₁ hx

/-- Corollary 1 potential reconstruction under `∫ t in 0..1, q t = 0`:
`2 * (deriv f x + f 0 - f 1) = q x` on `(0, 1)`. -/
theorem corollary1_reconstruction_of_integral_zero {q f : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq_int : ∫ t in (0 : ℝ)..1, q t = 0)
    {h H γ₀ γ₁ : ℝ} {ξ₀ ξ₁ : ℚ}
    (hξ₀ : ξ₀ ∈ Ioo (0 : ℚ) 1) (hξ₁ : ξ₁ ∈ Ioo (0 : ℚ) 1)
    {S : ∀ n : ℕ, Set (Fin n)}
    (hd0 : IsDenseNodalMod S q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
      (caseOnePeriod ξ₀ ξ₁) 0)
    (hf_lim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ (idx : ℕ → ℕ) (j : ∀ k, Fin (idx k)),
      Tendsto idx atTop atTop → (∀ k, idx k % caseOnePeriod ξ₀ ξ₁ = 0) →
      (∀ k, j k ∈ S (idx k)) →
      Tendsto (fun k ↦ nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁
        (ξ₀ : ℝ) (ξ₁ : ℝ) (idx k) (j k)) atTop (𝓝 x) →
      Tendsto (fun k ↦ ((idx k : ℝ) ^ 2 * π ^ 2) *
        (nodalZeroSeq q (h : WithTop ℝ) (H : WithTop ℝ) γ₀ γ₁ (ξ₀ : ℝ) (ξ₁ : ℝ)
          (idx k) (j k) - ((j k : ℝ) + 1 / 2) / (idx k : ℝ))) atTop (𝓝 (f x))) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv f x + f 0 - f 1) = q x) ∧
      γ₀ - h = f 0 ∧ γ₁ - H = f 1 := by
  obtain ⟨hrec, hf0, hf1, _⟩ := corollary1_reconstruction hq hξ₀ hξ₁ hd0 hf_lim
  refine ⟨fun x hx ↦ ?_, hf0, hf1⟩
  simpa only [meanZeroPot_apply, hq_int, sub_zero] using hrec x hx

end UniquenessAndReconstruction

/-! ### Example 1 and Joint Intended-Domain Non-Vacuity -/

section ExampleOne

/-- Smooth mean-zero potential `x ↦ cos(π x)` from Example 1 (`arXiv:2202.03336`). -/
def ex1Pot (x : ℝ) : ℝ :=
  Real.cos (π * x)

/-- Definitional unfolding of `ex1Pot`. -/
theorem ex1Pot_def : ex1Pot = fun x ↦ Real.cos (π * x) := by
  rfl

/-- Pointwise evaluation formula for `ex1Pot`. -/
@[simp, grind =]
theorem ex1Pot_apply (x : ℝ) : ex1Pot x = Real.cos (π * x) := by
  rfl

/-- `ex1Pot` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_ex1Pot : ContDiffOn ℝ 1 ex1Pot (Icc 0 1) := by
  rw [ex1Pot_def]
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn

/-- `ex1Pot` has zero mean on `[0, 1]`: `∫ t in 0..1, ex1Pot t = 0`. -/
theorem integral_ex1Pot : ∫ t in (0 : ℝ)..1, ex1Pot t = 0 := by
  have h := ODE.sturmHalfInt_cos_pi_one
  rw [ODE.sturmHalfInt_def] at h
  have hint : ∫ t in (0 : ℝ)..1, Real.cos (π * t) = 0 := by linarith
  simpa only [ex1Pot_def] using hint

/-- Example 1 period: `caseOnePeriod (2 / 5) (6 / 7) = 70`. -/
theorem ex1_period : caseOnePeriod (2 / 5 : ℚ) (6 / 7 : ℚ) = 70 := by
  rw [caseOnePeriod_def]
  norm_num

/-- Closed-form evaluation of `caseOneLimitFn ex1Pot 1 2 3 6`. -/
theorem ex1_limitFn (x : ℝ) :
    caseOneLimitFn ex1Pot 1 2 3 6 x = 2 * x + (Real.sin (π * x) - 2 * π) / (2 * π) + 3 := by
  rw [caseOneLimitFn_apply, ex1Pot_def, ODE.sturmHalfInt_cos_pi_one, ODE.sturmHalfInt_cos_pi]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Example 1 nodal asymptotic expansion (`main.tex:727–732`)**: the interior nodal zeros of
`(ex1Pot, h = 1, H = 2, γ₀ = 3, γ₁ = 6, ξ₀ = 2 / 5, ξ₁ = 6 / 7)` satisfy the displayed expansion
up to `O(n⁻³)` (sharpening `o(n⁻²)`). -/
theorem ex1_nodal_asymp :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀, ∀ j : Fin n,
      let x := nodalZeroSeq ex1Pot ((1 : ℝ) : WithTop ℝ) ((2 : ℝ) : WithTop ℝ) 3 6
        ((2 / 5 : ℚ) : ℝ) ((6 / 7 : ℚ) : ℝ) n j
      let a := ((j : ℝ) + 1 / 2) / (n : ℝ)
      |x - (a + ((-1 + (-1 : ℝ) ^ n *
            (6 * Real.cos (6 * (n : ℝ) * π / 7) - 3 * Real.cos (3 * (n : ℝ) * π / 5))) /
            ((n : ℝ) ^ 2 * π ^ 2)) * a +
          (Real.sin (((j : ℝ) + 1 / 2) * π / (n : ℝ)) - 2 * π) / (2 * (n : ℝ) ^ 2 * π ^ 3) +
          (3 / ((n : ℝ) ^ 2 * π ^ 2)) * Real.cos (2 * (n : ℝ) * (π / 5)))| ≤ C / (n : ℝ) ^ 3 := by
  have hξ₀ : ((2 / 5 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hξ₁ : ((6 / 7 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨N₀, C₀, hC₀, hL3⟩ := lemma3_caseOne contDiffOn_ex1Pot 1 2 3 6 hξ₀ hξ₁
  have hQ1 : ODE.sturmHalfInt ex1Pot 1 = 0 := by
    rw [ex1Pot_def]; exact ODE.sturmHalfInt_cos_pi_one
  refine ⟨max 1 N₀, C₀ + (15 / π ^ 2 + C₀) / (2 * π ^ 2), by positivity, fun n hn j ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hj := (hL3 n ((le_max_right 1 _).trans hn)).2 j
  set x := nodalZeroSeq ex1Pot ((1 : ℝ) : WithTop ℝ) ((2 : ℝ) : WithTop ℝ) 3 6
    ((2 / 5 : ℚ) : ℝ) ((6 / 7 : ℚ) : ℝ) n j
  set a := ((j : ℝ) + 1 / 2) / (n : ℝ)
  have ha_icc : a ∈ Icc (0 : ℝ) 1 := by
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨by positivity, (div_le_one hn_pos).2 (by linarith)⟩
  let A_n : ℝ := -1 + (-1 : ℝ) ^ n *
    (6 * Real.cos (6 * (n : ℝ) * π / 7) - 3 * Real.cos (3 * (n : ℝ) * π / 5))
  let B_n : ℝ := -1 + 3 * Real.cos (2 * (n : ℝ) * (π / 5))
  have hc6 : |6 * Real.cos (6 * (n : ℝ) * π / 7)| ≤ 6 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hc3 : |3 * Real.cos (3 * (n : ℝ) * π / 5)| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hA_bd : |A_n| ≤ 10 := by
    have hsub_bd : |(-1 : ℝ) ^ n *
        (6 * Real.cos (6 * (n : ℝ) * π / 7) - 3 * Real.cos (3 * (n : ℝ) * π / 5))| ≤ 9 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (abs_sub _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by have h1 : |(-1 : ℝ)| = 1 := by norm_num
                                     linarith)
  have hB_bd : |B_n| ≤ 4 := by
    have hc2 : |3 * Real.cos (2 * (n : ℝ) * (π / 5))| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    exact (abs_add_le _ _).trans (by have h1 : |(-1 : ℝ)| = 1 := by norm_num
                                     linarith)
  have hQx_bd : |ODE.sturmHalfInt ex1Pot x| ≤ 1 := by
    rw [ex1Pot_def, ODE.sturmHalfInt_cos_pi, abs_div, abs_of_pos (by positivity : 0 < 2 * π),
      div_le_one (by positivity)]
    exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
  have hasymp : |x - (a + (A_n * a + ODE.sturmHalfInt ex1Pot x + B_n) /
      ((n : ℝ) ^ 2 * π ^ 2))| ≤ C₀ / (n : ℝ) ^ 3 := by
    refine (le_of_eq ?_).trans hj
    congr 1; dsimp only [A_n, B_n]
    rw [hQ1, show (n : ℝ) * π * ((6 / 7 : ℚ) : ℝ) = 6 * (n : ℝ) * π / 7 by push_cast; ring,
      show (n : ℝ) * π * (1 - ((2 / 5 : ℚ) : ℝ)) = 3 * (n : ℝ) * π / 5 by push_cast; ring,
      show (n : ℝ) * π * ((2 / 5 : ℚ) : ℝ) = 2 * (n : ℝ) * (π / 5) by push_cast; ring]
    ring
  have hnum_bd : |A_n * a + ODE.sturmHalfInt ex1Pot x + B_n| ≤ 15 := by
    have hAa : |A_n * a| ≤ 10 := by
      rw [abs_mul, abs_of_nonneg ha_icc.1]
      exact (mul_le_mul hA_bd ha_icc.2 ha_icc.1 (by norm_num)).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hAa hQx_bd)) hB_bd).trans_eq (by norm_num))
  have hxa_le : |x - a| ≤ (15 / π ^ 2 + C₀) / (n : ℝ) ^ 2 := by
    have ht : |(A_n * a + ODE.sturmHalfInt ex1Pot x + B_n) / ((n : ℝ) ^ 2 * π ^ 2)| ≤
        (15 / π ^ 2) / (n : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 * π ^ 2)]
      exact (div_le_div_of_nonneg_right hnum_bd (by positivity)).trans_eq (by ring)
    have hC_le : C₀ / (n : ℝ) ^ 3 ≤ C₀ / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hC₀ (sq_pos_of_pos hn_pos) (by nlinarith)
    rw [show x - a = (x - (a + (A_n * a + ODE.sturmHalfInt ex1Pot x + B_n) /
      ((n : ℝ) ^ 2 * π ^ 2))) + (A_n * a + ODE.sturmHalfInt ex1Pot x + B_n) /
      ((n : ℝ) ^ 2 * π ^ 2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hasymp.trans hC_le) ht).trans_eq (by ring))
  have hQ_lip : |ODE.sturmHalfInt ex1Pot x - ODE.sturmHalfInt ex1Pot a| ≤ (1 / 2) * |x - a| := by
    rw [ex1Pot_def, ODE.sturmHalfInt_cos_pi, ODE.sturmHalfInt_cos_pi, ← sub_div, abs_div,
      abs_of_pos (by positivity : 0 < 2 * π)]
    have hsin : |Real.sin (π * x) - Real.sin (π * a)| ≤ π * |x - a| :=
      (Real.abs_sin_sub_sin_le _ _).trans_eq
        (by rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos])
    exact (div_le_div_of_nonneg_right hsin (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hQ_diff : |(ODE.sturmHalfInt ex1Pot x - ODE.sturmHalfInt ex1Pot a) /
      ((n : ℝ) ^ 2 * π ^ 2)| ≤ ((15 / π ^ 2 + C₀) / (2 * π ^ 2)) / (n : ℝ) ^ 3 := by
    have hnum : |ODE.sturmHalfInt ex1Pot x - ODE.sturmHalfInt ex1Pot a| ≤
        ((15 / π ^ 2 + C₀) / 2) / (n : ℝ) ^ 2 :=
      hQ_lip.trans ((mul_le_mul_of_nonneg_left hxa_le (by positivity)).trans_eq (by ring))
    rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 * π ^ 2)]
    calc |_| / ((n : ℝ) ^ 2 * π ^ 2)
        ≤ (((15 / π ^ 2 + C₀) / 2) / (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 * π ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((15 / π ^ 2 + C₀) / (2 * π ^ 2)) / (n : ℝ) ^ 4 := by ring
      _ ≤ ((15 / π ^ 2 + C₀) / (2 * π ^ 2)) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hn_pos 3)
            (pow_le_pow_right₀ hn1_r (by norm_num))
  have hQa_id : (ODE.sturmHalfInt ex1Pot a - 1) / ((n : ℝ) ^ 2 * π ^ 2) =
      (Real.sin (((j : ℝ) + 1 / 2) * π / (n : ℝ)) - 2 * π) / (2 * (n : ℝ) ^ 2 * π ^ 3) := by
    rw [ex1Pot_def, ODE.sturmHalfInt_cos_pi,
      show π * a = ((j : ℝ) + 1 / 2) * π / (n : ℝ) by dsimp only [a]; field_simp [hn_pos.ne']]
    field_simp [Real.pi_ne_zero, hn_pos.ne']
  dsimp only
  have hsplit : x - (a + ((-1 + (-1 : ℝ) ^ n *
          (6 * Real.cos (6 * (n : ℝ) * π / 7) - 3 * Real.cos (3 * (n : ℝ) * π / 5))) /
          ((n : ℝ) ^ 2 * π ^ 2)) * a +
        (Real.sin (((j : ℝ) + 1 / 2) * π / (n : ℝ)) - 2 * π) / (2 * (n : ℝ) ^ 2 * π ^ 3) +
        (3 / ((n : ℝ) ^ 2 * π ^ 2)) * Real.cos (2 * (n : ℝ) * (π / 5))) =
      (x - (a + (A_n * a + ODE.sturmHalfInt ex1Pot x + B_n) / ((n : ℝ) ^ 2 * π ^ 2))) +
        (ODE.sturmHalfInt ex1Pot x - ODE.sturmHalfInt ex1Pot a) / ((n : ℝ) ^ 2 * π ^ 2) := by
    rw [← hQa_id]; dsimp only [A_n, B_n]
    field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hasymp hQ_diff).trans_eq (by ring))

/-- **Example 1 (`arXiv:2202.03336` Section 3.1)**: for `ex1Pot x = cos(π x)`, `h = 1`, `H = 2`,
`γ₀ = 3`, `γ₁ = 6`, `ξ₀ = 2 / 5`, `ξ₁ = 6 / 7`, `f = caseOneLimitFn ex1Pot 1 2 3 6` satisfies
the closed-form formula, boundary evaluations `f 0 = 2`, `f 1 = 4`, potential reconstruction
`2 * (deriv f x + f 0 - f 1) = ex1Pot x`, recovery `f 0 + 1 = 3`, `f 1 + 2 = 6`, and Eq. (15)
convergence along `m = 70 * (k + 1)`. -/
theorem example1 :
    let f := caseOneLimitFn ex1Pot 1 2 3 6
    (∀ x : ℝ, f x = 2 * x + (Real.sin (π * x) - 2 * π) / (2 * π) + 3) ∧
      f 0 = 2 ∧ f 1 = 4 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 2 * (deriv f x + f 0 - f 1) = ex1Pot x) ∧
      f 0 + 1 = 3 ∧ f 1 + 2 = 6 ∧
      ∀ {x : ℝ} {j : ∀ k : ℕ, Fin (70 * (k + 1))},
        x ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k ↦ nodalZeroSeq ex1Pot (1 : WithTop ℝ) (2 : WithTop ℝ) 3 6
          ((2 / 5 : ℚ) : ℝ) ((6 / 7 : ℚ) : ℝ) (70 * (k + 1)) (j k)) atTop (𝓝 x) →
        Tendsto (fun k ↦ (((70 * (k + 1) : ℕ) : ℝ) ^ 2 * π ^ 2) *
          (nodalZeroSeq ex1Pot (1 : WithTop ℝ) (2 : WithTop ℝ) 3 6
            ((2 / 5 : ℚ) : ℝ) ((6 / 7 : ℚ) : ℝ) (70 * (k + 1)) (j k) -
            ((j k : ℝ) + 1 / 2) / ((70 * (k + 1) : ℕ) : ℝ))) atTop (𝓝 (f x)) := by
  dsimp only
  refine ⟨ex1_limitFn, ?_, ?_, ?_, ?_, ?_, fun {x j} hx hlim ↦ ?_⟩
  · rw [caseOneLimitFn_zero]; norm_num
  · rw [caseOneLimitFn_one]; norm_num
  · intro x hx
    exact caseOneLimitFn_deriv_reconstruction_of_integral_zero contDiffOn_ex1Pot.continuousOn
      integral_ex1Pot 1 2 3 6 hx
  · rw [caseOneLimitFn_zero]; norm_num
  · rw [caseOneLimitFn_one]; norm_num
  · have hξ₀ : (2 / 5 : ℚ) ∈ Ioo (0 : ℚ) 1 := by norm_num
    have hξ₁ : (6 / 7 : ℚ) ∈ Ioo (0 : ℚ) 1 := by norm_num
    have hidx : Tendsto (fun k : ℕ ↦ 70 * (k + 1)) atTop atTop :=
      (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
    have hmod : ∀ k : ℕ, (70 * (k + 1)) % caseOnePeriod (2 / 5 : ℚ) (6 / 7 : ℚ) = 0 := by
      intro k; rw [ex1_period]; omega
    exact tendsto_caseOne_eq15_even contDiffOn_ex1Pot 1 2 3 6 hξ₀ hξ₁ hx j hidx hmod hlim

/-- **Joint intended-domain non-vacuity for Theorem 1**: all hypotheses of `theorem1` are
jointly satisfied by the smooth non-constant mean-zero potential `ex1Pot x = cos(π x)` with
`h = 1, H = 2, γ₀ = 3, γ₁ = 6`, rational points `ξ₀ = 2 / 5, ξ₁ = 6 / 7`, and full nodal
subsets `S _ = univ` modulo `70 = caseOnePeriod (2 / 5) (6 / 7)`. -/
theorem example1_theorem1_nonvacuous :
    ContDiffOn ℝ 1 ex1Pot (Icc 0 1) ∧
      (∫ t in (0 : ℝ)..1, ex1Pot t = 0) ∧
      (2 / 5 : ℚ) ∈ Ioo (0 : ℚ) 1 ∧
      (6 / 7 : ℚ) ∈ Ioo (0 : ℚ) 1 ∧
      IsDenseNodalMod (fun _ ↦ univ) ex1Pot (1 : WithTop ℝ) (2 : WithTop ℝ) 3 6
        ((2 / 5 : ℚ) : ℝ) ((6 / 7 : ℚ) : ℝ) 70 0 ∧
      IsDenseNodalMod (fun _ ↦ univ) ex1Pot (1 : WithTop ℝ) (2 : WithTop ℝ) 3 6
        ((2 / 5 : ℚ) : ℝ) ((6 / 7 : ℚ) : ℝ) 70 1 := by
  have hξ₀ : (2 / 5 : ℚ) ∈ Ioo (0 : ℚ) 1 := by norm_num
  have hξ₁ : (6 / 7 : ℚ) ∈ Ioo (0 : ℚ) 1 := by norm_num
  have hξ₀_icc : ((2 / 5 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hξ₁_icc : ((6 / 7 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨contDiffOn_ex1Pot, integral_ex1Pot, hξ₀, hξ₁, ?_, ?_⟩
  · exact isDenseNodalMod_univ contDiffOn_ex1Pot (1 : WithTop ℝ) (2 : WithTop ℝ)
      (Or.inl WithTop.coe_ne_top) 3 6 hξ₀_icc hξ₁_icc (by norm_num : 0 < 70) 0
  · exact isDenseNodalMod_univ contDiffOn_ex1Pot (1 : WithTop ℝ) (2 : WithTop ℝ)
      (Or.inl WithTop.coe_ne_top) 3 6 hξ₀_icc hξ₁_icc (by norm_num : 0 < 70) 1

end ExampleOne

end Papers.arxiv_2202_03336
