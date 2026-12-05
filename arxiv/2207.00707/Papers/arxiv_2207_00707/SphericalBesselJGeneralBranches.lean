module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v1),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2207_00707.SphericalBesselJ

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-`n` Proposition 2 Branches and Table 4 Enclosures for `j_n(x)` (Section 3)

General-order branch partition and numerical Table 4 enclosures for `j_n(x)`
(`Real.sphericalBesselJ n`) in Section 3 (`sec:SolvableViajn`, lines 707–944) of
`arXiv:2207.00707v1`:

1. **Cylindrical Bessel identity recall (TeX L940)**:
   `j_n(x) = √(π / (2 * x)) * J_{n + 1/2}(x)` for `x > 0`.
2. **Table 4 (`Table:InfimaAndSupremaOfj0(x)`, TeX L813–851)**:
   Six-digit numerical enclosures for `j0InfsupumAbscissa m` and `j_0(j0InfsupumAbscissa m)`
   at `m = ±1, ±2`.
3. **Analytic numerator and isolated critical points for general `j_n`**:
   Entire analytic factor `jNumFun n x = (Complex.hankelPolyFactor n x).re = x^(n+1) j_n(x)`,
   derivative numerator `jDerivNumFun n x = x^(n+2) j_n'(x)`, finiteness on compact intervals,
   positivity of `j_{n+1}'(x)` on `(0, 1]`, and non-degenerate extrema.
4. **Positive local extrema and signed canonical branches**:
   Enumeration `jnExtremaPos n : ℕ → ℝ` via `sInf`, signed abscissas `jnInfsupumAbscissa n m`,
   and maximally monotonic canonical branch partition `jnBranchInterval n b`.
5. **Unconditional General-`n` Proposition 2 and `tan x - x = 0` on branch `b = 2`**:
   Supplemented Table 3 LHS `jTableLHS n x`, unconditional Proposition 2 theorems, and
   `tanFixedRootPos = branchInverse (Real.sphericalBesselJ 1) (jnBranchInterval 1 2) 0`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2207_00707

/-! ### Cylindrical Bessel identity recall (TeX L940) -/

/-- **Cylindrical Bessel identity** (TeX L940): `j_n(x) = √(π / (2 * x)) * J_{n + 1/2}(x)`. -/
theorem sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.sphericalBesselJ n x =
      Real.sqrt (Real.pi / (2 * x)) * Real.besselJ ((n : ℝ) + 1 / 2) x :=
  Real.sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half n hx

/-! ### Table 4 (`Table:InfimaAndSupremaOfj0(x)`) 6-digit numerical enclosures -/

/-- At every nonzero critical point of `j_0`, `j_1(x) = 0` and therefore `j_0(x) = cos x`. -/
theorem sphericalBesselJ_zero_eq_cos_of_deriv_eq_zero {x : ℝ} (hx : x ≠ 0)
    (hd : deriv (Real.sphericalBesselJ 0) x = 0) :
    Real.sphericalBesselJ 0 x = Real.cos x := by
  rw [Real.deriv_sphericalBesselJ 0 hx, Nat.cast_zero, zero_div, zero_mul, zero_sub, neg_eq_zero,
    Real.sphericalBesselJ_one_eq hx, sub_eq_zero] at hd
  rw [Real.sphericalBesselJ_zero_eq hx]
  exact mul_right_cancel₀ hx (by
    calc Real.sin x / x * x = Real.sin x / x ^ 2 * x ^ 2 := by field_simp [hx]
      _ = Real.cos x / x * x ^ 2 := by rw [hd]
      _ = Real.cos x * x := by field_simp [hx])

private lemma pos_of_hasDerivAt_pos_zero {f f' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf0 : f 0 = 0)
    (hp : ∀ s : ℝ, 0 < s → 0 < f' s) {t : ℝ} (ht : 0 < t) : 0 < f t := by
  have hm : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hd s).deriv]; exact hp s hs
  simpa [hf0] using hm (by simp) ht.le ht
private lemma cos_lt_taylor4 {t : ℝ} (ht : 0 < t) : Real.cos t < 1 - t ^ 2 / 2 + t ^ 4 / 24 :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_zero (by fun_prop)
    (fun s ↦ (((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (Real.sin_gt_sub_cube hs)) ht
private lemma sin_lt_taylor5 {t : ℝ} (ht : 0 < t) : Real.sin t < t - t ^ 3 / 6 + t ^ 5 / 120 :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_zero (by fun_prop)
    (fun s ↦ ((((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (cos_lt_taylor4 hs)) ht
private lemma taylor6_lt_cos {t : ℝ} (ht : 0 < t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 < Real.cos t :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_zero (by fun_prop)
    (fun s ↦ ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
      ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (sin_lt_taylor5 hs)) ht
private lemma taylor7_lt_sin {t : ℝ} (ht : 0 < t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 < Real.sin t :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_zero (by fun_prop)
    (fun s ↦ ((Real.hasDerivAt_sin s).sub ((((hasDerivAt_id' s).sub
      ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
      ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (taylor6_lt_cos hs)) ht
private lemma sin_lt_of_lt_one {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Real.sin u < Real.sin v :=
  Real.strictMonoOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ huv
private lemma cos_lt_of_lt_one {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Real.cos v < Real.cos u :=
  Real.strictAntiOn_cos ⟨hu, by linarith [Real.pi_gt_three]⟩
    ⟨hu.trans huv.le, by linarith [Real.pi_gt_three]⟩ huv
private lemma mul_sin_sub_cos_pos_of_lb {a u u0 : ℝ} (ha : 0 < a) (hu0 : 0 < u0) (hu : u ≤ 1)
    (hlt : u0 < u) (hnum : 1 - u0 ^ 2 / 2 + u0 ^ 4 / 24 <
      a * (u0 - u0 ^ 3 / 6 + u0 ^ 5 / 120 - u0 ^ 7 / 5040)) :
    0 < a * Real.sin u - Real.cos u := by
  nlinarith [sin_lt_of_lt_one hu0.le hu hlt, cos_lt_of_lt_one hu0.le hu hlt,
    taylor7_lt_sin hu0, cos_lt_taylor4 hu0]
private lemma mul_sin_sub_cos_neg_of_ub {b u u1 : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hu1 : u1 ≤ 1)
    (hlt : u < u1) (hnum : b * (u1 - u1 ^ 3 / 6 + u1 ^ 5 / 120) <
      1 - u1 ^ 2 / 2 + u1 ^ 4 / 24 - u1 ^ 6 / 720) :
    b * Real.sin u - Real.cos u < 0 := by
  have hu1_pos : 0 < u1 := lt_of_le_of_lt hu hlt
  nlinarith [sin_lt_of_lt_one hu hu1 hlt, cos_lt_of_lt_one hu hu1 hlt,
    sin_lt_taylor5 hu1_pos, taylor6_lt_cos hu1_pos]
private lemma sin_mem_Ioo_of_bounds {u u0 u1 l r : ℝ} (hu0 : 0 < u0) (hu1 : u1 ≤ 1)
    (h1 : u0 < u) (h2 : u < u1)
    (hl : l < u0 - u0 ^ 3 / 6 + u0 ^ 5 / 120 - u0 ^ 7 / 5040)
    (hr : u1 - u1 ^ 3 / 6 + u1 ^ 5 / 120 < r) : Real.sin u ∈ Ioo l r := by
  have hs1 := sin_lt_of_lt_one hu0.le (h2.le.trans hu1) h1
  have hs2 := sin_lt_of_lt_one (hu0.le.trans h1.le) hu1 h2
  exact ⟨by linarith [taylor7_lt_sin hu0], by linarith [sin_lt_taylor5 (hu0.trans (h1.trans h2))]⟩
private lemma sin_sub_x_mul_cos_eq_half3Pi (x : ℝ) :
    Real.sin x - x * Real.cos x =
      x * Real.sin (3 * Real.pi / 2 - x) - Real.cos (3 * Real.pi / 2 - x) := by
  have hx : x = (Real.pi / 2 - (3 * Real.pi / 2 - x)) + Real.pi := by ring
  conv_lhs =>
    rw [hx, Real.sin_add_pi, Real.sin_pi_div_two_sub, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  ring
private lemma sin_sub_x_mul_cos_eq_half5Pi (x : ℝ) :
    Real.sin x - x * Real.cos x =
      Real.cos (5 * Real.pi / 2 - x) - x * Real.sin (5 * Real.pi / 2 - x) := by
  have hx : x = (Real.pi / 2 - (5 * Real.pi / 2 - x)) + 2 * Real.pi := by ring
  conv_lhs =>
    rw [hx, Real.sin_add_two_pi, Real.sin_pi_div_two_sub, Real.cos_add_two_pi,
      Real.cos_pi_div_two_sub]
  ring
private lemma pi_bounds_d20 :
    (3.14159265358979323846 : ℝ) < Real.pi ∧ Real.pi < (3.14159265358979323847 : ℝ) :=
  ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
private lemma sphericalBesselJ_one_pos_4493409 :
    0 < Real.sphericalBesselJ 1 (4493409 / 1000000) := by
  set x : ℝ := 4493409 / 1000000; have hx : x ≠ 0 := by norm_num [x]
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d20
  rw [Real.sphericalBesselJ_one_eq hx, show Real.sin x / x ^ 2 - Real.cos x / x =
    (Real.sin x - x * Real.cos x) / x ^ 2 by field_simp [hx], sin_sub_x_mul_cos_eq_half3Pi]
  exact div_pos (mul_sin_sub_cos_pos_of_lb (u0 := 21897998 / 10 ^ 8) (by norm_num [x])
    (by norm_num) (by linarith) (by dsimp [x]; linarith) (by norm_num [x])) (by norm_num [x])
private lemma sphericalBesselJ_one_neg_4493410 :
    Real.sphericalBesselJ 1 (4493410 / 1000000) < 0 := by
  set x : ℝ := 4493410 / 1000000; have hx : x ≠ 0 := by norm_num [x]
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d20
  rw [Real.sphericalBesselJ_one_eq hx, show Real.sin x / x ^ 2 - Real.cos x / x =
    (Real.sin x - x * Real.cos x) / x ^ 2 by field_simp [hx], sin_sub_x_mul_cos_eq_half3Pi]
  exact div_neg_of_neg_of_pos (mul_sin_sub_cos_neg_of_ub (u1 := 21897899 / 10 ^ 8)
    (by norm_num [x]) (by dsimp [x]; linarith) (by norm_num) (by dsimp [x]; linarith)
    (by norm_num [x])) (by norm_num [x])
private lemma j0InfsupumAbscissa_one_tight :
    j0InfsupumAbscissa 1 ∈ Ioo (4493409 / 1000000 : ℝ) (4493410 / 1000000 : ℝ) := by
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo' (a := 4493409 / 1000000)
    (b := 4493410 / 1000000) (by norm_num) (Real.continuous_sphericalBesselJ 1).continuousOn
    ⟨sphericalBesselJ_one_neg_4493410, sphericalBesselJ_one_pos_4493409⟩
  have hmem : r ∈ Ioo (3 : ℝ) 5 :=
    ⟨lt_trans (by norm_num) hr_mem.1, lt_trans hr_mem.2 (by norm_num)⟩
  have hr_unique : r = tanFixedRootPos := strictAntiOn_sphericalBesselJ_one_Ioo.injOn hmem
    tanFixedRootPos_mem_Ioo_branch (hr_eq.trans sphericalBesselJ_one_tanFixedRootPos.symm)
  rwa [j0InfsupumAbscissa_one, ← hr_unique]

/-- **Table 4 (`m = 1`, abscissa)**: `4.49340 < x_{0,1} < 4.49342`. -/
theorem j0InfsupumAbscissa_one_mem_Ioo :
    j0InfsupumAbscissa 1 ∈ Ioo (449340 / 100000 : ℝ) (449342 / 100000 : ℝ) := by
  rw [j0InfsupumAbscissa_one]; exact tanFixedRootPos_mem_Ioo

/-- **Table 4 (`m = -1`, abscissa)**: `-4.49342 < x_{0,-1} < -4.49340`. -/
theorem j0InfsupumAbscissa_neg_one_mem_Ioo :
    j0InfsupumAbscissa (-1) ∈ Ioo (-449342 / 100000 : ℝ) (-449340 / 100000 : ℝ) := by
  have h := j0InfsupumAbscissa_one_mem_Ioo; rw [j0InfsupumAbscissa_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Table 4 (`m = 0`, ordinate)**: `j_0(x_{0,0}) = 1`. -/
theorem sphericalBesselJ_zero_at_zero_abscissa :
    Real.sphericalBesselJ 0 (j0InfsupumAbscissa 0) = 1 := by
  rw [j0InfsupumAbscissa_zero, Real.sphericalBesselJ_zero_arg]

/-- **Table 4 (`m = 1`, ordinate)**: `-0.21724 < j_0(x_{0,1}) < -0.21723` (paper: `-0.217234`). -/
theorem sphericalBesselJ_zero_at_one_mem_Ioo :
    Real.sphericalBesselJ 0 (j0InfsupumAbscissa 1) ∈
      Ioo (-21724 / 100000 : ℝ) (-21723 / 100000 : ℝ) := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d20; have ht := j0InfsupumAbscissa_one_tight
  have hd : deriv (Real.sphericalBesselJ 0) (j0InfsupumAbscissa 1) = 0 := by
    rw [j0InfsupumAbscissa_one]; exact deriv_sphericalBesselJ_zero_tanFixedRootPos
  rw [sphericalBesselJ_zero_eq_cos_of_deriv_eq_zero (lt_trans (by norm_num) ht.1).ne' hd]
  have hcos : Real.cos (j0InfsupumAbscissa 1) =
      -Real.sin (3 * Real.pi / 2 - j0InfsupumAbscissa 1) := by
    have hx : j0InfsupumAbscissa 1 =
        (Real.pi / 2 - (3 * Real.pi / 2 - j0InfsupumAbscissa 1)) + Real.pi := by ring
    conv_lhs => rw [hx, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  rw [hcos]
  have hs := sin_mem_Ioo_of_bounds (u := 3 * Real.pi / 2 - j0InfsupumAbscissa 1)
    (u0 := 21897898 / 10 ^ 8) (u1 := 21897999 / 10 ^ 8) (l := 21723 / 100000)
    (r := 21724 / 100000) (by norm_num) (by norm_num) (by linarith [ht.2]) (by linarith [ht.1])
    (by norm_num) (by norm_num)
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- **Table 4 (`m = -1`, ordinate)**: `-0.21724 < j_0(x_{0,-1}) < -0.21723`. -/
theorem sphericalBesselJ_zero_at_neg_one_mem_Ioo :
    Real.sphericalBesselJ 0 (j0InfsupumAbscissa (-1)) ∈
      Ioo (-21724 / 100000 : ℝ) (-21723 / 100000 : ℝ) := by
  rw [j0InfsupumAbscissa_neg, sphericalBesselJ_neg, pow_zero, one_mul]
  exact sphericalBesselJ_zero_at_one_mem_Ioo

private lemma sphericalBesselJ_one_neg_7725251 :
    Real.sphericalBesselJ 1 (7725251 / 1000000) < 0 := by
  set x : ℝ := 7725251 / 1000000; have hx : x ≠ 0 := by norm_num [x]
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d20
  rw [Real.sphericalBesselJ_one_eq hx, show Real.sin x / x ^ 2 - Real.cos x / x =
    (Real.sin x - x * Real.cos x) / x ^ 2 by field_simp [hx], sin_sub_x_mul_cos_eq_half5Pi]
  have hpos : 0 < x * Real.sin (5 * Real.pi / 2 - x) - Real.cos (5 * Real.pi / 2 - x) :=
    mul_sin_sub_cos_pos_of_lb (u0 := 12873063 / 10 ^ 8) (by norm_num [x]) (by norm_num)
      (by dsimp [x]; linarith) (by dsimp [x]; linarith) (by norm_num [x])
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num [x])
private lemma sphericalBesselJ_one_pos_7725252 :
    0 < Real.sphericalBesselJ 1 (7725252 / 1000000) := by
  set x : ℝ := 7725252 / 1000000; have hx : x ≠ 0 := by norm_num [x]
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d20
  rw [Real.sphericalBesselJ_one_eq hx, show Real.sin x / x ^ 2 - Real.cos x / x =
    (Real.sin x - x * Real.cos x) / x ^ 2 by field_simp [hx], sin_sub_x_mul_cos_eq_half5Pi]
  have hlt : x * Real.sin (5 * Real.pi / 2 - x) - Real.cos (5 * Real.pi / 2 - x) < 0 :=
    mul_sin_sub_cos_neg_of_ub (u1 := 12872964 / 10 ^ 8) (by norm_num [x])
      (by dsimp [x]; linarith) (by norm_num) (by dsimp [x]; linarith) (by norm_num [x])
  exact div_pos (by linarith) (by norm_num [x])
private lemma sphericalBesselJ_one_neg_on_Ioc_tanFixedRootPos :
    ∀ x ∈ Ioc tanFixedRootPos (7725251 / 1000000), Real.sphericalBesselJ 1 x < 0 := by
  let h : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))).congr_deriv
      (by ring)
  have htan_pi : Real.pi < tanFixedRootPos :=
    lt_trans Real.pi_lt_four (lt_trans (by norm_num) tanFixedRootPos_mem_Ioo.1)
  have htan_2pi : tanFixedRootPos < 2 * Real.pi :=
    lt_trans tanFixedRootPos_mem_Ioo.2 (by linarith [Real.pi_gt_three])
  have h77_lt : (7725251 / 1000000 : ℝ) < 5 * Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have h2pi_lt : 2 * Real.pi < (7725251 / 1000000 : ℝ) := by linarith [Real.pi_lt_d4]
  have h_tan : h tanFixedRootPos = 0 := by
    have hj := sphericalBesselJ_one_tanFixedRootPos
    rw [Real.sphericalBesselJ_one_eq tanFixedRootPos_pos.ne'] at hj
    have hm := congrArg (fun y ↦ tanFixedRootPos ^ 2 * y) hj
    dsimp only [h]; field_simp [tanFixedRootPos_pos.ne'] at hm; linarith
  have ha_neg : h (7725251 / 1000000) < 0 := by
    have hj := sphericalBesselJ_one_neg_7725251
    rw [Real.sphericalBesselJ_one_eq (by norm_num)] at hj
    have hm := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < (7725251 / 1000000) ^ 2) hj
    dsimp only [h]; field_simp at hm; linarith
  have h_anti : StrictAntiOn h (Icc Real.pi (2 * Real.pi)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv, ← neg_neg (Real.sin t), ← Real.sin_sub_pi]
    exact mul_neg_of_pos_of_neg (Real.pi_pos.trans ht.1)
      (neg_neg_iff_pos.mpr (Real.sin_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h_mono : StrictMonoOn h (Icc (2 * Real.pi) (5 * Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv, ← Real.sin_sub_two_pi]
    exact mul_pos (lt_trans (by positivity) ht.1)
      (Real.sin_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  intro x hx; have hx_pos : 0 < x := lt_trans tanFixedRootPos_pos hx.1
  rw [Real.sphericalBesselJ_one_eq hx_pos.ne', show Real.sin x / x ^ 2 - Real.cos x / x =
    h x / x ^ 2 by dsimp only [h]; field_simp [hx_pos.ne']]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx_pos)
  rcases le_or_gt x (2 * Real.pi) with hle | hgt
  · have := h_anti ⟨htan_pi.le, htan_2pi.le⟩ ⟨(htan_pi.trans hx.1).le, hle⟩ hx.1; linarith [h_tan]
  · have := h_mono.monotoneOn ⟨hgt.le, hx.2.trans h77_lt.le⟩ ⟨h2pi_lt.le,
    h77_lt.le⟩ hx.2; linarith [ha_neg]
private lemma j0InfsupumAbscissa_two_tight :
    j0InfsupumAbscissa 2 ∈ Ioo (7725251 / 1000000 : ℝ) (7725252 / 1000000 : ℝ) := by
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo (a := 7725251 / 1000000)
    (b := 7725252 / 1000000) (by norm_num) (Real.continuous_sphericalBesselJ 1).continuousOn
    ⟨sphericalBesselJ_one_neg_7725251, sphericalBesselJ_one_pos_7725252⟩
  obtain ⟨m, _, hrm⟩ := (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero 1
    (lt_trans (by norm_num) hr_mem.1)).mp hr_eq
  have hm2 : 2 ≤ m := by
    by_contra! hm_lt; have hm_eq : m = 1 := by omega
    rw [hm_eq, ← tanFixedRootPos_eq_sphericalBesselJZero] at hrm
    linarith [tanFixedRootPos_mem_Ioo.2, hr_mem.1]
  have hz2_le_r : Real.sphericalBesselJZero 1 2 ≤ r :=
    (Real.strictMono_sphericalBesselJZero 1).monotone hm2 |>.trans hrm.symm.le
  have h1_lt_2 : tanFixedRootPos < Real.sphericalBesselJZero 1 2 := by
    rw [tanFixedRootPos_eq_sphericalBesselJZero]
    exact Real.strictMono_sphericalBesselJZero 1 (by omega)
  have ha_lt_z2 : (7725251 / 1000000 : ℝ) < Real.sphericalBesselJZero 1 2 := by
    by_contra! hle
    exact (sphericalBesselJ_one_neg_on_Ioc_tanFixedRootPos (Real.sphericalBesselJZero 1 2)
      ⟨h1_lt_2, hle⟩).ne (Real.sphericalBesselJ_sphericalBesselJZero 1 (by omega))
  have hj2 : j0InfsupumAbscissa 2 = Real.sphericalBesselJZero 1 2 := by
    rw [j0InfsupumAbscissa_of_nonneg (by norm_num)]; rfl
  rw [hj2]; exact ⟨ha_lt_z2, lt_of_le_of_lt hz2_le_r hr_mem.2⟩

/-- **Table 4 (`m = 2`, abscissa)**: `7.72524 < x_{0,2} < 7.72526`. -/
theorem j0InfsupumAbscissa_two_mem_Ioo :
    j0InfsupumAbscissa 2 ∈ Ioo (772524 / 100000 : ℝ) (772526 / 100000 : ℝ) :=
  ⟨lt_trans (by norm_num) j0InfsupumAbscissa_two_tight.1,
   lt_trans j0InfsupumAbscissa_two_tight.2 (by norm_num)⟩

/-- **Table 4 (`m = -2`, abscissa)**: `-7.72526 < x_{0,-2} < -7.72524`. -/
theorem j0InfsupumAbscissa_neg_two_mem_Ioo :
    j0InfsupumAbscissa (-2) ∈ Ioo (-772526 / 100000 : ℝ) (-772524 / 100000 : ℝ) := by
  have h := j0InfsupumAbscissa_two_mem_Ioo; rw [j0InfsupumAbscissa_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Table 4 (`m = 2`, ordinate)**: `0.12837 < j_0(x_{0,2}) < 0.12838` (paper: `0.128375`). -/
theorem sphericalBesselJ_zero_at_two_mem_Ioo :
    Real.sphericalBesselJ 0 (j0InfsupumAbscissa 2) ∈
      Ioo (12837 / 100000 : ℝ) (12838 / 100000 : ℝ) := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d20; have ht := j0InfsupumAbscissa_two_tight
  have hx2_pos : 0 < j0InfsupumAbscissa 2 := lt_trans (by norm_num) ht.1
  have hd : deriv (Real.sphericalBesselJ 0) (j0InfsupumAbscissa 2) = 0 := by
    have hj2 : j0InfsupumAbscissa 2 = Real.sphericalBesselJZero 1 2 := by
      rw [j0InfsupumAbscissa_of_nonneg (by norm_num)]; rfl
    rw [Real.deriv_sphericalBesselJ 0 hx2_pos.ne', Nat.cast_zero, zero_div, zero_mul, zero_sub,
      hj2, Real.sphericalBesselJ_sphericalBesselJZero 1 (by omega), neg_zero]
  rw [sphericalBesselJ_zero_eq_cos_of_deriv_eq_zero hx2_pos.ne' hd]
  have hcos : Real.cos (j0InfsupumAbscissa 2) =
      Real.sin (5 * Real.pi / 2 - j0InfsupumAbscissa 2) := by
    have hx : j0InfsupumAbscissa 2 =
        (Real.pi / 2 - (5 * Real.pi / 2 - j0InfsupumAbscissa 2)) + 2 * Real.pi := by ring
    conv_lhs => rw [hx, Real.cos_add_two_pi, Real.cos_pi_div_two_sub]
  rw [hcos]
  exact sin_mem_Ioo_of_bounds (u := 5 * Real.pi / 2 - j0InfsupumAbscissa 2)
    (u0 := 12872963 / 10 ^ 8) (u1 := 12873064 / 10 ^ 8) (l := 12837 / 100000)
    (r := 12838 / 100000) (by norm_num) (by norm_num) (by linarith [ht.2]) (by linarith [ht.1])
    (by norm_num) (by norm_num)

/-- **Table 4 (`m = -2`, ordinate)**: `0.12837 < j_0(x_{0,-2}) < 0.12838`. -/
theorem sphericalBesselJ_zero_at_neg_two_mem_Ioo :
    Real.sphericalBesselJ 0 (j0InfsupumAbscissa (-2)) ∈
      Ioo (12837 / 100000 : ℝ) (12838 / 100000 : ℝ) := by
  rw [j0InfsupumAbscissa_neg, sphericalBesselJ_neg, pow_zero, one_mul]
  exact sphericalBesselJ_zero_at_two_mem_Ioo

/-! ### Analytic numerator and isolated critical points for general `j_n` -/

/-- Entire real-analytic numerator `jNumFun n x = (Complex.hankelPolyFactor n x).re`. -/
def jNumFun (n : ℕ) (x : ℝ) : ℝ := (Complex.hankelPolyFactor n (x : ℂ)).re

/-- Definitional unfolding of `jNumFun`. -/
theorem jNumFun_def (n : ℕ) (x : ℝ) :
    jNumFun n x = (Complex.hankelPolyFactor n (x : ℂ)).re := by unfold jNumFun; rfl

/-- Multiplication identity for `jNumFun`: for `x ≠ 0`,
`jNumFun n x = x ^ (n + 1) * Real.sphericalBesselJ n x`. -/
theorem jNumFun_eq_pow_mul (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    jNumFun n x = x ^ (n + 1) * Real.sphericalBesselJ n x := by
  have h := congr_arg Complex.re
    (Complex.mul_pow_sphericalHankel1_eq_hankelPolyFactor n (Complex.ofReal_ne_zero.mpr hx))
  rw [← jNumFun_def] at h
  have hpow : (x : ℂ) ^ (n + 1) = (((x ^ (n + 1) : ℝ)) : ℂ) := by push_cast; rfl
  have hre : (Complex.sphericalHankel1 n (x : ℂ)).re = Real.sphericalBesselJ n x := by
    rw [Complex.sphericalHankel1_def, Complex.add_re, ← Real.ofReal_sphericalBesselJ,
      Complex.ofReal_re, Complex.I_mul_re, Complex.sphericalBesselY_ofReal_im_eq_zero,
      neg_zero, add_zero]
  rw [hpow, Complex.re_ofReal_mul, hre] at h; exact h.symm

private lemma analyticOnNhd_hankelPolyFactor (n : ℕ) :
    AnalyticOnNhd ℂ (Complex.hankelPolyFactor n) univ := by
  have heq : Complex.hankelPolyFactor n = fun z : ℂ ↦
      (-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * z) *
        ∑ m ∈ Finset.range (n + 1),
          ((Complex.hankelCoeff n m : ℂ) / (2 : ℂ) ^ m) * Complex.I ^ m * z ^ (n - m) := by
    funext z; exact Complex.hankelPolyFactor_def n z
  rw [heq]
  refine (analyticOnNhd_const.mul (analyticOnNhd_cexp.comp
    (analyticOnNhd_const.mul (analyticOnNhd_id (𝕜 := ℂ) (E := ℂ))) (mapsTo_univ _ _))).mul ?_
  exact Finset.analyticOnNhd_fun_sum _ fun m _ ↦
    (analyticOnNhd_const (𝕜 := ℂ)).mul ((analyticOnNhd_id (𝕜 := ℂ) (E := ℂ)).pow (n - m))

/-- `jNumFun n` is real-analytic on all of `ℝ` (hence on every subset `s : Set ℝ`). -/
theorem analyticOnNhd_jNumFun (n : ℕ) (s : Set ℝ) : AnalyticOnNhd ℝ (jNumFun n) s := by
  have heq : jNumFun n = fun x : ℝ ↦ (Complex.hankelPolyFactor n (x : ℂ)).re := by
    funext x; exact jNumFun_def n x
  rw [heq]; exact ((analyticOnNhd_hankelPolyFactor n).mono (subset_univ _)).re_ofReal

/-- Analytic derivative numerator `n * jNumFun n x - jNumFun (n + 1) x`. -/
def jDerivNumFun (n : ℕ) (x : ℝ) : ℝ := (n : ℝ) * jNumFun n x - jNumFun (n + 1) x

/-- Definitional unfolding of `jDerivNumFun`. -/
theorem jDerivNumFun_def (n : ℕ) (x : ℝ) :
    jDerivNumFun n x = (n : ℝ) * jNumFun n x - jNumFun (n + 1) x := by unfold jDerivNumFun; rfl

/-- Multiplication identity: for `x ≠ 0`,
`jDerivNumFun n x = x ^ (n + 2) * deriv (Real.sphericalBesselJ n) x`. -/
theorem jDerivNumFun_eq_pow_mul_deriv (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    jDerivNumFun n x = x ^ (n + 2) * deriv (Real.sphericalBesselJ n) x := by
  rw [jDerivNumFun_def, jNumFun_eq_pow_mul n hx, jNumFun_eq_pow_mul (n + 1) hx,
    Real.deriv_sphericalBesselJ n hx, show x ^ (n + 2) = x ^ (n + 1) * x by ring]
  field_simp [hx]

/-- `jDerivNumFun n` is real-analytic on all of `ℝ` (hence on every subset `s : Set ℝ`). -/
theorem analyticOnNhd_jDerivNumFun (n : ℕ) (s : Set ℝ) : AnalyticOnNhd ℝ (jDerivNumFun n) s := by
  have heq : jDerivNumFun n = fun x : ℝ ↦ (n : ℝ) * jNumFun n x - jNumFun (n + 1) x := by
    funext x; exact jDerivNumFun_def n x
  rw [heq]
  exact (analyticOnNhd_const.mul (analyticOnNhd_jNumFun n s)).sub (analyticOnNhd_jNumFun (n + 1) s)

/-- Non-vanishing of `jDerivNumFun n` at `Real.sphericalBesselJZero n 1`. -/
theorem jDerivNumFun_sphericalBesselJZero_ne_zero (n : ℕ) :
    jDerivNumFun n (Real.sphericalBesselJZero n 1) ≠ 0 := by
  set z : ℝ := Real.sphericalBesselJZero n 1
  have hz_pos : 0 < z := Real.sphericalBesselJZero_pos n le_rfl
  have hj0 : Real.sphericalBesselJ n z = 0 := Real.sphericalBesselJ_sphericalBesselJZero n le_rfl
  have hj1 := Real.sphericalBesselJ_succ_ne_zero_of_eq_zero n hz_pos hj0
  rw [jDerivNumFun_eq_pow_mul_deriv n hz_pos.ne', Real.deriv_sphericalBesselJ n hz_pos.ne', hj0,
    mul_zero, zero_sub]
  exact mul_ne_zero (pow_ne_zero (n + 2) hz_pos.ne') (neg_ne_zero.mpr hj1)

/-- Finiteness of the zero set of `jDerivNumFun n` on every compact interval `[a, b]`. -/
theorem finite_jDerivNumFun_eq_zero_Icc (n : ℕ) (a b : ℝ) :
    (Icc a b ∩ {x : ℝ | jDerivNumFun n x = 0}).Finite := by
  by_contra hinf
  obtain ⟨x, _, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc inter_subset_left
  have hfreq : ∃ᶠ y in 𝓝[≠] x, jDerivNumFun n y = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hy ↦ hy.2
  have heq := (analyticOnNhd_jDerivNumFun n univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ x) hfreq
  exact jDerivNumFun_sphericalBesselJZero_ne_zero n (heq (mem_univ _))

private lemma sphericalBesselJ_pos_and_ratio_lt_of_le_sqrt_mul_succ {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx0 : 0 < x) (hx : x ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))) :
    0 < Real.sphericalBesselJ n x ∧
      Real.sphericalBesselJ (n + 1) x < ((n : ℝ) / x) * Real.sphericalBesselJ n x := by
  set ν : ℝ := (n : ℝ) + 1 / 2; have hν_pos : 0 < ν := by dsimp [ν]; positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : x ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := (Real.le_sqrt' hx0).mp hx
  have hle_add : x ≤ ν + 1 := (sq_lt_sq₀ hx0.le (by positivity)).mp (by dsimp [ν]; nlinarith) |>.le
  obtain ⟨hJ_pos, hJ_ratio⟩ := Real.besselJ_pos_and_ratio_lt_of_le_add_one hν_pos hx0 hle_add
  have hj_pos : 0 < Real.sphericalBesselJ n x := by
    rw [Real.sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half n hx0]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hJ_pos
  have hj_ratio : Real.sphericalBesselJ (n + 1) x <
      x / (ν + 1 + Real.sqrt ((ν + 1) ^ 2 - x ^ 2)) * Real.sphericalBesselJ n x := by
    rw [← div_lt_iff₀ hj_pos, Real.sphericalBesselJ_succ_div_eq_besselJ_div n hx0,
      div_lt_iff₀ hJ_pos]
    exact hJ_ratio
  have hcoef1 : x / (ν + 1 + Real.sqrt ((ν + 1) ^ 2 - x ^ 2)) ≤ x / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_left hx0.le (by positivity)
      (by have := Real.sqrt_nonneg ((ν + 1) ^ 2 - x ^ 2); dsimp [ν]; linarith)
  have hcoef2 : x / ((n : ℝ) + 1) ≤ (n : ℝ) / x := by
    rw [div_le_div_iff₀ (by positivity) hx0]; linarith [hsq]
  exact ⟨hj_pos, hj_ratio.trans_le
    (mul_le_mul_of_nonneg_right (hcoef1.trans hcoef2) hj_pos.le)⟩

/-- On `(0, 1]`, `Real.sphericalBesselJ (n + 1) x > 0` for every `n : ℕ`. -/
theorem sphericalBesselJ_succ_pos_of_mem_Ioc (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < Real.sphericalBesselJ (n + 1) x := by
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact (sphericalBesselJ_pos_and_ratio_lt_of_le_sqrt_mul_succ (Nat.succ_pos n) hx.1
    (hx.2.trans (Real.le_sqrt_of_sq_le (by nlinarith)))).1

/-- On `(0, 1]`, `deriv (Real.sphericalBesselJ (n + 1)) x > 0` for every `n : ℕ`. -/
theorem deriv_sphericalBesselJ_succ_pos_of_mem_Ioc (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < deriv (Real.sphericalBesselJ (n + 1)) x := by
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hratio := (sphericalBesselJ_pos_and_ratio_lt_of_le_sqrt_mul_succ (Nat.succ_pos n) hx.1
    (hx.2.trans (Real.le_sqrt_of_sq_le (by nlinarith)))).2
  rw [Real.deriv_sphericalBesselJ (n + 1) hx.1.ne']; push_cast at hratio ⊢; linarith

private lemma deriv_sphericalBesselJ_succ_pos_of_le_sqrt_mul_succ {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx0 : 0 < x) (hx : x ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))) :
    0 < deriv (Real.sphericalBesselJ n) x := by
  have hratio := (sphericalBesselJ_pos_and_ratio_lt_of_le_sqrt_mul_succ hn hx0 hx).2
  rw [Real.deriv_sphericalBesselJ n hx0.ne']; linarith
private lemma hasDerivAt_deriv_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (Real.sphericalBesselJ n))
      ((-(n : ℝ) / x ^ 2) * Real.sphericalBesselJ n x +
        (n : ℝ) / x * deriv (Real.sphericalBesselJ n) x -
        (Real.sphericalBesselJ n x - ((n : ℝ) + 2) / x * Real.sphericalBesselJ (n + 1) x)) x := by
  have hev : deriv (Real.sphericalBesselJ n) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (n : ℝ) * y⁻¹ * Real.sphericalBesselJ n y - Real.sphericalBesselJ (n + 1) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [Real.deriv_sphericalBesselJ n hy, div_eq_mul_inv]
  have h1 := ((hasDerivAt_inv hx).const_mul (n : ℝ)).mul (Real.hasDerivAt_sphericalBesselJ n hx)
  refine ((h1.sub (Real.hasDerivAt_sphericalBesselJ_succ n hx)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [Real.deriv_sphericalBesselJ n hx]; field_simp [hx]
private lemma isLocalMax_or_isLocalMin_of_deriv_eq_zero (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hd : deriv (Real.sphericalBesselJ n) x = 0) :
    IsLocalMax (Real.sphericalBesselJ n) x ∨ IsLocalMin (Real.sphericalBesselJ n) x := by
  have hmul : (n : ℝ) * ((n : ℝ) + 1) < x ^ 2 := by
    rcases n with _ | m
    · simp only [Nat.cast_zero, zero_mul]; positivity
    · by_contra! hle
      exact (deriv_sphericalBesselJ_succ_pos_of_le_sqrt_mul_succ (Nat.succ_pos m) hx
        (Real.le_sqrt_of_sq_le hle)).ne' hd
  have hj_ne : Real.sphericalBesselJ n x ≠ 0 := fun h0 ↦ by
    have h1 := Real.sphericalBesselJ_succ_ne_zero_of_eq_zero n hx h0
    rw [Real.deriv_sphericalBesselJ n hx.ne', h0, mul_zero, zero_sub, neg_eq_zero] at hd
    exact h1 hd
  have hj1_eq : Real.sphericalBesselJ (n + 1) x = (n : ℝ) / x * Real.sphericalBesselJ n x := by
    have h := Real.deriv_sphericalBesselJ n hx.ne'; linarith
  have hd2_val : deriv (deriv (Real.sphericalBesselJ n)) x =
      (((n : ℝ) * ((n : ℝ) + 1) - x ^ 2) / x ^ 2) * Real.sphericalBesselJ n x := by
    rw [(hasDerivAt_deriv_sphericalBesselJ n hx.ne').deriv, hd, mul_zero, hj1_eq]
    field_simp [hx.ne']; ring
  have hd2_ne : deriv (deriv (Real.sphericalBesselJ n)) x ≠ 0 := by
    rw [hd2_val]
    exact mul_ne_zero (div_neg_of_neg_of_pos (sub_neg.mpr hmul) (sq_pos_of_pos hx)).ne hj_ne
  rcases lt_or_gt_of_ne hd2_ne with hneg | hpos
  · exact Or.inl (isLocalMax_of_deriv_deriv_neg hneg hd
      (Real.continuous_sphericalBesselJ n).continuousAt)
  · exact Or.inr (isLocalMin_of_deriv_deriv_pos hpos hd
      (Real.continuous_sphericalBesselJ n).continuousAt)

/-! ### Positive local extrema `jnPosExtremaSet` and enumeration `jnExtremaPos` -/

/-- Set of positive local extrema (local maxima or local minima) of `Real.sphericalBesselJ n`. -/
def jnPosExtremaSet (n : ℕ) : Set ℝ :=
  {x : ℝ | 0 < x ∧
    (IsLocalMax (Real.sphericalBesselJ n) x ∨ IsLocalMin (Real.sphericalBesselJ n) x)}

/-- Definitional unfolding of `jnPosExtremaSet`. -/
theorem jnPosExtremaSet_def (n : ℕ) :
    jnPosExtremaSet n = {x : ℝ | 0 < x ∧
      (IsLocalMax (Real.sphericalBesselJ n) x ∨ IsLocalMin (Real.sphericalBesselJ n) x)} := by
  unfold jnPosExtremaSet; rfl

/-- Characterization of positive local extrema of `j_n` as positive critical points. -/
theorem mem_jnPosExtremaSet_iff_deriv_eq_zero (n : ℕ) {x : ℝ} :
    x ∈ jnPosExtremaSet n ↔ 0 < x ∧ deriv (Real.sphericalBesselJ n) x = 0 := by
  rw [jnPosExtremaSet_def]
  exact ⟨fun ⟨hx, hex⟩ ↦ ⟨hx, hex.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero⟩,
    fun ⟨hx, hd⟩ ↦ ⟨hx, isLocalMax_or_isLocalMin_of_deriv_eq_zero n hx hd⟩⟩

/-- Every positive local extremum of `j_n` satisfies `1 < x`. -/
theorem one_lt_of_mem_jnPosExtremaSet (n : ℕ) {x : ℝ} (hx : x ∈ jnPosExtremaSet n) : 1 < x := by
  obtain ⟨hx_pos, hd⟩ := (mem_jnPosExtremaSet_iff_deriv_eq_zero n).mp hx
  by_contra! hle
  rcases n with _ | m
  · have h1 := sphericalBesselJ_one_pos_of_mem_Ioc
      ⟨hx_pos, hle.trans (by linarith [Real.pi_gt_three])⟩
    rw [Real.deriv_sphericalBesselJ 0 hx_pos.ne', Nat.cast_zero, zero_div, zero_mul, zero_sub,
      neg_eq_zero] at hd
    exact h1.ne' hd
  · exact (deriv_sphericalBesselJ_succ_pos_of_mem_Ioc m ⟨hx_pos, hle⟩).ne' hd

/-- For every `R : ℝ`, `jnPosExtremaSet n ∩ Iic R` is finite. -/
theorem finite_jnPosExtremaSet_Iic (n : ℕ) (R : ℝ) : (jnPosExtremaSet n ∩ Iic R).Finite := by
  refine (finite_jDerivNumFun_eq_zero_Icc n 1 R).subset fun x ⟨hx, hxR⟩ ↦ ?_
  have h1 := one_lt_of_mem_jnPosExtremaSet n hx
  have ⟨hx_pos, hd⟩ := (mem_jnPosExtremaSet_iff_deriv_eq_zero n).mp hx
  refine ⟨⟨h1.le, hxR⟩, ?_⟩
  change jDerivNumFun n x = 0
  rw [jDerivNumFun_eq_pow_mul_deriv n hx_pos.ne', hd, mul_zero]

/-- Unboundedness of positive local extrema: for every `R : ℝ`, there exists
`x ∈ jnPosExtremaSet n` with `R < x`. -/
theorem exists_mem_jnPosExtremaSet_gt (n : ℕ) (R : ℝ) :
    ∃ x ∈ jnPosExtremaSet n, R < x := by
  obtain ⟨m, hm⟩ := Filter.tendsto_atTop_atTop.mp (Real.tendsto_sphericalBesselJZero_atTop n)
    (max R 0 + 1)
  let k : ℕ := max m 1; have hk1 : 1 ≤ k := le_max_right m 1
  have hRa : R < Real.sphericalBesselJZero n k := by
    have := hm k (le_max_left m 1); linarith [le_max_left R 0]
  set a := Real.sphericalBesselJZero n k; set b := Real.sphericalBesselJZero n (k + 1)
  have ha_pos := Real.sphericalBesselJZero_pos n hk1
  have hab := Real.strictMono_sphericalBesselJZero n (Nat.lt_succ_self k)
  have ha0 := Real.sphericalBesselJ_sphericalBesselJZero n hk1
  have hb0 := Real.sphericalBesselJ_sphericalBesselJZero n (m := k + 1) (by omega)
  have hne : ∀ t ∈ Ioo a b, Real.sphericalBesselJ n t ≠ 0 := fun t ht h0 ↦ by
    obtain ⟨j, _, hj⟩ :=
      (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero n (ha_pos.trans ht.1)).mp h0
    have h1 := (Real.strictMono_sphericalBesselJZero n).lt_iff_lt.mp (hj ▸ ht.1)
    have h2 := (Real.strictMono_sphericalBesselJZero n).lt_iff_lt.mp (hj ▸ ht.2)
    omega
  set c := (a + b) / 2; have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hcont : ContinuousOn (Real.sphericalBesselJ n) (Icc a b) :=
    (Real.continuous_sphericalBesselJ n).continuousOn
  have hne_ab : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  rcases lt_or_gt_of_ne (hne c hc) with hc_neg | hc_pos
  · obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_ab hcont
    have hx₀_lt := (hmin (Ioo_subset_Icc_self hc)).trans_lt hc_neg
    have hIoo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀.1 (by rintro rfl; linarith [ha0]),
      lt_of_le_of_ne hx₀.2 (by rintro rfl; linarith [hb0])⟩
    exact ⟨x₀, ⟨ha_pos.trans hIoo.1, Or.inr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hIoo)
      fun _ hy ↦ hmin (Ioo_subset_Icc_self hy))⟩, hRa.trans hIoo.1⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne_ab hcont
    have hx₀_gt := hc_pos.trans_le (hmax (Ioo_subset_Icc_self hc))
    have hIoo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀.1 (by rintro rfl; linarith [ha0]),
      lt_of_le_of_ne hx₀.2 (by rintro rfl; linarith [hb0])⟩
    exact ⟨x₀, ⟨ha_pos.trans hIoo.1, Or.inl (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hIoo)
      fun _ hy ↦ hmax (Ioo_subset_Icc_self hy))⟩, hRa.trans hIoo.1⟩

/-- Strictly increasing enumeration `jnExtremaPos n : ℕ → ℝ` via `sInf`. -/
def jnExtremaPos (n k : ℕ) : ℝ :=
  Nat.rec (sInf (jnPosExtremaSet n)) (fun _ prev ↦ sInf {x ∈ jnPosExtremaSet n | prev < x}) k

/-- Definitional unfolding of `jnExtremaPos`. -/
theorem jnExtremaPos_def (n k : ℕ) :
    jnExtremaPos n k = Nat.rec (sInf (jnPosExtremaSet n))
      (fun _ prev ↦ sInf {x ∈ jnPosExtremaSet n | prev < x}) k := by unfold jnExtremaPos; rfl

/-- Base case `k = 0`: `jnExtremaPos n 0 = sInf (jnPosExtremaSet n)`. -/
theorem jnExtremaPos_zero (n : ℕ) : jnExtremaPos n 0 = sInf (jnPosExtremaSet n) := by
  unfold jnExtremaPos; rfl

/-- Inductive step `k + 1`:
`jnExtremaPos n (k + 1) = sInf {x ∈ jnPosExtremaSet n | jnExtremaPos n k < x}`. -/
theorem jnExtremaPos_succ (n k : ℕ) :
    jnExtremaPos n (k + 1) = sInf {x ∈ jnPosExtremaSet n | jnExtremaPos n k < x} := by
  unfold jnExtremaPos; rfl

private lemma sInf_mem_and_le_of_tail (n : ℕ) (a : ℝ) :
    sInf {x ∈ jnPosExtremaSet n | a < x} ∈ {x ∈ jnPosExtremaSet n | a < x} ∧
      ∀ x ∈ {x ∈ jnPosExtremaSet n | a < x}, sInf {x ∈ jnPosExtremaSet n | a < x} ≤ x := by
  let T := {x ∈ jnPosExtremaSet n | a < x}
  obtain ⟨R, hRS, hRa⟩ := exists_mem_jnPosExtremaSet_gt n a
  have hRT : R ∈ T := ⟨hRS, hRa⟩
  have hF : (T ∩ Iic R).Finite := (finite_jnPosExtremaSet_Iic n R).subset fun _ ⟨hx, h⟩ ↦ ⟨hx.1, h⟩
  have hne : hF.toFinset.Nonempty := ⟨R, hF.mem_toFinset.mpr ⟨hRT, le_rfl⟩⟩
  set m := hF.toFinset.min' hne
  have hm_F : m ∈ T ∩ Iic R := hF.mem_toFinset.mp (Finset.min'_mem hF.toFinset hne)
  have hm_le : ∀ x ∈ T, m ≤ x := fun x hxT ↦ by
    rcases le_or_gt x R with hxR | hxR
    · exact Finset.min'_le hF.toFinset x (hF.mem_toFinset.mpr ⟨hxT, hxR⟩)
    · exact hm_F.2.trans hxR.le
  have hm_eq : sInf T = m :=
    le_antisymm (csInf_le ⟨a, fun _ (hx : _ ∈ T) ↦ hx.2.le⟩ hm_F.1) (le_csInf ⟨R, hRT⟩ hm_le)
  exact ⟨hm_eq ▸ hm_F.1, fun x hx ↦ hm_eq ▸ hm_le x hx⟩

private lemma jnExtremaPos_zero_spec (n : ℕ) :
    jnExtremaPos n 0 ∈ jnPosExtremaSet n ∧ ∀ x ∈ jnPosExtremaSet n, jnExtremaPos n 0 ≤ x := by
  have hT : {x ∈ jnPosExtremaSet n | (0 : ℝ) < x} = jnPosExtremaSet n :=
    Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h,
      zero_lt_one.trans (one_lt_of_mem_jnPosExtremaSet n h)⟩⟩
  have h := sInf_mem_and_le_of_tail n 0; rwa [hT, ← jnExtremaPos_zero n] at h

/-- Every `jnExtremaPos n k` is a positive local extremum of `Real.sphericalBesselJ n`. -/
theorem jnExtremaPos_mem (n k : ℕ) : jnExtremaPos n k ∈ jnPosExtremaSet n := by
  rcases k with _ | k
  · exact (jnExtremaPos_zero_spec n).1
  · rw [jnExtremaPos_succ]; exact (sInf_mem_and_le_of_tail n (jnExtremaPos n k)).1.1

/-- Every `jnExtremaPos n k` is strictly positive (in fact `> 1`). -/
theorem jnExtremaPos_pos (n k : ℕ) : 0 < jnExtremaPos n k :=
  lt_trans zero_lt_one (one_lt_of_mem_jnPosExtremaSet n (jnExtremaPos_mem n k))

/-- `jnExtremaPos n` is strictly increasing on `ℕ`. -/
theorem strictMono_jnExtremaPos (n : ℕ) : StrictMono (jnExtremaPos n) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [jnExtremaPos_succ]; exact (sInf_mem_and_le_of_tail n (jnExtremaPos n k)).1.2

/-- `jnExtremaPos n k → +∞` as `k → +∞`. -/
theorem tendsto_jnExtremaPos_atTop (n : ℕ) : Tendsto (jnExtremaPos n) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  have hfin := finite_jnPosExtremaSet_Iic n B
  refine ⟨hfin.toFinset.card, fun k hk ↦ ?_⟩
  by_contra! hlt
  have hsub : ∀ j ∈ Finset.range (hfin.toFinset.card + 1), jnExtremaPos n j ∈ hfin.toFinset :=
    fun j hj ↦ by
      have hj_le : j ≤ k := by have := Finset.mem_range.mp hj; omega
      exact hfin.mem_toFinset.mpr
        ⟨jnExtremaPos_mem n j, ((strictMono_jnExtremaPos n).monotone hj_le).trans hlt.le⟩
  have hcard := Finset.card_le_card_of_injOn (jnExtremaPos n) hsub
    (strictMono_jnExtremaPos n).injective.injOn
  rw [Finset.card_range] at hcard; omega

/-- Exhaustive enumeration: `x ∈ jnPosExtremaSet n ↔ ∃ k : ℕ, x = jnExtremaPos n k`. -/
theorem mem_jnPosExtremaSet_iff (n : ℕ) {x : ℝ} :
    x ∈ jnPosExtremaSet n ↔ ∃ k : ℕ, x = jnExtremaPos n k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ jnExtremaPos_mem n k⟩
  classical
  have hex : ∃ k : ℕ, x ≤ jnExtremaPos n k :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_jnExtremaPos_atTop n) x).imp fun k hk ↦ hk k le_rfl
  rcases hk_eq : Nat.find hex with _ | m
  · exact ⟨0, le_antisymm (hk_eq ▸ Nat.find_spec hex) ((jnExtremaPos_zero_spec n).2 x hx)⟩
  · have hm_lt : jnExtremaPos n m < x := by
      have hnot := Nat.find_min hex (show m < Nat.find hex by rw [hk_eq]; omega)
      push Not at hnot; exact hnot
    have hmin := (sInf_mem_and_le_of_tail n (jnExtremaPos n m)).2 x ⟨hx, hm_lt⟩
    rw [← jnExtremaPos_succ n m] at hmin
    exact ⟨m + 1, le_antisymm (hk_eq ▸ Nat.find_spec hex) hmin⟩

/-- For `n = 0`, `jnExtremaPos 0 k = Real.sphericalBesselJZero 1 (k + 1)`. -/
theorem jnExtremaPos_zero_order (k : ℕ) :
    jnExtremaPos 0 k = Real.sphericalBesselJZero 1 (k + 1) := by
  have hchar : ∀ {x : ℝ}, x ∈ jnPosExtremaSet 0 ↔
      ∃ m : ℕ, x = Real.sphericalBesselJZero 1 (m + 1) := fun {x} ↦ by
    rw [mem_jnPosExtremaSet_iff_deriv_eq_zero]
    refine ⟨fun ⟨hx, hd⟩ ↦ ?_,
      fun ⟨m, hxm⟩ ↦ hxm ▸ ⟨Real.sphericalBesselJZero_pos 1 (Nat.succ_pos m), ?_⟩⟩
    · rw [Real.deriv_sphericalBesselJ 0 hx.ne', Nat.cast_zero, zero_div, zero_mul, zero_sub,
        neg_eq_zero] at hd
      obtain ⟨m, hm1, hxm⟩ :=
        (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero 1 hx).mp hd
      exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm1]⟩
    · rw [Real.deriv_sphericalBesselJ 0 (Real.sphericalBesselJZero_pos 1 (Nat.succ_pos m)).ne',
        Nat.cast_zero, zero_div, zero_mul, zero_sub,
        Real.sphericalBesselJ_sphericalBesselJZero 1 (Nat.succ_pos m), neg_zero]
  induction k with
  | zero =>
      obtain ⟨m, hm⟩ := hchar.mp (jnExtremaPos_mem 0 0)
      exact le_antisymm ((jnExtremaPos_zero_spec 0).2 _ (hchar.mpr ⟨0, rfl⟩))
        (hm ▸ (Real.strictMono_sphericalBesselJZero 1).monotone (Nat.succ_le_succ (Nat.zero_le m)))
  | succ k ih =>
      obtain ⟨m, hm⟩ := hchar.mp (jnExtremaPos_mem 0 (k + 1))
      have hlt := strictMono_jnExtremaPos 0 (Nat.lt_succ_self k); rw [ih, hm] at hlt
      have h1 : Real.sphericalBesselJZero 1 (k + 2) ≤ jnExtremaPos 0 (k + 1) :=
        hm ▸ (Real.strictMono_sphericalBesselJZero 1).monotone
          ((Real.strictMono_sphericalBesselJZero 1).lt_iff_lt.mp hlt)
      have h2 := (sInf_mem_and_le_of_tail 0 (jnExtremaPos 0 k)).2
        (Real.sphericalBesselJZero 1 (k + 2))
        ⟨hchar.mpr ⟨k + 1, rfl⟩, ih ▸ Real.strictMono_sphericalBesselJZero 1 (Nat.lt_succ_self _)⟩
      rw [← jnExtremaPos_succ 0 k] at h2; exact le_antisymm h2 h1

/-! ### Signed infsupum abscissas `jnInfsupumAbscissa` and canonical branches `jnBranchInterval` -/

/-- **Signed infsupum abscissas** `x_{n, m}` (`m : ℤ`) following Stoutemyer's numbering rule. -/
def jnInfsupumAbscissa (n : ℕ) (m : ℤ) : ℝ :=
  if Even n then
    if m = 0 then 0
    else if 0 < m then jnExtremaPos n (m.toNat - 1) else -jnExtremaPos n ((-m).toNat - 1)
  else
    if 0 < m then jnExtremaPos n (m.toNat - 1) else -jnExtremaPos n (-m).toNat

/-- Definitional unfolding of `jnInfsupumAbscissa`. -/
theorem jnInfsupumAbscissa_def (n : ℕ) (m : ℤ) :
    jnInfsupumAbscissa n m =
      if Even n then
        if m = 0 then 0
        else if 0 < m then jnExtremaPos n (m.toNat - 1) else -jnExtremaPos n ((-m).toNat - 1)
      else
        if 0 < m then jnExtremaPos n (m.toNat - 1) else -jnExtremaPos n (-m).toNat := by
  unfold jnInfsupumAbscissa; rfl

/-- For even `n`, `jnInfsupumAbscissa n 0 = 0`. -/
theorem jnInfsupumAbscissa_zero_of_even {n : ℕ} (hn : Even n) :
    jnInfsupumAbscissa n 0 = 0 := by simp [jnInfsupumAbscissa_def, hn]

/-- For every `n : ℕ`, `jnInfsupumAbscissa n 1 = jnExtremaPos n 0`. -/
theorem jnInfsupumAbscissa_one (n : ℕ) :
    jnInfsupumAbscissa n 1 = jnExtremaPos n 0 := by
  rw [jnInfsupumAbscissa_def]
  simp only [one_ne_zero, ↓reduceIte, Int.reduceLT, Int.toNat_one, Nat.sub_self, ite_self]

private lemma jnInfsupumAbscissa_of_pos (n : ℕ) {m : ℤ} (hm : 0 < m) :
    jnInfsupumAbscissa n m = jnExtremaPos n (m.toNat - 1) := by
  rw [jnInfsupumAbscissa_def]; split_ifs <;> first | rfl | omega
private lemma jnInfsupumAbscissa_even_of_neg {n : ℕ} (hn : Even n) {m : ℤ} (hm : m < 0) :
    jnInfsupumAbscissa n m = -jnExtremaPos n ((-m).toNat - 1) := by
  rw [jnInfsupumAbscissa_def]; simp only [hn, ↓reduceIte]; split_ifs <;> first | rfl | omega
private lemma jnInfsupumAbscissa_odd_of_nonpos {n : ℕ} (hn : ¬ Even n) {m : ℤ} (hm : m ≤ 0) :
    jnInfsupumAbscissa n m = -jnExtremaPos n (-m).toNat := by
  rw [jnInfsupumAbscissa_def]; simp only [hn, ↓reduceIte]; rw [ite_eq_right_iff]; intro; omega

/-- For even `n`, odd symmetry `x_{n,-m} = -x_{n,m}`. -/
theorem jnInfsupumAbscissa_neg_of_even {n : ℕ} (hn : Even n) (m : ℤ) :
    jnInfsupumAbscissa n (-m) = -jnInfsupumAbscissa n m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [jnInfsupumAbscissa_of_pos n (by omega), jnInfsupumAbscissa_even_of_neg hn hm, neg_neg]
  · simp [jnInfsupumAbscissa_zero_of_even hn]
  · rw [jnInfsupumAbscissa_even_of_neg hn (by omega), jnInfsupumAbscissa_of_pos n hm, neg_neg]

/-- The sequence `m ↦ jnInfsupumAbscissa n m` is strictly increasing on `ℤ` for every `n : ℕ`. -/
theorem strictMono_jnInfsupumAbscissa (n : ℕ) : StrictMono (jnInfsupumAbscissa n) := by
  intro a b hab
  by_cases hn : Even n
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · rw [jnInfsupumAbscissa_even_of_neg hn ha, jnInfsupumAbscissa_even_of_neg hn hb,
          neg_lt_neg_iff]
        exact strictMono_jnExtremaPos n (by omega)
      · rw [jnInfsupumAbscissa_even_of_neg hn ha, jnInfsupumAbscissa_zero_of_even hn]
        exact neg_lt_zero.mpr (jnExtremaPos_pos n _)
      · rw [jnInfsupumAbscissa_even_of_neg hn ha, jnInfsupumAbscissa_of_pos n hb]
        exact lt_trans (neg_lt_zero.mpr (jnExtremaPos_pos n _)) (jnExtremaPos_pos n _)
    · rw [jnInfsupumAbscissa_zero_of_even hn, jnInfsupumAbscissa_of_pos n hab]
      exact jnExtremaPos_pos n _
    · rw [jnInfsupumAbscissa_of_pos n ha, jnInfsupumAbscissa_of_pos n (ha.trans hab)]
      exact strictMono_jnExtremaPos n (by omega)
  · rcases le_or_gt a 0 with ha | ha
    · rcases le_or_gt b 0 with hb | hb
      · rw [jnInfsupumAbscissa_odd_of_nonpos hn ha, jnInfsupumAbscissa_odd_of_nonpos hn hb,
          neg_lt_neg_iff]
        exact strictMono_jnExtremaPos n (by omega)
      · rw [jnInfsupumAbscissa_odd_of_nonpos hn ha, jnInfsupumAbscissa_of_pos n hb]
        exact lt_trans (neg_lt_zero.mpr (jnExtremaPos_pos n _)) (jnExtremaPos_pos n _)
    · rw [jnInfsupumAbscissa_of_pos n ha, jnInfsupumAbscissa_of_pos n (ha.trans hab)]
      exact strictMono_jnExtremaPos n (by omega)

/-- Divergence `jnInfsupumAbscissa n m → +∞` as `m → +∞`. -/
theorem tendsto_jnInfsupumAbscissa_atTop (n : ℕ) : Tendsto (jnInfsupumAbscissa n) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_jnExtremaPos_atTop n) B
  refine ⟨((N + 1 : ℕ) : ℤ), fun m hm ↦ ?_⟩
  rw [jnInfsupumAbscissa_of_pos n (by omega)]; exact hN (m.toNat - 1) (by omega)

/-- Divergence `jnInfsupumAbscissa n m → -∞` as `m → -∞`. -/
theorem tendsto_jnInfsupumAbscissa_atBot (n : ℕ) : Tendsto (jnInfsupumAbscissa n) atBot atBot := by
  rw [tendsto_atBot_atBot]; intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_jnExtremaPos_atTop n) (-B)
  refine ⟨-((N + 1 : ℕ) : ℤ), fun m hm ↦ ?_⟩
  by_cases hn : Even n
  · rw [jnInfsupumAbscissa_even_of_neg hn (by omega)]; linarith [hN ((-m).toNat - 1) (by omega)]
  · rw [jnInfsupumAbscissa_odd_of_nonpos hn (by omega)]; linarith [hN (-m).toNat (by omega)]

/-- Agreement at `n = 0` with the Table 4 abscissas `j0InfsupumAbscissa`. -/
theorem jnInfsupumAbscissa_zero_order (m : ℤ) :
    jnInfsupumAbscissa 0 m = j0InfsupumAbscissa m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [jnInfsupumAbscissa_even_of_neg Even.zero hm, jnExtremaPos_zero_order,
      show (-m).toNat - 1 + 1 = (-m).toNat by omega, j0InfsupumAbscissa_of_neg hm]
  · rw [jnInfsupumAbscissa_zero_of_even Even.zero, j0InfsupumAbscissa_zero]
  · rw [jnInfsupumAbscissa_of_pos 0 hm, jnExtremaPos_zero_order,
      show m.toNat - 1 + 1 = m.toNat by omega, j0InfsupumAbscissa_of_nonneg hm.le]

/-- Canonical half-open branch interval `[x_{n, b-1}, x_{n, b})` for `Real.sphericalBesselJ n`. -/
def jnBranchInterval (n : ℕ) (b : ℤ) : Set ℝ :=
  Ico (jnInfsupumAbscissa n (b - 1)) (jnInfsupumAbscissa n b)

/-- Definitional unfolding of `jnBranchInterval`. -/
theorem jnBranchInterval_def (n : ℕ) (b : ℤ) :
    jnBranchInterval n b = Ico (jnInfsupumAbscissa n (b - 1)) (jnInfsupumAbscissa n b) := by
  unfold jnBranchInterval; rfl

/-- Agreement at `n = 0` with `j0BranchInterval`. -/
theorem jnBranchInterval_zero_order (b : ℤ) :
    jnBranchInterval 0 b = j0BranchInterval b := by
  rw [jnBranchInterval_def, j0BranchInterval_def, jnInfsupumAbscissa_zero_order,
    jnInfsupumAbscissa_zero_order]

/-- Distinct canonical branch intervals of `j_n` are pairwise disjoint. -/
theorem pairwise_disjoint_jnBranchInterval (n : ℕ) :
    ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (jnBranchInterval n b₁) (jnBranchInterval n b₂) := by
  intro b₁ b₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_lt_of_ge (((strictMono_jnInfsupumAbscissa n).monotone (by omega)).trans hx₂.1) hx₁.2
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_lt_of_ge (((strictMono_jnInfsupumAbscissa n).monotone (by omega)).trans hx₁.1) hx₂.2

/-- The canonical branch intervals `jnBranchInterval n b` (`b : ℤ`) partition all of `ℝ`. -/
theorem iUnion_jnBranchInterval (n : ℕ) : (⋃ b : ℤ, jnBranchInterval n b) = univ := by
  classical
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨L, hL⟩ := Filter.tendsto_atBot_atBot.mp (tendsto_jnInfsupumAbscissa_atBot n) x
  obtain ⟨U, hU⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_jnInfsupumAbscissa_atTop n) (x + 1)
  have hLU : L < U := (strictMono_jnInfsupumAbscissa n).lt_iff_lt.mp
    (by linarith [hL L le_rfl, hU U le_rfl])
  have hex : ∃ k : ℕ, x < jnInfsupumAbscissa n (L + (k : ℤ)) :=
    ⟨(U - L).toNat, by rw [show L + ((U - L).toNat : ℤ) = U by omega]; linarith [hU U le_rfl]⟩
  rcases hk_eq : Nat.find hex with _ | m
  · have hsp := Nat.find_spec hex; rw [hk_eq, Nat.cast_zero, add_zero] at hsp
    linarith [hL L le_rfl]
  · have hsp := Nat.find_spec hex; rw [hk_eq] at hsp
    have hmin := Nat.find_min hex (show m < Nat.find hex by rw [hk_eq]; omega)
    push Not at hmin
    refine ⟨L + ((m + 1 : ℕ) : ℤ), ?_⟩
    rw [jnBranchInterval_def, mem_Ico, show L + ((m + 1 : ℕ) : ℤ) - 1 = L + (m : ℤ) by omega]
    exact ⟨hmin, hsp⟩

private lemma pos_on_Ioo_of_continuousOn_of_pos_at {f : ℝ → ℝ} {a c m : ℝ}
    (hf : ContinuousOn f (Ioo a c)) (hne : ∀ x ∈ Ioo a c, f x ≠ 0)
    (hm : m ∈ Ioo a c) (hpos : 0 < f m) : ∀ x ∈ Ioo a c, 0 < f x := by
  intro x hx; refine lt_of_le_of_ne ?_ (hne x hx).symm; by_contra! hlt
  rcases le_total x m with hxm | hmx
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc hxm (hf.mono (Icc_subset_Ioo hx.1 hm.2)) ⟨hlt.le, hpos.le⟩
    exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hm.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc' hmx (hf.mono (Icc_subset_Ioo hm.1 hx.2)) ⟨hlt.le, hpos.le⟩
    exact hne z ⟨lt_of_lt_of_le hm.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
private lemma const_strict_sign_on_Ioo_of_continuousOn {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hf : ContinuousOn f (Ioo a c)) (hne : ∀ x ∈ Ioo a c, f x ≠ 0) :
    (∀ x ∈ Ioo a c, 0 < f x) ∨ (∀ x ∈ Ioo a c, f x < 0) := by
  set m := (a + c) / 2; have hm : m ∈ Ioo a c := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rcases lt_or_gt_of_ne (hne m hm) with hneg | hpos
  · exact Or.inr fun x hx ↦ neg_pos.mp (pos_on_Ioo_of_continuousOn_of_pos_at hf.neg
      (fun y hy ↦ neg_ne_zero.mpr (hne y hy)) hm (neg_pos.mpr hneg) x hx)
  · exact Or.inl (pos_on_Ioo_of_continuousOn_of_pos_at hf hne hm hpos)
private lemma deriv_sphericalBesselJ_continuousOn_Ioo {n : ℕ} {a c : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (deriv (Real.sphericalBesselJ n)) (Ioo a c) :=
  ((((continuousOn_const (s := Ioo a c)).div (continuousOn_id (s := Ioo a c))
      fun _ hx ↦ (ha.trans_lt hx.1).ne').mul
    (Real.continuous_sphericalBesselJ n).continuousOn).sub
    (Real.continuous_sphericalBesselJ (n + 1)).continuousOn).congr
    fun _ hx ↦ Real.deriv_sphericalBesselJ n (ha.trans_lt hx.1).ne'
private lemma strictMonoOn_or_anti_of_no_deriv_zero {n : ℕ} {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hno : ∀ x ∈ Ioo a c, deriv (Real.sphericalBesselJ n) x ≠ 0) :
    StrictMonoOn (Real.sphericalBesselJ n) (Icc a c) ∨
      StrictAntiOn (Real.sphericalBesselJ n) (Icc a c) := by
  rcases const_strict_sign_on_Ioo_of_continuousOn hac
      (deriv_sphericalBesselJ_continuousOn_Ioo ha) hno with hpos | hneg
  · exact Or.inl <| strictMonoOn_of_deriv_pos (convex_Icc a c)
      (Real.continuous_sphericalBesselJ n).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; exact hpos x hx
  · exact Or.inr <| strictAntiOn_of_deriv_neg (convex_Icc a c)
      (Real.continuous_sphericalBesselJ n).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; exact hneg x hx
private lemma no_deriv_zero_pos_first (n : ℕ) :
    ∀ x ∈ Ioo 0 (jnExtremaPos n 0), deriv (Real.sphericalBesselJ n) x ≠ 0 := fun x hx hd ↦ by
  have := (jnExtremaPos_zero_spec n).2 x ((mem_jnPosExtremaSet_iff_deriv_eq_zero n).mpr ⟨hx.1, hd⟩)
  linarith [hx.2]
private lemma strictMonoOn_or_anti_pos_first (n : ℕ) :
    StrictMonoOn (Real.sphericalBesselJ n) (Icc 0 (jnExtremaPos n 0)) ∨
      StrictAntiOn (Real.sphericalBesselJ n) (Icc 0 (jnExtremaPos n 0)) :=
  strictMonoOn_or_anti_of_no_deriv_zero le_rfl (jnExtremaPos_pos n 0) (no_deriv_zero_pos_first n)
private lemma strictMonoOn_or_anti_pos_gap (n k : ℕ) :
    StrictMonoOn (Real.sphericalBesselJ n) (Icc (jnExtremaPos n k) (jnExtremaPos n (k + 1))) ∨
      StrictAntiOn (Real.sphericalBesselJ n) (Icc (jnExtremaPos n k) (jnExtremaPos n (k + 1))) :=
  strictMonoOn_or_anti_of_no_deriv_zero (jnExtremaPos_pos n k).le
    (strictMono_jnExtremaPos n (Nat.lt_succ_self k)) fun x hx hd ↦ by
      have hmem := (mem_jnPosExtremaSet_iff_deriv_eq_zero n).mpr
        ⟨(jnExtremaPos_pos n k).trans hx.1, hd⟩
      have hmin := (sInf_mem_and_le_of_tail n (jnExtremaPos n k)).2 x ⟨hmem, hx.1⟩
      rw [← jnExtremaPos_succ n k] at hmin; linarith [hx.2]
private lemma strictMonoOn_or_anti_jn_neg_reflect {n : ℕ} {a c : ℝ}
    (h : StrictMonoOn (Real.sphericalBesselJ n) (Icc a c) ∨
      StrictAntiOn (Real.sphericalBesselJ n) (Icc a c)) :
    StrictMonoOn (Real.sphericalBesselJ n) (Icc (-c) (-a)) ∨
      StrictAntiOn (Real.sphericalBesselJ n) (Icc (-c) (-a)) := by
  rcases Nat.even_or_odd n with hn | hn
  · rcases h with hm | ha
    · exact Or.inr fun x hx y hy hxy ↦ by
        have hlt := hm ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
        rwa [sphericalBesselJ_neg, sphericalBesselJ_neg, hn.neg_one_pow, one_mul, one_mul] at hlt
    · exact Or.inl fun x hx y hy hxy ↦ by
        have hlt := ha ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
        rwa [sphericalBesselJ_neg, sphericalBesselJ_neg, hn.neg_one_pow, one_mul, one_mul] at hlt
  · rcases h with hm | ha
    · exact Or.inl fun x hx y hy hxy ↦ by
        have hlt := hm ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
        rw [sphericalBesselJ_neg, sphericalBesselJ_neg, hn.neg_one_pow, neg_one_mul,
          neg_one_mul] at hlt; linarith
    · exact Or.inr fun x hx y hy hxy ↦ by
        have hlt := ha ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
        rw [sphericalBesselJ_neg, sphericalBesselJ_neg, hn.neg_one_pow, neg_one_mul,
          neg_one_mul] at hlt; linarith
private lemma strictMonoOn_jn_odd_center {n : ℕ} (hn : Odd n) :
    StrictMonoOn (Real.sphericalBesselJ n) (Icc (-jnExtremaPos n 0) (jnExtremaPos n 0)) := by
  have h1_lt := one_lt_of_mem_jnPosExtremaSet n (jnExtremaPos_mem n 0)
  have h1_der : 0 < deriv (Real.sphericalBesselJ n) 1 := by
    rcases n with _ | m
    · exact absurd hn (by decide)
    · exact deriv_sphericalBesselJ_succ_pos_of_mem_Ioc m ⟨zero_lt_one, le_rfl⟩
  have hpos_der : ∀ x ∈ Ioo 0 (jnExtremaPos n 0), 0 < deriv (Real.sphericalBesselJ n) x := by
    rcases const_strict_sign_on_Ioo_of_continuousOn (jnExtremaPos_pos n 0)
        (deriv_sphericalBesselJ_continuousOn_Ioo le_rfl) (no_deriv_zero_pos_first n) with h | h
    · exact h
    · exact absurd (h 1 ⟨zero_lt_one, h1_lt⟩) h1_der.not_gt
  have hmono_pos : StrictMonoOn (Real.sphericalBesselJ n) (Icc 0 (jnExtremaPos n 0)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (Real.continuous_sphericalBesselJ n).continuousOn
      fun x hx ↦ by rw [interior_Icc] at hx; exact hpos_der x hx
  have hmono_neg : StrictMonoOn (Real.sphericalBesselJ n) (Icc (-jnExtremaPos n 0) 0) :=
    fun x hx y hy hxy ↦ by
      have hlt := hmono_pos ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
      rw [sphericalBesselJ_neg, sphericalBesselJ_neg, hn.neg_one_pow, neg_one_mul,
        neg_one_mul] at hlt; linarith
  intro x hx y hy hxy
  rcases le_or_gt x 0 with hx0 | hx0
  · rcases le_or_gt y 0 with hy0 | hy0
    · exact hmono_neg ⟨hx.1, hx0⟩ ⟨hy.1, hy0⟩ hxy
    · exact (hmono_neg.monotoneOn ⟨hx.1, hx0⟩ ⟨neg_nonpos.mpr (jnExtremaPos_pos n 0).le, le_rfl⟩
        hx0).trans_lt (hmono_pos ⟨le_rfl, (jnExtremaPos_pos n 0).le⟩ ⟨hy0.le, hy.2⟩ hy0)
  · exact hmono_pos ⟨hx0.le, hx.2⟩ ⟨(hx0.trans hxy).le, hy.2⟩ hxy
private lemma strictMonoOn_or_strictAntiOn_jn_Icc (n : ℕ) (b : ℤ) :
    StrictMonoOn (Real.sphericalBesselJ n)
        (Icc (jnInfsupumAbscissa n (b - 1)) (jnInfsupumAbscissa n b)) ∨
      StrictAntiOn (Real.sphericalBesselJ n)
        (Icc (jnInfsupumAbscissa n (b - 1)) (jnInfsupumAbscissa n b)) := by
  by_cases hn : Even n
  · rcases lt_trichotomy b 1 with hb | rfl | hb
    · rcases eq_or_lt_of_le (show b ≤ 0 by omega) with rfl | hb_neg
      · rw [zero_sub, jnInfsupumAbscissa_zero_of_even hn,
        jnInfsupumAbscissa_even_of_neg hn (by omega)]
        simpa using strictMonoOn_or_anti_jn_neg_reflect (strictMonoOn_or_anti_pos_first n)
      · let k : ℕ := (-b).toNat - 1
        rw [jnInfsupumAbscissa_even_of_neg hn (by omega), jnInfsupumAbscissa_even_of_neg hn hb_neg,
          show (-(b - 1)).toNat - 1 = k + 1 by omega, show (-b).toNat - 1 = k by omega]
        exact strictMonoOn_or_anti_jn_neg_reflect (strictMonoOn_or_anti_pos_gap n k)
    · rw [sub_self, jnInfsupumAbscissa_zero_of_even hn, jnInfsupumAbscissa_one]
      exact strictMonoOn_or_anti_pos_first n
    · let k : ℕ := (b - 2).toNat
      rw [jnInfsupumAbscissa_of_pos n (by omega), jnInfsupumAbscissa_of_pos n (by omega),
        show (b - 1).toNat - 1 = k by omega, show b.toNat - 1 = k + 1 by omega]
      exact strictMonoOn_or_anti_pos_gap n k
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rcases lt_trichotomy b 1 with hb | rfl | hb
    · let k : ℕ := (-b).toNat
      rw [jnInfsupumAbscissa_odd_of_nonpos hn (by omega),
        jnInfsupumAbscissa_odd_of_nonpos hn (by omega),
        show (-(b - 1)).toNat = k + 1 by omega, show (-b).toNat = k by omega]
      exact strictMonoOn_or_anti_jn_neg_reflect (strictMonoOn_or_anti_pos_gap n k)
    · rw [sub_self, jnInfsupumAbscissa_odd_of_nonpos hn le_rfl, jnInfsupumAbscissa_one]
      simpa using Or.inl (strictMonoOn_jn_odd_center hodd)
    · let k : ℕ := (b - 2).toNat
      rw [jnInfsupumAbscissa_of_pos n (by omega), jnInfsupumAbscissa_of_pos n (by omega),
        show (b - 1).toNat - 1 = k by omega, show b.toNat - 1 = k + 1 by omega]
      exact strictMonoOn_or_anti_pos_gap n k

/-- On every canonical branch `jnBranchInterval n b`, `j_n` is strictly monotone. -/
theorem strictMonoOn_or_strictAntiOn_jnBranchInterval (n : ℕ) (b : ℤ) :
    StrictMonoOn (Real.sphericalBesselJ n) (jnBranchInterval n b) ∨
      StrictAntiOn (Real.sphericalBesselJ n) (jnBranchInterval n b) :=
  (strictMonoOn_or_strictAntiOn_jn_Icc n b).imp
    (fun h ↦ h.mono Ico_subset_Icc_self) (fun h ↦ h.mono Ico_subset_Icc_self)

/-- On every canonical branch `jnBranchInterval n b`, `j_n` is injective. -/
theorem injOn_jnBranchInterval (n : ℕ) (b : ℤ) :
    Set.InjOn (Real.sphericalBesselJ n) (jnBranchInterval n b) :=
  (strictMonoOn_or_strictAntiOn_jnBranchInterval n b).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Exact range characterization of `Real.sphericalBesselJ n '' jnBranchInterval n b`. -/
theorem mem_image_jnBranchInterval_iff (n : ℕ) (b : ℤ) (c₀ : ℝ) :
    c₀ ∈ Real.sphericalBesselJ n '' jnBranchInterval n b ↔
      c₀ ∈ Ico (Real.sphericalBesselJ n (jnInfsupumAbscissa n (b - 1)))
          (Real.sphericalBesselJ n (jnInfsupumAbscissa n b)) ∨
        c₀ ∈ Ioc (Real.sphericalBesselJ n (jnInfsupumAbscissa n b))
          (Real.sphericalBesselJ n (jnInfsupumAbscissa n (b - 1))) := by
  have hac := strictMono_jnInfsupumAbscissa n (show b - 1 < b by omega)
  rcases strictMonoOn_or_strictAntiOn_jn_Icc n b with hmono | hanti
  · have hlt := hmono (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac
    rw [jnBranchInterval_def, mem_Ico_image_of_strictMonoOn hac.le
      (Real.continuous_sphericalBesselJ n).continuousOn (hmono.mono Ico_subset_Icc_self)]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ by linarith⟩
  · have hlt := hanti (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac
    rw [jnBranchInterval_def, mem_Ioc_image_of_strictAntiOn hac.le
      (Real.continuous_sphericalBesselJ n).continuousOn (hanti.mono Ico_subset_Icc_self)]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by linarith) id⟩

/-! ### Unconditional General-`n` Proposition 2 -/

/-- Supplemented Table 3 left-hand side for `j_n(x)`. -/
def jTableLHS (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then (if n = 0 then 1 else 0)
  else evalLaurentReal (jLaurentSinPoly n) x * Real.sin x +
    evalLaurentReal (jLaurentCosPoly n) x * Real.cos x

/-- Definitional unfolding of `jTableLHS`. -/
theorem jTableLHS_def (n : ℕ) (x : ℝ) :
    jTableLHS n x =
      if x = 0 then (if n = 0 then 1 else 0)
      else evalLaurentReal (jLaurentSinPoly n) x * Real.sin x +
        evalLaurentReal (jLaurentCosPoly n) x * Real.cos x := by unfold jTableLHS; rfl

/-- Exact equality `Real.sphericalBesselJ n x = jTableLHS n x` for all `n : ℕ` and `x : ℝ`. -/
theorem sphericalBesselJ_eq_jTableLHS (n : ℕ) (x : ℝ) :
    Real.sphericalBesselJ n x = jTableLHS n x := by
  rw [jTableLHS_def]
  split_ifs with hx hn
  · subst hx hn; exact Real.sphericalBesselJ_zero_arg
  · subst hx; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact Real.sphericalBesselJ_succ_zero_arg m
  · exact sphericalBesselJ_eq_evalLaurentReal n hx

/-- **Unconditional General-`n` Proposition 2 (nonzero `x`)**. -/
theorem prop2_canonical_solutions (n : ℕ) {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (jLaurentSinPoly n) x * Real.sin x +
        evalLaurentReal (jLaurentCosPoly n) x * Real.cos x = c₀ ↔
      ∃ b : ℤ, c₀ ∈ Real.sphericalBesselJ n '' jnBranchInterval n b ∧
        x = branchInverse (Real.sphericalBesselJ n) (jnBranchInterval n b) c₀ :=
  prop2_strictLaurentSinCos_eq_iff_exists_branch n (D := {t : ℝ | t ≠ 0}) (fun _ ht ↦ ht)
    (by rw [iUnion_jnBranchInterval]; exact subset_univ _) (injOn_jnBranchInterval n) hx

/-- **Unconditional General-`n` Proposition 2 (Table 3, all `x : ℝ`)**. -/
theorem prop2_table3_canonical_solutions (n : ℕ) (x c₀ : ℝ) :
    jTableLHS n x = c₀ ↔
      ∃ b : ℤ, c₀ ∈ Real.sphericalBesselJ n '' jnBranchInterval n b ∧
        x = branchInverse (Real.sphericalBesselJ n) (jnBranchInterval n b) c₀ := by
  rw [← sphericalBesselJ_eq_jTableLHS n x]
  exact mem_domain_and_eq_iff_exists_branch (by rw [iUnion_jnBranchInterval])
    (injOn_jnBranchInterval n) (mem_univ x)

/-- **Unconditional General-`n` Proposition 2 branch uniqueness**. -/
theorem prop2_unique_branch (n : ℕ) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ Real.sphericalBesselJ n '' jnBranchInterval n b₁)
    (hc₂ : c₀ ∈ Real.sphericalBesselJ n '' jnBranchInterval n b₂)
    (heq : branchInverse (Real.sphericalBesselJ n) (jnBranchInterval n b₁) c₀ =
      branchInverse (Real.sphericalBesselJ n) (jnBranchInterval n b₂) c₀) :
    b₁ = b₂ :=
  prop2_unique_branch_of_pairwise_disjoint n (pairwise_disjoint_jnBranchInterval n) hc₁ hc₂ heq

/-! ### Canonical branch `b = 2` for `tan x - x = 0` (`j_1(x) = 0`, TeX L934–937) -/

/-- Location of `tanFixedRootPos` in the canonical branch `b = 2` of `j_1`:
`tanFixedRootPos ∈ jnBranchInterval 1 2`. -/
theorem tanFixedRootPos_mem_jnBranchInterval : tanFixedRootPos ∈ jnBranchInterval 1 2 := by
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 - 2) * Real.sin t + 2 * t * Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 2 * Real.cos t) t := fun t ↦
    ((((hasDerivAt_pow 2 t).fun_sub (hasDerivAt_const t 2)).fun_mul (Real.hasDerivAt_sin t)).fun_add
      (((hasDerivAt_id' t).const_mul 2).fun_mul (Real.hasDerivAt_cos t))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_zero]; ring)
  have hg_eq : ∀ {t : ℝ}, t ≠ 0 → deriv (Real.sphericalBesselJ 1) t = g t / t ^ 3 := fun {t} ht ↦ by
    rw [Real.deriv_sphericalBesselJ_succ 0 ht, Nat.cast_zero, zero_add,
      Real.sphericalBesselJ_zero_eq ht, Real.sphericalBesselJ_one_eq ht]
    dsimp only [g]; field_simp [ht]; ring
  have hg_mono1 : StrictMonoOn g (Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    exact mul_pos (sq_pos_of_pos ht.1)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  have hg_pos1 : ∀ t ∈ Ioc 0 (Real.pi / 2), 0 < g t := fun t ht ↦ by
    have hlt := hg_mono1 ⟨le_rfl, by positivity⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simpa [g] using hlt
  have hg_anti2 : StrictAntiOn g (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (lt_trans (by positivity) ht.1))
      (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2]))
  have hpi_neg : g Real.pi < 0 := by
    dsimp only [g]; simp only [Real.sin_pi, mul_zero, Real.cos_pi, mul_neg, mul_one, zero_add]
    linarith [Real.pi_pos]
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Ioo' (by linarith [Real.pi_pos] :
    Real.pi / 2 ≤ Real.pi) (by fun_prop : Continuous g).continuousOn
    ⟨hpi_neg, hg_pos1 (Real.pi / 2) ⟨by positivity, le_rfl⟩⟩
  have hx₁_pos : 0 < x₁ := lt_trans (by positivity) hx₁_mem.1
  have hx₁_eq_zero : jnExtremaPos 1 0 = x₁ := by
    have hno : ∀ t ∈ Ioo 0 x₁, t ∉ jnPosExtremaSet 1 := fun t ht hmem ↦ by
      obtain ⟨ht_pos, hd⟩ := (mem_jnPosExtremaSet_iff_deriv_eq_zero 1).mp hmem
      rw [hg_eq ht_pos.ne', div_eq_zero_iff] at hd
      have hgt := hd.resolve_right (pow_ne_zero 3 ht_pos.ne')
      rcases le_or_gt t (Real.pi / 2) with hle | hgt_pi
      · exact (hg_pos1 t ⟨ht_pos, hle⟩).ne' hgt
      · have hlt := hg_anti2 ⟨hgt_pi.le, by linarith [ht.2, hx₁_mem.2, Real.pi_pos]⟩
          ⟨hx₁_mem.1.le, by linarith [hx₁_mem.2, Real.pi_pos]⟩ ht.2
        linarith [hx₁_eq, hgt]
    exact le_antisymm ((jnExtremaPos_zero_spec 1).2 x₁
      ((mem_jnPosExtremaSet_iff_deriv_eq_zero 1).mpr
        ⟨hx₁_pos, by rw [hg_eq hx₁_pos.ne', hx₁_eq, zero_div]⟩))
      (not_lt.mp fun hlt ↦ hno _ ⟨jnExtremaPos_pos 1 0, hlt⟩ (jnExtremaPos_mem 1 0))
  have h1_lt : jnExtremaPos 1 0 < tanFixedRootPos :=
    hx₁_eq_zero ▸ hx₁_mem.2.trans
      (Real.pi_lt_four.trans (lt_trans (by norm_num) tanFixedRootPos_mem_Ioo.1))
  have hpi32_lt : 3 * Real.pi / 2 < jnExtremaPos 1 1 := by
    by_contra! hle
    obtain ⟨h1_pos, hd⟩ := (mem_jnPosExtremaSet_iff_deriv_eq_zero 1).mp (jnExtremaPos_mem 1 1)
    rw [hg_eq h1_pos.ne', div_eq_zero_iff] at hd
    have h0 := hd.resolve_right (pow_ne_zero 3 h1_pos.ne')
    have hlt := strictMono_jnExtremaPos 1 zero_lt_one; rw [hx₁_eq_zero] at hlt
    have hgt := hg_anti2 ⟨hx₁_mem.1.le, by linarith [hx₁_mem.2, Real.pi_pos]⟩
      ⟨(hx₁_mem.1.trans hlt).le, hle⟩ hlt
    linarith [hx₁_eq, h0]
  rw [jnBranchInterval_def, jnInfsupumAbscissa_of_pos 1 (by norm_num : (0 : ℤ) < 2 - 1),
    jnInfsupumAbscissa_of_pos 1 (by norm_num : (0 : ℤ) < 2)]
  simp only [Int.reduceSub, Int.toNat_one, Nat.sub_self, show (2 : ℤ).toNat - 1 = 1 by rfl,
    mem_Ico]
  exact ⟨h1_lt.le,
    (lt_trans tanFixedRootPos_mem_Ioo.2 (by linarith [Real.pi_gt_d4])).trans hpi32_lt⟩

/-- **Canonical branch `b = 2` representation of `tanFixedRootPos`** (`TeX L934–937`,
OEIS A115365): `tanFixedRootPos =
  branchInverse (Real.sphericalBesselJ 1) (jnBranchInterval 1 2) 0`. -/
theorem tanFixedRootPos_eq_canonical_branchInverse :
    tanFixedRootPos = branchInverse (Real.sphericalBesselJ 1) (jnBranchInterval 1 2) 0 := by
  symm
  exact (branchInverse_eq_iff (injOn_jnBranchInterval 1 2)
    ⟨tanFixedRootPos, tanFixedRootPos_mem_jnBranchInterval, sphericalBesselJ_one_tanFixedRootPos⟩
    tanFixedRootPos_mem_jnBranchInterval).mpr sphericalBesselJ_one_tanFixedRootPos

end Papers.arxiv_2207_00707
