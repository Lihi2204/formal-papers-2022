module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Interior Support-Function Envelope Curves on Compact Convex Sets

This module develops the geometric and analytic infrastructure for near-best polynomial and
harmonic polynomial approximation on compact convex sets $K \subseteq \mathbb{C}$ with nonempty
interior:
1. Origin-centering shifts of compact convex sets with nonempty interior so that
   $\overline{D}(0, r_0) \subseteq \mathrm{int}(K_0)$ and $K_0 \subseteq \overline{D}(0, R_0)$.
2. The support function $h_K(\theta) = \sup_{w \in K} \mathrm{Re}(w e^{-i\theta})$, its geometric
   Hahn--Banach separation properties, and its $C^3$ periodic smoothing $\widetilde{h}_n(\theta)$
   preserving strict support convexity $\widetilde{h}_n'' + \widetilde{h}_n \ge \delta_n > 0$.
3. Smooth support-envelope curves $\gamma(\theta) = (H(\theta) + i H'(\theta)) e^{i\theta}$,
   curvature and second-derivative identities, Duhamel chord bounds, and convex interior domain
   topology (`closure`, `interior`, `frontier`).

## Main declarations

* `Papers.«arxiv-2210.09567».exists_origin_centered_convex_shift`,
  `Papers.«arxiv-2210.09567».convexSupportFun`,
  `Papers.«arxiv-2210.09567».IsSupportEnvelope`,
  `Papers.«arxiv-2210.09567».smoothSupportFun`,
  `Papers.«arxiv-2210.09567».isSupportEnvelope_smoothSupportFun`,
  `Papers.«arxiv-2210.09567».supportEnvelopeCurve`,
  `Papers.«arxiv-2210.09567».supportEnvelopeDomain`,
  `Papers.«arxiv-2210.09567».frontier_supportEnvelopeDomain_eq_image`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 2, lines 216--226 (`\label{fastPol}`): `convexSupportFun`, `smoothSupportFun`,
  `supportEnvelopeCurve`, `supportEnvelopeDomain`.
* Section 3, Theorem 1 (`\label{th1}`, lines 228--308) and Theorem 4 (`\label{th2}`,
  lines 314--322): origin-centering reductions and smooth interior convex approximation domains.
-/

public section

namespace Papers.arxiv_2210_09567

open Bornology Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Real

/-! ### 1. Origin-Centering Shifts for Compact Convex Sets -/

/-- Degree preservation under affine translation `X + C c`. -/
theorem natDegree_comp_X_add_C_le {P : ℂ[X]} (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ P.natDegree := by
  have hlin : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans_eq (mul_one _))

/-- Translation invariance of `Complex.uniformNormOn`. -/
theorem uniformNormOn_image_sub {E : Type*} [SeminormedAddCommGroup E] (S : Set ℂ) (z₀ : ℂ)
    (g : ℂ → E) :
    Complex.uniformNormOn (fun w ↦ g (w + z₀)) ((fun z ↦ z - z₀) '' S) =
      Complex.uniformNormOn g S := by
  rw [Complex.uniformNormOn_def, Complex.uniformNormOn_def, ← Set.image_comp]
  exact congrArg sSup (Set.image_congr fun z _ ↦ by simp)

/-- Shifting a compact convex set $K$ with nonempty interior by $-z_0$ for $z_0 \in \mathrm{int}(K)$
produces $0 < r_0 < R_0$ with $\overline{D}(0, r_0) \subseteq \mathrm{int}(K_0)$ and
$K_0 \subseteq \overline{D}(0, R_0)$. -/
theorem exists_origin_centered_convex_shift {K : Set ℂ} (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    ∃ (z₀ : ℂ) (r₀ R₀ : ℝ), 0 < r₀ ∧ r₀ < R₀ ∧
      IsCompact ((fun z ↦ z - z₀) '' K) ∧ Convex ℝ ((fun z ↦ z - z₀) '' K) ∧
      closedBall (0 : ℂ) r₀ ⊆ interior ((fun z ↦ z - z₀) '' K) ∧
      (fun z ↦ z - z₀) '' K ⊆ closedBall (0 : ℂ) R₀ := by
  obtain ⟨z₀, hz₀⟩ := hK_int
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  obtain ⟨R₁, hR₁_sub⟩ := Metric.isBounded_iff_subset_closedBall z₀ |>.mp hK_compact.isBounded
  let r₀ : ℝ := r₁ / 2; have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  let R₀ : ℝ := max R₁ (2 * r₀); let K₀ : Set ℂ := (fun z ↦ z - z₀) '' K
  have hK₀_convex : Convex ℝ K₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    refine ⟨a • x + b • y, hK_convex hx hy ha hb hab, ?_⟩
    simp only [Complex.real_smul]
    calc (a : ℂ) * x + (b : ℂ) * y - z₀
        = (a : ℂ) * x + (b : ℂ) * y - ((a : ℂ) + (b : ℂ)) * z₀ := by rw [hab_c, one_mul]
      _ = (a : ℂ) * (x - z₀) + (b : ℂ) * (y - z₀) := by ring
  have hint_eq : interior K₀ = (fun z ↦ z - z₀) '' interior K := by
    simpa [K₀] using ((Homeomorph.subRight z₀).image_interior K).symm
  refine ⟨z₀, r₀, R₀, hr₀_pos, lt_of_lt_of_le (by linarith) (le_max_right _ _),
    hK_compact.image (continuous_id.sub continuous_const), hK₀_convex, ?_, ?_⟩
  · rw [hint_eq]; intro w hw; refine ⟨w + z₀, hr₁_sub ?_, add_sub_cancel_right w z₀⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.mp hw).trans_lt (half_lt_self hr₁_pos)
  · rintro _ ⟨z, hz, rfl⟩; rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (mem_closedBall.mp (hR₁_sub hz)).trans (le_max_left _ _)

/-! ### 2. Convex Support Function and Hahn--Banach Separation -/

private noncomputable def unitExp (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)
private lemma norm_unitExp (θ : ℝ) : ‖unitExp θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
private lemma unitExp_neg (θ : ℝ) : unitExp (-θ) = Complex.exp (-((θ : ℂ) * I)) := by simp [unitExp]
private lemma periodic_unitExp : Function.Periodic unitExp (2 * Real.pi) := fun θ ↦ by
  simp only [unitExp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
private lemma hasDerivAt_unitExp (θ : ℝ) : HasDerivAt unitExp (I * unitExp θ) θ :=
  (((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp).congr_deriv (by simp [unitExp, mul_comm])

private lemma norm_unitExp_sub_le (θ₁ θ₂ : ℝ) : ‖unitExp θ₁ - unitExp θ₂‖ ≤ |θ₁ - θ₂| := by
  have hlip : LipschitzWith 1 unitExp := lipschitzWith_of_nnNorm_deriv_le
    (fun θ ↦ (hasDerivAt_unitExp θ).differentiableAt) fun θ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_unitExp θ).deriv, norm_mul, norm_I,
        norm_unitExp, one_mul]; exact le_rfl
  simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul θ₁ θ₂

private lemma periodic_exp_neg_mul_I (θ : ℝ) (k : ℤ) :
    Complex.exp (-(((θ + k * (2 * Real.pi) : ℝ) : ℂ) * I)) = Complex.exp (-((θ : ℂ) * I)) := by
  rw [show -(((θ + k * (2 * Real.pi) : ℝ) : ℂ) * I) =
      -((θ : ℂ) * I) + (-k : ℤ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reduction of any real angle modulo $2\pi$ into `[0, 2π]`. -/
theorem exists_mem_Icc_two_pi_add_int_mul (x : ℝ) :
    ∃ y ∈ Icc 0 (2 * Real.pi), ∃ k : ℤ, x = y + k * (2 * Real.pi) := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  refine ⟨x - k * (2 * Real.pi), ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (Int.floor_le _)
    Real.two_pi_pos.le).trans_eq (div_mul_cancel₀ x Real.two_pi_pos.ne')), ?_⟩, k, by ring⟩
  have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / (2 * Real.pi))) Real.two_pi_pos
  rw [div_mul_cancel₀ x Real.two_pi_pos.ne'] at h; linarith

private lemma re_mul_exp_neg_eq (z : ℂ) (φ : ℝ) :
    (z * Complex.exp (-((φ : ℂ) * I))).re = z.re * Real.cos φ + z.im * Real.sin φ := by
  rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]; ring

private lemma hasDerivAt_re_mul_exp_neg (z : ℂ) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ (z * Complex.exp (-((φ : ℂ) * I))).re)
      (z * Complex.exp (-((θ : ℂ) * I))).im θ := by
  rw [funext (re_mul_exp_neg_eq z)]
  refine (((Real.hasDerivAt_cos θ).const_mul z.re).add
    ((Real.hasDerivAt_sin θ).const_mul z.im)).congr_deriv ?_
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]; ring

/-- Support function $h_K(\theta) = \sup_{w \in K} \mathrm{Re}(w e^{-i\theta})$ of $K$. -/
noncomputable def convexSupportFun (K : Set ℂ) (θ : ℝ) : ℝ :=
  sSup ((fun w : ℂ ↦ (w * Complex.exp (-((θ : ℂ) * I))).re) '' K)

/-- Definitional formula for `convexSupportFun`. -/
theorem convexSupportFun_def (K : Set ℂ) (θ : ℝ) :
    convexSupportFun K θ = sSup ((fun w : ℂ ↦ (w * Complex.exp (-((θ : ℂ) * I))).re) '' K) := by rfl

/-- Pointwise bound $\mathrm{Re}(w e^{-i\theta}) \le h_K(\theta)$ for $w \in K$ on compact $K$. -/
theorem re_mul_exp_neg_le_convexSupportFun {K : Set ℂ} (hK : IsCompact K) {w : ℂ} (hw : w ∈ K)
    (θ : ℝ) : (w * Complex.exp (-((θ : ℂ) * I))).re ≤ convexSupportFun K θ :=
  le_csSup (hK.image (Complex.continuous_re.comp (continuous_id.mul continuous_const))).bddAbove
    ⟨w, hw, rfl⟩

private lemma convexSupportFun_bounds {K : Set ℂ} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ K) (h_out : K ⊆ closedBall (0 : ℂ) R₀) (θ : ℝ) :
    r₀ ≤ convexSupportFun K θ ∧ convexSupportFun K θ ≤ R₀ := by
  have hb : ∀ w ∈ K, (w * Complex.exp (-((θ : ℂ) * I))).re ≤ R₀ := fun w hw ↦
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, ← unitExp_neg, norm_unitExp, mul_one]
      exact mem_closedBall_zero_iff.mp (h_out hw))
  have hK_ne : K.Nonempty := ⟨0, h_in (mem_closedBall_self hr₀.le)⟩
  refine ⟨?_, csSup_le (hK_ne.image _) fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hb w hw⟩
  let w₀ : ℂ := (r₀ : ℂ) * unitExp θ
  have hw₀ : w₀ ∈ K := h_in (by
    rw [mem_closedBall_zero_iff]; simp [w₀, norm_unitExp, abs_of_pos hr₀])
  have hval : (w₀ * Complex.exp (-((θ : ℂ) * I))).re = r₀ := by
    dsimp [w₀, unitExp]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, Complex.ofReal_re]
  exact hval ▸ le_csSup ⟨R₀, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hb w hw⟩ ⟨w₀, hw₀, rfl⟩

private lemma periodic_convexSupportFun (K : Set ℂ) :
    Function.Periodic (convexSupportFun K) (2 * Real.pi) := fun θ ↦ by
  simpa [convexSupportFun_def] using
    congrArg (fun u ↦ sSup ((fun w : ℂ ↦ (w * u).re) '' K)) (periodic_exp_neg_mul_I θ 1)

private lemma abs_convexSupportFun_sub_le {K : Set ℂ} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ K) (h_out : K ⊆ closedBall (0 : ℂ) R₀) (θ₁ θ₂ : ℝ) :
    |convexSupportFun K θ₁ - convexSupportFun K θ₂| ≤ R₀ * |θ₁ - θ₂| := by
  have hb0 := convexSupportFun_bounds hr₀ h_in h_out 0
  have hR₀_nn : 0 ≤ R₀ := (hr₀.le.trans hb0.1).trans hb0.2
  have hK_ne : K.Nonempty := ⟨0, h_in (mem_closedBall_self hr₀.le)⟩
  have hle : ∀ a b : ℝ, convexSupportFun K a - convexSupportFun K b ≤ R₀ * |a - b| := fun a b ↦ by
    rw [sub_le_iff_le_add]; refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨w, hw, rfl⟩
    have hwn : ‖w‖ ≤ R₀ := mem_closedBall_zero_iff.mp (h_out hw)
    have hb : (w * Complex.exp (-((b : ℂ) * I))).re ≤ convexSupportFun K b :=
      le_csSup ⟨R₀, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ (Complex.re_le_norm _).trans (by
        rw [norm_mul, ← unitExp_neg, norm_unitExp, mul_one]
        exact mem_closedBall_zero_iff.mp (h_out hv))⟩ ⟨w, hw, rfl⟩
    have hdiff : (w * Complex.exp (-((a : ℂ) * I))).re -
        (w * Complex.exp (-((b : ℂ) * I))).re ≤ R₀ * |a - b| :=
      calc (w * Complex.exp (-((a : ℂ) * I))).re - (w * Complex.exp (-((b : ℂ) * I))).re
          = (w * (unitExp (-a) - unitExp (-b))).re := by
            rw [← Complex.sub_re, ← mul_sub, unitExp_neg, unitExp_neg]
        _ ≤ ‖w‖ * ‖unitExp (-a) - unitExp (-b)‖ := (Complex.re_le_norm _).trans_eq (norm_mul w _)
        _ ≤ R₀ * |a - b| :=
          (mul_le_mul hwn (norm_unitExp_sub_le (-a) (-b)) (norm_nonneg _) hR₀_nn).trans_eq
            (by rw [show -a - -b = -(a - b) by ring, abs_neg])
    linarith
  exact abs_sub_le_iff.mpr ⟨hle θ₁ θ₂, by rw [abs_sub_comm]; exact hle θ₂ θ₁⟩

private lemma continuous_convexSupportFun {K : Set ℂ} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ K) (h_out : K ⊆ closedBall (0 : ℂ) R₀) :
    Continuous (convexSupportFun K) := by
  rw [Metric.continuous_iff]; intro θ ε hε
  have hb0 := convexSupportFun_bounds hr₀ h_in h_out 0
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hr₀ (hb0.1.trans hb0.2)
  refine ⟨ε / R₀, div_pos hε hR₀_pos, fun φ hφ ↦ ?_⟩; rw [Real.dist_eq] at hφ ⊢
  exact (abs_convexSupportFun_sub_le hr₀ h_in h_out φ θ).trans_lt
    ((mul_lt_mul_of_pos_left hφ hR₀_pos).trans_eq (mul_div_cancel₀ ε hR₀_pos.ne'))

private lemma convexSupportFun_trig_subadd {K : Set ℂ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (θ α : ℝ) : 2 * Real.cos α * convexSupportFun K θ ≤
      convexSupportFun K (θ + α) + convexSupportFun K (θ - α) := by
  obtain ⟨w₀, hw₀, hw₀_max⟩ := hK.exists_isMaxOn hK_ne
    (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousOn
      (f := fun w : ℂ ↦ (w * Complex.exp (-((θ : ℂ) * I))).re)
  have hw₀_eq : convexSupportFun K θ = (w₀ * Complex.exp (-((θ : ℂ) * I))).re :=
    le_antisymm (csSup_le (hK_ne.image _) fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ isMaxOn_iff.mp hw₀_max w hw)
      (re_mul_exp_neg_le_convexSupportFun hK hw₀ θ)
  have hsum : (w₀ * Complex.exp (-(((θ + α : ℝ) : ℂ) * I))).re +
      (w₀ * Complex.exp (-(((θ - α : ℝ) : ℂ) * I))).re = 2 * Real.cos α * convexSupportFun K θ := by
    rw [hw₀_eq, re_mul_exp_neg_eq, re_mul_exp_neg_eq, re_mul_exp_neg_eq, Real.cos_add,
      Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
  linarith [re_mul_exp_neg_le_convexSupportFun hK hw₀ (θ + α),
    re_mul_exp_neg_le_convexSupportFun hK hw₀ (θ - α)]

/-- Geometric Hahn--Banach membership test: $z \in K$ whenever $\mathrm{Re}(z e^{-i\varphi}) \le
h_K(\varphi)$ for all $\varphi \in \mathbb{R}$. -/
theorem mem_of_forall_re_le_convexSupportFun {K : Set ℂ} (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hK_ne : K.Nonempty) {z : ℂ}
    (h : ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re ≤ convexSupportFun K φ) : z ∈ K := by
  by_contra hz_not
  obtain ⟨f, u, ha, hz_gt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hK_convex hK_compact.isClosed hz_not
  have hf_eq : ∀ w : ℂ, f w = w * f 1 := fun w ↦ by simpa using f.map_smul w (1 : ℂ)
  have hf1_ne : f 1 ≠ 0 := fun hf0 ↦ by
    obtain ⟨a₀, ha₀⟩ := hK_ne; have h1 := ha a₀ ha₀
    rw [hf_eq a₀, hf0, mul_zero] at h1; rw [hf_eq z, hf0, mul_zero] at hz_gt
    simp at h1 hz_gt; linarith
  have hfn_pos : 0 < ‖f 1‖ := norm_pos_iff.mpr hf1_ne
  let c : ℂ := f 1 / (‖f 1‖ : ℂ); have hc_norm : ‖c‖ = 1 := by simp [c, div_self hfn_pos.ne']
  let φ : ℝ := -c.arg
  have hc_exp : Complex.exp (-((φ : ℂ) * I)) = c := by
    have harg := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul] at harg; simpa [φ] using harg
  have hf_re : ∀ w : ℂ, (f w).re = ‖f 1‖ * (w * Complex.exp (-((φ : ℂ) * I))).re := fun w ↦ by
    have hw : w * f 1 = (‖f 1‖ : ℂ) * (w * c) := by dsimp [c]; field_simp [hfn_pos.ne']
    rw [hc_exp, hf_eq w, hw, Complex.re_ofReal_mul]
  have hsup_le : convexSupportFun K φ ≤ u / ‖f 1‖ :=
    csSup_le (hK_ne.image _) fun _ ⟨a, haK, hEq⟩ ↦ hEq ▸ ((le_div_iff₀ hfn_pos).mpr
      (by rw [mul_comm]; exact (hf_re a).symm.trans_le (ha a haK).le))
  have hz_lt : u / ‖f 1‖ < (z * Complex.exp (-((φ : ℂ) * I))).re := by
    rw [div_lt_iff₀ hfn_pos, mul_comm]; exact (hf_re z) ▸ hz_gt
  linarith [h φ]

/-- Uniform support-function margin $\eta > 0$ implies `ball z η ⊆ K`. -/
theorem ball_subset_of_forall_re_le_convexSupportFun_sub {K : Set ℂ} (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hK_ne : K.Nonempty) {z : ℂ} {η : ℝ}
    (h : ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re ≤ convexSupportFun K φ - η) :
    ball z η ⊆ K := fun w hw ↦ by
  rw [mem_ball, dist_eq_norm] at hw
  refine mem_of_forall_re_le_convexSupportFun hK_compact hK_convex hK_ne fun φ ↦ ?_
  have hrem : ((w - z) * Complex.exp (-((φ : ℂ) * I))).re ≤ ‖w - z‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, ← unitExp_neg, norm_unitExp, mul_one])
  rw [show w * Complex.exp (-((φ : ℂ) * I)) =
      z * Complex.exp (-((φ : ℂ) * I)) + (w - z) * Complex.exp (-((φ : ℂ) * I)) by ring,
    Complex.add_re]; linarith [h φ]

/-- Every compact subset $E \subseteq \mathrm{int}(K)$ enjoys a uniform positive support-function
margin inside $K$. -/
theorem exists_re_le_convexSupportFun_sub_of_isCompact {K E : Set ℂ} (hK_compact : IsCompact K)
    (hE_compact : IsCompact E) (hE_sub : E ⊆ interior K) :
    ∃ d > (0 : ℝ), ∀ z ∈ E, ∀ φ : ℝ,
      (z * Complex.exp (-((φ : ℂ) * I))).re ≤ convexSupportFun K φ - d := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact ⟨1, zero_lt_one, fun _ hz _ ↦ False.elim (Set.notMem_empty _ hz)⟩
  have hex_r : ∀ x : E, ∃ r > (0 : ℝ), closedBall x.1 r ⊆ K := fun x ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x.1 (hE_sub x.2)
    exact ⟨r / 2, half_pos hr_pos,
      (closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans interior_subset)⟩
  choose rad hrad_pos hrad_sub using hex_r
  obtain ⟨F, hF_cov⟩ := hE_compact.elim_nhds_subcover' (fun x hx ↦ ball x (rad ⟨x, hx⟩ / 2))
    fun x hx ↦ Metric.ball_mem_nhds x (half_pos (hrad_pos ⟨x, hx⟩))
  have hF_ne : F.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hE_ne; obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hz₀); exact ⟨x, hxF⟩
  let d : ℝ := F.inf' hF_ne fun x ↦ rad x / 2
  have hd_pos : 0 < d := (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ half_pos (hrad_pos x)
  refine ⟨d, hd_pos, fun z hz φ ↦ ?_⟩
  obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
  have hd_le : d ≤ rad x / 2 := Finset.inf'_le _ hxF
  have hw_mem : z + (d : ℂ) * unitExp φ ∈ K := hrad_sub x (by
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖z + (d : ℂ) * unitExp φ - x.1‖ ≤ ‖z - x.1‖ + ‖(d : ℂ) * unitExp φ‖ := by
      simpa [add_sub_right_comm] using norm_add_le (z - x.1) ((d : ℂ) * unitExp φ)
    have h1 : ‖z - x.1‖ < rad x / 2 := by simpa [mem_ball, dist_eq_norm] using hzx
    have h2 : ‖(d : ℂ) * unitExp φ‖ = d := by
      rw [norm_mul, norm_unitExp, mul_one, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    linarith)
  have hle := re_mul_exp_neg_le_convexSupportFun hK_compact hw_mem φ
  have hadd : ((z + (d : ℂ) * unitExp φ) * Complex.exp (-((φ : ℂ) * I))).re =
      (z * Complex.exp (-((φ : ℂ) * I))).re + d := by
    rw [add_mul, Complex.add_re]; congr 1; dsimp [unitExp]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, Complex.ofReal_re]
  linarith

/-! ### 3. Smooth Strictly Convex Support-Function Envelopes -/

/-- Differential-geometric predicate for a $2\pi$-periodic $C^3$ support function $H$ of a strictly
convex domain with inner radius $\ge r_0 / 2$, outer radius $\le R_0$, derivative bound
$|H'| \le R_0$, and radius of curvature $H'' + H \ge \delta$. -/
def IsSupportEnvelope (r₀ R₀ δ : ℝ) (H : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 H ∧ Function.Periodic H (2 * Real.pi) ∧
    (∀ θ, r₀ / 2 ≤ H θ) ∧ (∀ θ, H θ ≤ R₀) ∧
    (∀ θ, |deriv H θ| ≤ R₀) ∧ (∀ θ, δ ≤ deriv (deriv H) θ + H θ)

@[simp, grind =] theorem isSupportEnvelope_iff {r₀ R₀ δ : ℝ} {H : ℝ → ℝ} :
    IsSupportEnvelope r₀ R₀ δ H ↔ ContDiff ℝ 3 H ∧ Function.Periodic H (2 * Real.pi) ∧
      (∀ θ, r₀ / 2 ≤ H θ) ∧ (∀ θ, H θ ≤ R₀) ∧
      (∀ θ, |deriv H θ| ≤ R₀) ∧ (∀ θ, δ ≤ deriv (deriv H) θ + H θ) := by rfl

private noncomputable def raisedCosWeight (M : ℕ) (s : ℝ) : ℝ :=
  ((1 + Real.cos s) / 2) ^ (2 * M)

private noncomputable def raisedCosMass (M : ℕ) : ℝ :=
  ∫ s in (-Real.pi)..Real.pi, raisedCosWeight M s

private noncomputable def raisedCosKernel (M : ℕ) (s : ℝ) : ℝ :=
  raisedCosWeight M s / raisedCosMass M

private lemma contDiff_raisedCosKernel (M : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (raisedCosKernel M) :=
  (((contDiff_const.add Real.contDiff_cos).div_const 2).pow (2 * M)).div_const _

private lemma periodic_raisedCosKernel (M : ℕ) :
    Function.Periodic (raisedCosKernel M) (2 * Real.pi) := fun s ↦ by
  simp [raisedCosKernel, raisedCosWeight, Real.cos_add_two_pi]

private lemma raisedCosMass_ge_one_div_two_mul {M : ℕ} (hM : 1 ≤ M) :
    1 / (2 * (M : ℝ)) ≤ raisedCosMass M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by positivity
  let a : ℝ := 1 / (2 * (M : ℝ)); have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le_pi : a ≤ Real.pi := by
    have : a ≤ 1 / 2 := by dsimp [a]; gcongr; linarith
    linarith [Real.two_le_pi]
  have hlow : ∀ s ∈ Icc (-a) a, (1 / 2 : ℝ) ≤ raisedCosWeight M s := fun s hs ↦ by
    have hs_sq : s ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ha_pos]; exact abs_le.mpr hs)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := s)
    have ha_sq : a ^ 2 / 4 ≤ 1 / (4 * (M : ℝ)) := by
      dsimp [a]; rw [show (1 / (2 * (M : ℝ))) ^ 2 / 4 = 1 / (16 * (M : ℝ) ^ 2) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have h4M_le1 : 1 / (4 * (M : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hb := one_add_mul_le_pow (a := -(1 / (4 * (M : ℝ)))) (by linarith) (2 * M)
    have hmul : (1 : ℝ) + ((2 * M : ℕ) : ℝ) * -(1 / (4 * (M : ℝ))) = 1 / 2 := by
      push_cast; field_simp [hM_pos.ne']; ring
    exact (by linarith : (1 / 2 : ℝ) ≤ (1 + -(1 / (4 * (M : ℝ)))) ^ (2 * M)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) (2 * M))
  have hint : ∀ b c : ℝ, IntervalIntegrable (raisedCosWeight M) volume b c := fun b c ↦
    (((continuous_const.add Real.continuous_cos).div_const 2).pow (2 * M)).intervalIntegrable b c
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) (-a)) (hint (-a) a)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) a) (hint a Real.pi)
  have hnn : ∀ s, 0 ≤ raisedCosWeight M s := fun s ↦
    pow_nonneg (by linarith [Real.neg_one_le_cos s]) (2 * M)
  have h1 := intervalIntegral.integral_nonneg (μ := volume) (by linarith : -Real.pi ≤ -a)
    fun s _ ↦ hnn s
  have h2 := intervalIntegral.integral_nonneg (μ := volume) ha_le_pi fun s _ ↦ hnn s
  have hmid : a ≤ ∫ s in (-a)..a, raisedCosWeight M s :=
    calc a = ∫ _ in (-a)..a, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∫ s in (-a)..a, raisedCosWeight M s :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint (-a) a) hlow
  dsimp [raisedCosMass, a] at hmid ⊢; rw [← hsp2, ← hsp1]; linarith

private lemma integral_raisedCosKernel_neg_pi_pi {M : ℕ} (hM : 1 ≤ M) :
    ∫ s in (-Real.pi)..Real.pi, raisedCosKernel M s = 1 := by
  dsimp [raisedCosKernel]; rw [intervalIntegral.integral_div]
  exact div_self (lt_of_lt_of_le (by positivity) (raisedCosMass_ge_one_div_two_mul hM)).ne'

private lemma pow_four_mul_raisedCosKernel_le {M : ℕ} (hM : 1 ≤ M) {s : ℝ}
    (hs_hi : |s| ≤ Real.pi) : s ^ 4 * raisedCosKernel M s ≤ 512 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (1 + Real.cos s) / 2
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [Real.neg_one_le_cos s]
  have hx1 : x ≤ 1 := by dsimp [x]; linarith [Real.cos_le_one s]
  have h1mx_pow : (1 - x) * x ^ M ≤ 1 / (M : ℝ) := by
    rcases hx0.eq_or_lt with hxeq | hx_pos
    · rw [← hxeq, zero_pow (by omega), mul_zero]; positivity
    · let u : ℝ := (1 - x) / x
      have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx1) hx_pos.le
      have hb := one_add_mul_le_pow (a := u) (by linarith) M
      have h1pu : 1 + u = x⁻¹ := by dsimp [u]; field_simp [hx_pos.ne']; ring
      rw [h1pu, inv_pow] at hb
      have hxp : 0 < x ^ M := pow_pos hx_pos M
      have hprod := (mul_le_mul_of_nonneg_left hb hxp.le).trans_eq (mul_inv_cancel₀ hxp.ne')
      have hux : x * ((M : ℝ) * (u * x ^ M)) = (M : ℝ) * ((1 - x) * x ^ M) := by
        dsimp [u]; field_simp [hx_pos.ne']
      rw [le_div_iff₀ hM_pos, mul_comm]
      calc (M : ℝ) * ((1 - x) * x ^ M)
          = x * ((M : ℝ) * (u * x ^ M)) := hux.symm
        _ ≤ 1 * ((M : ℝ) * (u * x ^ M)) :=
          mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ ≤ x ^ M * (1 + (M : ℝ) * u) := by nlinarith [hxp]
        _ ≤ 1 := hprod
  have hsq : (1 - x) ^ 2 * raisedCosWeight M s ≤ 1 / (M : ℝ) ^ 2 := by
    have heq : (1 - x) ^ 2 * raisedCosWeight M s = ((1 - x) * x ^ M) ^ 2 := by
      dsimp [raisedCosWeight, x]; rw [mul_pow, ← pow_mul, mul_comm M 2]
    rw [heq, show 1 / (M : ℝ) ^ 2 = (1 / (M : ℝ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx1) (pow_nonneg hx0 M)) h1mx_pow 2
  have hj := Real.mul_le_sin (by positivity : 0 ≤ |s| / 2) (by linarith : |s| / 2 ≤ Real.pi / 2)
  have hpi4 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  have hsin_ge : |s| / 4 ≤ Real.sin (|s| / 2) :=
    (by linarith [mul_le_mul_of_nonneg_right hpi4 (by positivity : 0 ≤ |s| / 2)] :
      |s| / 4 ≤ 2 / Real.pi * (|s| / 2)).trans hj
  have hcos_id : 1 - x = (Real.sin (|s| / 2)) ^ 2 := by
    have h1 : Real.cos s = Real.cos (2 * (|s| / 2)) := by
      rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0]; ring_nf
      · rw [abs_of_nonpos hs0, ← Real.cos_neg s]; ring_nf
    dsimp [x]; rw [h1, Real.cos_two_mul', Real.sin_sq]; ring
  have hs4_le : s ^ 4 ≤ 256 * (1 - x) ^ 2 := by
    have h2 : (|s| / 4) ^ 2 ≤ 1 - x := hcos_id ▸ pow_le_pow_left₀ (by positivity) hsin_ge 2
    have h4 : (|s| ^ 2) ^ 2 = s ^ 4 := by rw [sq_abs]; ring
    nlinarith [pow_le_pow_left₀ (by positivity) h2 2, h4]
  have hw_nn : 0 ≤ raisedCosWeight M s := pow_nonneg hx0 (2 * M)
  have hw_le : s ^ 4 * raisedCosWeight M s ≤ 256 / (M : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hs4_le hw_nn).trans (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 256)).trans_eq (by ring))
  dsimp [raisedCosKernel]; rw [mul_div_assoc']
  exact (div_le_div₀ (by positivity) hw_le (by positivity)
    (raisedCosMass_ge_one_div_two_mul hM)).trans_eq (by field_simp [hM_pos.ne']; ring)

private lemma periodic_deriv_of_periodic {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ)
    (hper : Function.Periodic Φ (2 * Real.pi)) : Function.Periodic (deriv Φ) (2 * Real.pi) :=
  fun x ↦ by
    have hd := (hΦ (x + 2 * Real.pi)).hasDerivAt.comp_add_const x (2 * Real.pi)
    rw [funext hper] at hd; exact hd.deriv.symm

private lemma hasDerivAt_periodic_conv {h Φ : ℝ → ℝ} (hh : Continuous h) (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_per : Function.Periodic Φ (2 * Real.pi)) (θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), h u * Φ (θ - u))
      (∫ u in (0 : ℝ)..(2 * Real.pi), h u * deriv Φ (θ₀ - u)) θ₀ := by
  have hΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hΦ'_per := periodic_deriv_of_periodic (hΦ.differentiable one_ne_zero) hΦ_per
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (2 * Real.pi)) hΦ'.continuousOn
  have hΦ'_bdd : ∀ x : ℝ, ‖deriv Φ x‖ ≤ B := fun x ↦ by
    obtain ⟨y, hy, k, rfl⟩ := exists_mem_Icc_two_pi_add_int_mul x
    rw [hΦ'_per.int_mul k y]; exact hB y hy
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun θ u ↦ h u * Φ (θ - u)) (F' := fun θ u ↦ h u * deriv Φ (θ - u))
    (bound := fun u ↦ ‖h u‖ * B) (s := univ) Filter.univ_mem
    (Eventually.of_forall fun θ ↦ (hh.mul (hΦ.continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((hh.mul (hΦ.continuous.comp (continuous_const.sub continuous_id))).integrableOn_Ioc)
    ((hh.mul (hΦ'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (ae_of_all _ fun u θ _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hΦ'_bdd (θ - u)) (norm_nonneg _))
    ((hh.norm.mul_const B).integrableOn_Ioc)
    (ae_of_all _ fun u θ _ ↦
      ((hΦ.differentiable one_ne_zero (θ - u)).hasDerivAt.comp_sub_const θ u).const_mul (h u))).2

private lemma contDiff_periodic_conv {h : ℝ → ℝ} (hh : Continuous h) :
    ∀ (m : ℕ) {Φ : ℝ → ℝ}, ContDiff ℝ (m + 1) Φ → Function.Periodic Φ (2 * Real.pi) →
      ContDiff ℝ m (fun θ ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), h u * Φ (θ - u))
  | 0, _, hΦ, hper => contDiff_zero.mpr (Differentiable.continuous fun θ ↦
      (hasDerivAt_periodic_conv hh (by simpa using hΦ) hper θ).differentiableAt)
  | m + 1, Φ, hΦ, hper => by
    have hc1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast Nat.le_add_left 1 (m + 1))
    have hd_eq : deriv (fun θ ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), h u * Φ (θ - u)) =
        fun θ ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), h u * deriv Φ (θ - u) :=
      funext fun θ ↦ (hasDerivAt_periodic_conv hh hc1 hper θ).deriv
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun θ ↦ (hasDerivAt_periodic_conv hh hc1 hper θ).differentiableAt, by simp, ?_⟩
    rw [hd_eq]
    have hΦ_succ : ContDiff ℝ ((m + 1 : WithTop ℕ∞) + 1) Φ := by simpa using hΦ
    exact contDiff_periodic_conv hh m (contDiff_succ_iff_deriv.mp hΦ_succ).2.2
      (periodic_deriv_of_periodic (hc1.differentiable one_ne_zero) hper)

private lemma second_deriv_add_self_nonneg_of_trig_subadd {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsub : ∀ θ α : ℝ, 2 * Real.cos α * g θ ≤ g (θ + α) + g (θ - α)) (θ : ℝ) :
    0 ≤ deriv (deriv g) θ + g θ := by
  let φ : ℝ → ℝ := fun α ↦ g (θ + α) + g (θ - α) - 2 * Real.cos α * g θ
  have hφ_c2 : ContDiff ℝ 2 φ := ((hg.comp (contDiff_const.add contDiff_id)).add
    (hg.comp (contDiff_const.sub contDiff_id))).sub
      ((contDiff_const.mul Real.contDiff_cos).mul contDiff_const)
  have hφ_min : ∀ α : ℝ, φ 0 ≤ φ α := fun α ↦ by
    rw [show φ 0 = 0 by simp [φ]; ring]; linarith [hsub θ α]
  have hd_g : Differentiable ℝ g := hg.differentiable (by simp)
  have hd1 : ∀ α : ℝ, HasDerivAt φ
      (deriv g (θ + α) - deriv g (θ - α) + 2 * Real.sin α * g θ) α := fun α ↦ by
    have h1 : HasDerivAt (fun x ↦ g (θ + x)) (deriv g (θ + α)) α :=
      (HasDerivAt.comp α (hd_g (θ + α)).hasDerivAt
        ((hasDerivAt_id α).const_add θ)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun x ↦ g (θ - x)) (-deriv g (θ - α)) α :=
      (HasDerivAt.comp α (hd_g (θ - α)).hasDerivAt
        ((hasDerivAt_const α θ).sub (hasDerivAt_id α))).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x ↦ 2 * Real.cos x * g θ) (-2 * Real.sin α * g θ) α :=
      (((Real.hasDerivAt_cos α).const_mul 2).mul_const (g θ)).congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hφ'_eq : deriv φ = fun α ↦ deriv g (θ + α) - deriv g (θ - α) + 2 * Real.sin α * g θ :=
    funext fun α ↦ (hd1 α).deriv
  have hd_g' : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hd2_0 : HasDerivAt (deriv φ) (2 * (deriv (deriv g) θ + g θ)) 0 := by
    have h1 : HasDerivAt (fun x ↦ deriv g (θ + x)) (deriv (deriv g) θ) 0 :=
      (HasDerivAt.comp (0 : ℝ) (hd_g' (θ + 0)).hasDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add θ)).congr_deriv (by rw [add_zero, mul_one])
    have h2 : HasDerivAt (fun x ↦ deriv g (θ - x)) (-deriv (deriv g) θ) 0 :=
      (HasDerivAt.comp (0 : ℝ) (hd_g' (θ - 0)).hasDerivAt
        ((hasDerivAt_const (0 : ℝ) θ).sub (hasDerivAt_id (0 : ℝ)))).congr_deriv
          (by rw [sub_zero]; ring)
    have h3 : HasDerivAt (fun x ↦ 2 * Real.sin x * g θ) (2 * g θ) 0 :=
      (((Real.hasDerivAt_sin 0).const_mul 2).mul_const (g θ)).congr_deriv
        (by rw [Real.cos_zero]; ring)
    rw [hφ'_eq]; exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_succ_iff_deriv.mp hφ_c2).2.2.continuous_deriv le_rfl
  by_contra hlt; push Not at hlt
  have hneg0 : deriv (deriv φ) 0 < 0 := by linarith [hd2_0.deriv]
  obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp (isOpen_lt hφ''_cont continuous_const) 0 hneg0
  let r : ℝ := η / 2; have hr_pos : 0 < r := half_pos hη_pos
  have hanti1 : StrictAntiOn (deriv φ) (Icc 0 r) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 r)
      ((hφ_c2.continuous_deriv (by decide)).continuousOn) fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hη (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
                     dsimp [r] at ht; linarith [ht.2, hη_pos])
  have hanti2 : StrictAntiOn φ (Icc 0 r) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 r) hφ_c2.continuous.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      have hlt' := hanti1 ⟨le_rfl, hr_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
      rwa [show deriv φ 0 = 0 by rw [hφ'_eq]; simp] at hlt'
  exact absurd (hanti2 ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos) (not_lt.mpr (hφ_min r))

private noncomputable def smoothOrder (r₀ R₀ : ℝ) (n : ℕ) : ℕ :=
  let ε : ℝ := r₀ / (4 * (n : ℝ)); let δ : ℝ := min (ε / (2 * R₀)) 1
  max 1 (Nat.ceil (2048 * Real.pi * R₀ / (ε * δ ^ 3)))

/-- Smooth interior support-function approximation $\widetilde{h}_n(\theta)$ for $K$. -/
noncomputable def smoothSupportFun (K : Set ℂ) (r₀ R₀ : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (1 - 2 / (n : ℝ)) * (∫ u in (0 : ℝ)..(2 * Real.pi),
    convexSupportFun K u * raisedCosKernel (smoothOrder r₀ R₀ n) (θ - u)) + r₀ / (4 * (n : ℝ))

private lemma conv_support_shift_eq (K : Set ℂ) (M : ℕ) (θ : ℝ) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), convexSupportFun K u * raisedCosKernel M (θ - u)) =
      ∫ s in (-Real.pi)..Real.pi, convexSupportFun K (θ - s) * raisedCosKernel M s := by
  let F : ℝ → ℝ := fun s ↦ convexSupportFun K (θ - s) * raisedCosKernel M s
  have hper : Function.Periodic F (2 * Real.pi) := fun s ↦ by
    dsimp only [F]; have hp := periodic_convexSupportFun K (θ - s - 2 * Real.pi)
    rw [show θ - (s + 2 * Real.pi) = θ - s - 2 * Real.pi by ring, ← hp,
      show θ - s - 2 * Real.pi + 2 * Real.pi = θ - s by ring, periodic_raisedCosKernel M s]
  have hsub := intervalIntegral.integral_comp_sub_left F θ (a := 0) (b := 2 * Real.pi)
  have hlhs : (∫ u in (0 : ℝ)..(2 * Real.pi), convexSupportFun K u * raisedCosKernel M (θ - u)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), F (θ - u) :=
    intervalIntegral.integral_congr fun u _ ↦ by dsimp [F]; rw [sub_sub_cancel]
  rw [hlhs, hsub, sub_zero]
  simpa [show θ - 2 * Real.pi + 2 * Real.pi = θ by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq (θ - 2 * Real.pi) (-Real.pi)

/-- For $n \ge 8$, `smoothSupportFun K r₀ R₀ n` is a `C^3` strictly convex support envelope with
curvature lower bound $r_0 / (4n)$ and uniform $O(1 / n)$ comparison to `convexSupportFun K`. -/
theorem isSupportEnvelope_smoothSupportFun {K : Set ℂ} (hK_compact : IsCompact K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ K) (h_out : K ⊆ closedBall (0 : ℂ) R₀) {n : ℕ} (hn : 8 ≤ n) :
    IsSupportEnvelope r₀ R₀ (r₀ / (4 * (n : ℝ))) (smoothSupportFun K r₀ R₀ n) ∧
      ∀ θ : ℝ, convexSupportFun K θ - 2 * R₀ / (n : ℝ) ≤ smoothSupportFun K r₀ R₀ n θ ∧
        smoothSupportFun K r₀ R₀ n θ ≤ convexSupportFun K θ - 3 * r₀ / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hR₀_pos : 0 < R₀ := hr₀.trans hrR
  have hK_ne : K.Nonempty := ⟨0, h_in (mem_closedBall_self hr₀.le)⟩
  let M : ℕ := smoothOrder r₀ R₀ n; have hM1 : 1 ≤ M := le_max_left _ _
  have hh_cont := continuous_convexSupportFun hr₀ h_in h_out
  let g : ℝ → ℝ := fun θ ↦
    ∫ u in (0 : ℝ)..(2 * Real.pi), convexSupportFun K u * raisedCosKernel M (θ - u)
  have hg_shift : ∀ θ, g θ =
      ∫ s in (-Real.pi)..Real.pi, convexSupportFun K (θ - s) * raisedCosKernel M s :=
    conv_support_shift_eq K M
  have hK_per := periodic_raisedCosKernel M
  have hg_c3 : ContDiff ℝ 3 g :=
    contDiff_periodic_conv hh_cont 3 (contDiff_raisedCosKernel M) hK_per
  have hg_c2 : ContDiff ℝ 2 g := hg_c3.of_le (by decide)
  have hg_d1 := hasDerivAt_periodic_conv hh_cont (contDiff_raisedCosKernel M) hK_per
  have hc1_K' : ContDiff ℝ 1 (deriv (raisedCosKernel M)) :=
    (contDiff_succ_iff_deriv.mp (contDiff_raisedCosKernel M (k := 2))).2.2
  have hK'_per := periodic_deriv_of_periodic
    ((contDiff_raisedCosKernel M (k := 1)).differentiable one_ne_zero) hK_per
  have hg_d2 : ∀ θ, HasDerivAt (deriv g) (∫ u in (0 : ℝ)..(2 * Real.pi),
      convexSupportFun K u * deriv (deriv (raisedCosKernel M)) (θ - u)) θ := by
    rw [show deriv g = _ from funext fun θ ↦ (hg_d1 θ).deriv]
    exact hasDerivAt_periodic_conv hh_cont hc1_K' hK'_per
  have hH_c3 : ContDiff ℝ 3 (smoothSupportFun K r₀ R₀ n) :=
    (contDiff_const.mul hg_c3).add contDiff_const
  have hH_per : Function.Periodic (smoothSupportFun K r₀ R₀ n) (2 * Real.pi) := fun θ ↦ by
    dsimp [smoothSupportFun]; congr 2; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show θ + 2 * Real.pi - u = (θ - u) + 2 * Real.pi by ring, hK_per (θ - u)]
  have hK_nn : ∀ s, 0 ≤ raisedCosKernel M s := fun s ↦
    div_nonneg (pow_nonneg (by linarith [Real.neg_one_le_cos s]) (2 * M))
      (lt_of_lt_of_le (by positivity) (raisedCosMass_ge_one_div_two_mul hM1)).le
  have hint_a : ∀ b : ℝ, IntervalIntegrable
      (fun s ↦ convexSupportFun K (b - s) * raisedCosKernel M s) volume (-Real.pi) Real.pi :=
    fun b ↦ ((hh_cont.comp (continuous_const.sub continuous_id)).mul
      (contDiff_raisedCosKernel M (k := 0)).continuous).intervalIntegrable _ _
  have hg_lip : ∀ θ₁ θ₂ : ℝ, |g θ₁ - g θ₂| ≤ R₀ * |θ₁ - θ₂| := fun θ₁ θ₂ ↦ by
    rw [hg_shift θ₁, hg_shift θ₂, ← intervalIntegral.integral_sub (hint_a θ₁) (hint_a θ₂),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (Filter.Eventually.of_forall fun s _ ↦ ?_)
      (((contDiff_raisedCosKernel M (k := 0)).continuous.const_mul
        (R₀ * |θ₁ - θ₂|)).intervalIntegrable _ _)).trans_eq ?_
    · rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn s)]
      have hl := abs_convexSupportFun_sub_le hr₀ h_in h_out (θ₁ - s) (θ₂ - s)
      rw [show (θ₁ - s) - (θ₂ - s) = θ₁ - θ₂ by ring] at hl
      exact mul_le_mul_of_nonneg_right hl (hK_nn s)
    · rw [intervalIntegral.integral_const_mul, integral_raisedCosKernel_neg_pi_pi hM1, mul_one]
  have hg'_le : ∀ θ : ℝ, |deriv g θ| ≤ R₀ := fun θ ↦ by
    have hd : HasDerivAt g (deriv g θ) θ := (hg_d1 θ).congr_deriv (hg_d1 θ).deriv.symm
    refine le_of_tendsto hd.tendsto_slope_zero_right.abs ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    simpa [abs_of_pos ht] using hg_lip (θ + t) θ
  have hlam_nn : 0 ≤ 1 - 2 / (n : ℝ) := by
    have : 2 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le; linarith
  have hlam_le1 : 1 - 2 / (n : ℝ) ≤ 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hn_pos]
  have hd_H : ∀ θ : ℝ, HasDerivAt (smoothSupportFun K r₀ R₀ n)
      ((1 - 2 / (n : ℝ)) * deriv g θ) θ := fun θ ↦
    (((hg_d1 θ).congr_deriv (hg_d1 θ).deriv.symm).const_mul (1 - 2 / (n : ℝ))).add_const _
  have hH'_le : ∀ θ : ℝ, |deriv (smoothSupportFun K r₀ R₀ n) θ| ≤ R₀ := fun θ ↦ by
    rw [(hd_H θ).deriv, abs_mul, abs_of_nonneg hlam_nn]
    exact (mul_le_mul hlam_le1 (hg'_le θ) (abs_nonneg _) zero_le_one).trans_eq (one_mul R₀)
  have hg_subadd : ∀ θ α : ℝ, 2 * Real.cos α * g θ ≤ g (θ + α) + g (θ - α) := fun θ α ↦ by
    rw [hg_shift θ, hg_shift (θ + α), hg_shift (θ - α), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint_a (θ + α)) (hint_a (θ - α))]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((hint_a θ).const_mul _) ((hint_a (θ + α)).add (hint_a (θ - α))) fun s _ ↦ ?_
    have htri := convexSupportFun_trig_subadd hK_compact hK_ne (θ - s) α
    rw [show θ - s + α = θ + α - s by ring, show θ - s - α = θ - α - s by ring] at htri
    linarith [mul_le_mul_of_nonneg_right htri (hK_nn s)]
  have hg_curv := second_deriv_add_self_nonneg_of_trig_subadd hg_c2 hg_subadd
  have hH_curv : ∀ θ : ℝ, r₀ / (4 * (n : ℝ)) ≤
      deriv (deriv (smoothSupportFun K r₀ R₀ n)) θ + smoothSupportFun K r₀ R₀ n θ := fun θ ↦ by
    have hd2_eq : deriv (deriv (smoothSupportFun K r₀ R₀ n)) θ =
        (1 - 2 / (n : ℝ)) * deriv (deriv g) θ := by
      rw [show deriv (smoothSupportFun K r₀ R₀ n) = _ from funext fun x ↦ (hd_H x).deriv]
      exact (((hg_d2 θ).congr_deriv (hg_d2 θ).deriv.symm).const_mul _).deriv
    rw [hd2_eq]; change r₀ / (4 * (n : ℝ)) ≤ (1 - 2 / (n : ℝ)) * deriv (deriv g) θ +
      ((1 - 2 / (n : ℝ)) * g θ + r₀ / (4 * (n : ℝ))); nlinarith [hg_curv θ]
  let ε : ℝ := r₀ / (4 * (n : ℝ)); have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let δ : ℝ := min (ε / (2 * R₀)) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε_pos (by positivity)) zero_lt_one
  have hg_approx : ∀ θ : ℝ, |g θ - convexSupportFun K θ| ≤ ε := fun θ ↦ by
    have hconst : convexSupportFun K θ =
        ∫ s in (-Real.pi)..Real.pi, convexSupportFun K θ * raisedCosKernel M s := by
      rw [intervalIntegral.integral_const_mul, integral_raisedCosKernel_neg_pi_pi hM1, mul_one]
    have hint2 : IntervalIntegrable
        (fun s ↦ convexSupportFun K θ * raisedCosKernel M s) volume (-Real.pi) Real.pi :=
      ((contDiff_raisedCosKernel M (k := 0)).continuous.const_mul _).intervalIntegrable _ _
    rw [hg_shift θ, hconst, ← intervalIntegral.integral_sub (hint_a θ) hint2, ← Real.norm_eq_abs]
    have hint_rhs : IntervalIntegrable
        (fun s ↦ R₀ * (δ * raisedCosKernel M s + 512 / ((M : ℝ) * δ ^ 3)))
        volume (-Real.pi) Real.pi :=
      ((((contDiff_raisedCosKernel M (k := 0)).continuous.const_mul δ).add
        continuous_const).const_mul R₀).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_rhs).trans ?_
    · have hs_abs : |s| ≤ Real.pi := abs_le.mpr ⟨hs.1.le, hs.2⟩
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn s)]
      have hl := abs_convexSupportFun_sub_le hr₀ h_in h_out (θ - s) θ
      rw [show θ - s - θ = -s by ring, abs_neg] at hl
      have hsub_le : |s| * raisedCosKernel M s ≤
          δ * raisedCosKernel M s + 512 / ((M : ℝ) * δ ^ 3) := by
        rcases le_or_gt |s| δ with hs_sm | hs_lg
        · linarith [mul_le_mul_of_nonneg_right hs_sm (hK_nn s),
            (by positivity : 0 ≤ 512 / ((M : ℝ) * δ ^ 3))]
        · have hs_le_pow : |s| ≤ s ^ 4 / δ ^ 3 := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : δ ^ 3 ≤ |s| ^ 3 := pow_le_pow_left₀ hδ_pos.le hs_lg.le 3
            have h4 : |s| * |s| ^ 3 = s ^ 4 := by
              rw [show |s| * |s| ^ 3 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
            linarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg s)]
          have hk4 := pow_four_mul_raisedCosKernel_le hM1 hs_abs
          have hdiv : s ^ 4 / δ ^ 3 * raisedCosKernel M s ≤ 512 / ((M : ℝ) * δ ^ 3) := by
            rw [div_mul_eq_mul_div, mul_comm _ (raisedCosKernel M s)]
            exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans_eq
              (div_div 512 (M : ℝ) (δ ^ 3))
          linarith [mul_le_mul_of_nonneg_right hs_le_pow (hK_nn s), mul_nonneg hδ_pos.le (hK_nn s)]
      exact (mul_le_mul_of_nonneg_right hl (hK_nn s)).trans
        ((mul_assoc R₀ |s| _).symm ▸ mul_le_mul_of_nonneg_left hsub_le hR₀_pos.le)
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (((contDiff_raisedCosKernel M (k := 0)).continuous.const_mul δ).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        integral_raisedCosKernel_neg_pi_pi hM1, mul_one, intervalIntegral.integral_const,
        smul_eq_mul]
      have hM_ge : 2048 * Real.pi * R₀ / (ε * δ ^ 3) ≤ M :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have htail_le :
          R₀ * ((Real.pi - -Real.pi) * (512 / ((M : ℝ) * δ ^ 3))) ≤ ε / 2 := by
        rw [show R₀ * ((Real.pi - -Real.pi) * (512 / ((M : ℝ) * δ ^ 3))) =
            (1024 * Real.pi * R₀) / ((M : ℝ) * δ ^ 3) by ring, div_le_iff₀ (by positivity)]
        nlinarith [(div_le_iff₀ (by positivity)).mp hM_ge]
      have hhead_le : R₀ * δ ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hR₀_pos.le).trans_eq
          (by field_simp [hR₀_pos.ne'])
      linarith
  have hcmp : ∀ θ : ℝ,
      convexSupportFun K θ - 2 * R₀ / (n : ℝ) ≤ smoothSupportFun K r₀ R₀ n θ ∧
      smoothSupportFun K r₀ R₀ n θ ≤ convexSupportFun K θ - 3 * r₀ / (2 * (n : ℝ)) := fun θ ↦ by
    have hb := convexSupportFun_bounds hr₀ h_in h_out θ; have ha := abs_le.mp (hg_approx θ)
    change _ ≤ (1 - 2 / (n : ℝ)) * g θ + ε ∧ (1 - 2 / (n : ℝ)) * g θ + ε ≤ _
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (by linarith [ha.1] : convexSupportFun K θ - ε ≤ g θ)
        hlam_nn
      have h2 : 2 / (n : ℝ) * convexSupportFun K θ ≤ 2 * R₀ / (n : ℝ) := by
        rw [div_mul_eq_mul_div]; gcongr; exact hb.2
      linarith [(by positivity : 0 ≤ 2 / (n : ℝ) * ε)]
    · have h1 := mul_le_mul_of_nonneg_left (by linarith [ha.2] : g θ ≤ convexSupportFun K θ + ε)
        hlam_nn
      have h2 : 2 * r₀ / (n : ℝ) ≤ 2 / (n : ℝ) * convexSupportFun K θ := by
        rw [div_mul_eq_mul_div]; gcongr; exact hb.1
      have h2ε : 2 * ε = r₀ / (2 * (n : ℝ)) := by dsimp [ε]; ring
      have h4 : 2 * r₀ / (n : ℝ) - r₀ / (2 * (n : ℝ)) = 3 * r₀ / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']; ring
      linarith [(by positivity : 0 ≤ 2 / (n : ℝ) * ε)]
  refine ⟨isSupportEnvelope_iff.mpr ⟨hH_c3, hH_per, fun θ ↦ ?_, fun θ ↦ ?_, hH'_le, hH_curv⟩, hcmp⟩
  · have hb := (convexSupportFun_bounds hr₀ h_in h_out θ).1
    have ha := (abs_le.mp (hg_approx θ)).1
    have hlam_lo : (3 / 4 : ℝ) ≤ 1 - 2 / (n : ℝ) := by
      have : 2 / (n : ℝ) ≤ 2 / 8 := by gcongr
      linarith
    change r₀ / 2 ≤ (1 - 2 / (n : ℝ)) * g θ + ε; nlinarith [hε_pos]
  · exact ((hcmp θ).2.trans (sub_le_self _ (by positivity))).trans
      (convexSupportFun_bounds hr₀ h_in h_out θ).2

/-! ### 4. Support-Envelope Curve and Interior Domain Topology -/

/-- Support-envelope boundary curve $\gamma(\theta) = (H(\theta) + i H'(\theta)) e^{i\theta}$. -/
noncomputable def supportEnvelopeCurve (H : ℝ → ℝ) (θ : ℝ) : ℂ :=
  ((H θ : ℂ) + ((deriv H θ : ℝ) : ℂ) * I) * Complex.exp ((θ : ℂ) * I)

/-- Definitional formula for `supportEnvelopeCurve`. -/
theorem supportEnvelopeCurve_def (H : ℝ → ℝ) (θ : ℝ) : supportEnvelopeCurve H θ =
    ((H θ : ℂ) + ((deriv H θ : ℝ) : ℂ) * I) * Complex.exp ((θ : ℂ) * I) := by rfl

/-- Open convex interior domain $\Omega_H = \{z \in \mathbb{C} \mid \forall \varphi,\;
\mathrm{Re}(z e^{-i\varphi}) < H(\varphi)\}$. -/
def supportEnvelopeDomain (H : ℝ → ℝ) : Set ℂ :=
  {z : ℂ | ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re < H φ}

@[simp, grind =] theorem mem_supportEnvelopeDomain_iff {H : ℝ → ℝ} {z : ℂ} :
    z ∈ supportEnvelopeDomain H ↔ ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re < H φ := by rfl

section EnvelopeGeometry
variable {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}

/-- Periodicity of `supportEnvelopeCurve H`. -/
theorem periodic_supportEnvelopeCurve (hH : IsSupportEnvelope r₀ R₀ δ H) :
    Function.Periodic (supportEnvelopeCurve H) (2 * Real.pi) := fun θ ↦ by
  obtain ⟨hc3, hper, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
  have hd_per := periodic_deriv_of_periodic (hc3.differentiable (by simp)) hper
  rw [supportEnvelopeCurve_def, supportEnvelopeCurve_def, hper θ, hd_per θ]
  congr 1; exact periodic_unitExp θ

/-- `C^2` smoothness of `supportEnvelopeCurve H`. -/
theorem contDiff_supportEnvelopeCurve (hH : IsSupportEnvelope r₀ R₀ δ H) :
    ContDiff ℝ 2 (supportEnvelopeCurve H) := by
  obtain ⟨hc3, _, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
  have hc2_H' : ContDiff ℝ 2 (deriv H) := (contDiff_succ_iff_deriv (n := 2) |>.mp hc3).2.2
  exact ((Complex.ofRealCLM.contDiff.comp (hc3.of_le (by decide))).add
    ((Complex.ofRealCLM.contDiff.comp hc2_H').mul contDiff_const)).mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)

/-- Explicit tangent formula $\gamma'(\theta) = i (H(\theta) + H''(\theta)) e^{i\theta}$. -/
theorem hasDerivAt_supportEnvelopeCurve (hH : IsSupportEnvelope r₀ R₀ δ H) (θ : ℝ) :
    HasDerivAt (supportEnvelopeCurve H)
      (I * ((H θ + deriv (deriv H) θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) θ := by
  obtain ⟨hc3, _, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
  have hc2_H' : ContDiff ℝ 2 (deriv H) := (contDiff_succ_iff_deriv (n := 2) |>.mp hc3).2.2
  have hdH := (hc3.differentiable (by simp) θ).hasDerivAt.ofReal_comp
  have hdH' := (hc2_H'.differentiable (by simp) θ).hasDerivAt.ofReal_comp
  refine ((hdH.add (hdH'.mul_const I)).mul (hasDerivAt_unitExp θ) :
      HasDerivAt (supportEnvelopeCurve H) _ θ).congr_deriv ?_
  dsimp [unitExp]; push_cast
  linear_combination (((deriv H θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.I_mul_I

/-- Derivative formula for `supportEnvelopeCurve H`. -/
theorem deriv_supportEnvelopeCurve (hH : IsSupportEnvelope r₀ R₀ δ H) (θ : ℝ) :
    deriv (supportEnvelopeCurve H) θ =
      I * ((H θ + deriv (deriv H) θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) :=
  (hasDerivAt_supportEnvelopeCurve hH θ).deriv

/-- Second-derivative quotient identity $\mathrm{Im}(\gamma''(\theta) / \gamma'(\theta)) = 1$. -/
theorem im_deriv_deriv_div_deriv_supportEnvelopeCurve (hH : IsSupportEnvelope r₀ R₀ δ H)
    (hδ : 0 < δ) (θ : ℝ) :
    (deriv (deriv (supportEnvelopeCurve H)) θ / deriv (supportEnvelopeCurve H) θ).im = 1 := by
  obtain ⟨hc3, _, _, _, _, hcurv⟩ := isSupportEnvelope_iff.mp hH
  have hc2_H' : ContDiff ℝ 2 (deriv H) := (contDiff_succ_iff_deriv (n := 2) |>.mp hc3).2.2
  have hc1_H'' : ContDiff ℝ 1 (deriv (deriv H)) :=
    (contDiff_succ_iff_deriv (n := 1) |>.mp hc2_H').2.2
  have hd_R : HasDerivAt (fun t ↦ ((H t + deriv (deriv H) t : ℝ) : ℂ))
      ((deriv H θ + deriv (deriv (deriv H)) θ : ℝ) : ℂ) θ :=
    ((hc3.differentiable (by simp) θ).hasDerivAt.add
      (hc1_H''.differentiable one_ne_zero θ).hasDerivAt).ofReal_comp
  have hd2 : HasDerivAt (deriv (supportEnvelopeCurve H))
      ((I * ((deriv H θ + deriv (deriv (deriv H)) θ : ℝ) : ℂ) -
        ((H θ + deriv (deriv H) θ : ℝ) : ℂ)) * unitExp θ) θ := by
    rw [funext (deriv_supportEnvelopeCurve hH)]
    refine ((hd_R.const_mul I).mul (hasDerivAt_unitExp θ)).congr_deriv ?_
    dsimp [unitExp]; linear_combination
      (((H θ + deriv (deriv H) θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.I_mul_I
  let R : ℝ := H θ + deriv (deriv H) θ
  let R' : ℝ := deriv H θ + deriv (deriv (deriv H)) θ
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [R]; linarith [hcurv θ])
  have hu_ne : unitExp θ ≠ 0 := Complex.exp_ne_zero _
  rw [hd2.deriv, deriv_supportEnvelopeCurve hH θ, ← unitExp]
  have hq : ((I * (R' : ℂ) - (R : ℂ)) * unitExp θ) / (I * (R : ℂ) * unitExp θ) =
      ((R' / R : ℝ) : ℂ) + I := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hR_ne) hu_ne)]
    have hdiv : ((R' / R : ℝ) : ℂ) * (R : ℂ) = (R' : ℂ) := by
      push_cast; exact div_mul_cancel₀ _ hR_ne
    linear_combination -(I * unitExp θ) * hdiv - ((R : ℂ) * unitExp θ) * Complex.I_mul_I
  rw [hq]; simp

/-- Speed identity $\|\gamma'(\theta)\| = H(\theta) + H''(\theta)$ when $\delta > 0$. -/
theorem norm_deriv_supportEnvelopeCurve (hH : IsSupportEnvelope r₀ R₀ δ H) (hδ : 0 < δ) (θ : ℝ) :
    ‖deriv (supportEnvelopeCurve H) θ‖ = H θ + deriv (deriv H) θ := by
  have hcurv := (isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ
  rw [deriv_supportEnvelopeCurve hH θ, norm_mul, norm_mul, norm_I, one_mul, ← unitExp,
    norm_unitExp, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- Radial bounds $r_0 / 2 \le \|\gamma(\theta)\| \le 2 R_0$ when $0 < r_0$. -/
theorem norm_supportEnvelopeCurve_bounds (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (θ : ℝ) :
    r₀ / 2 ≤ ‖supportEnvelopeCurve H θ‖ ∧ ‖supportEnvelopeCurve H θ‖ ≤ 2 * R₀ := by
  obtain ⟨_, _, hlo, hhi, hd_hi, _⟩ := isSupportEnvelope_iff.mp hH
  rw [supportEnvelopeCurve_def, norm_mul, ← unitExp, norm_unitExp, mul_one]
  refine ⟨(hlo θ).trans ((by simp : H θ ≤ (((H θ : ℂ) + ((deriv H θ : ℝ) : ℂ) * I)).re).trans
    (Complex.re_le_norm _)), (norm_add_le _ _).trans ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hlo θ]), norm_mul, norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]; linarith [hhi θ, hd_hi θ]

/-- Duhamel support-chord inequality $H(\varphi) - \mathrm{Re}(\gamma(\theta) e^{-i\varphi}) \ge
\delta (1 - \cos(\varphi - \theta))$. -/
theorem sub_re_supportEnvelopeCurve_ge (hH : IsSupportEnvelope r₀ R₀ δ H) (θ φ : ℝ) :
    δ * (1 - Real.cos (φ - θ)) ≤
      H φ - (supportEnvelopeCurve H θ * Complex.exp (-((φ : ℂ) * I))).re := by
  obtain ⟨hc3, hper, _, _, _, hcurv⟩ := isSupportEnvelope_iff.mp hH
  obtain ⟨y, hy, k, hy_eq⟩ := exists_mem_Icc_two_pi_add_int_mul (φ - θ + Real.pi)
  let φ' : ℝ := φ - k * (2 * Real.pi)
  have hφ_eq : φ = φ' + k * (2 * Real.pi) := by dsimp [φ']; ring
  have hd_eq : φ' - θ = y - Real.pi := by dsimp [φ']; linarith
  rw [hφ_eq, hper.int_mul k φ', periodic_exp_neg_mul_I φ' k,
    show φ' + k * (2 * Real.pi) - θ = (φ' - θ) + k * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]
  let g : ℝ → ℝ := fun s ↦ (supportEnvelopeCurve H s * Complex.exp (-((φ' : ℂ) * I))).re
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g ((H s + deriv (deriv H) s) * Real.sin (φ' - s)) s := fun s ↦ by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_supportEnvelopeCurve hH s).mul_const (Complex.exp (-((φ' : ℂ) * I))))
    refine (hre : HasDerivAt g _ s).congr_deriv ?_
    change (I * ((H s + deriv (deriv H) s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * I) *
      Complex.exp (-((φ' : ℂ) * I))).re = _
    rw [mul_assoc (I * _), ← Complex.exp_add,
      show (s : ℂ) * I + -((φ' : ℂ) * I) = ((s - φ' : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show s - φ' = -(φ' - s) by ring, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re,
      Complex.neg_im]; ring
  have hg_φ' : g φ' = H φ' := by
    dsimp [g, supportEnvelopeCurve]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; simp
  have hH''_cont : Continuous (deriv (deriv H)) := (contDiff_succ_iff_deriv.mp
    (hc3.of_le (by decide) : ContDiff ℝ 2 H)).2.2.continuous_deriv le_rfl
  have hint_d : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ (H s + deriv (deriv H) s) * Real.sin (φ' - s)) volume a b :=
    fun a b ↦ ((hc3.continuous.add hH''_cont).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id))).intervalIntegrable a b
  have hftc : H φ' - g θ = ∫ s in θ..φ', (H s + deriv (deriv H) s) * Real.sin (φ' - s) := by
    rw [← hg_φ']
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) (hint_d θ φ')).symm
  have hsin_int : ∫ s in θ..φ', δ * Real.sin (φ' - s) = δ * (1 - Real.cos (φ' - θ)) := by
    have hd_s : ∀ s : ℝ, HasDerivAt (fun t ↦ δ * Real.cos (φ' - t)) (δ * Real.sin (φ' - s)) s :=
      fun s ↦ (HasDerivAt.comp s (Real.hasDerivAt_cos (φ' - s))
        ((hasDerivAt_const s φ').sub (hasDerivAt_id s))).const_mul δ |>.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_s s)
      (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).const_mul
        δ).intervalIntegrable θ φ'), sub_self, Real.cos_zero]; ring
  change δ * (1 - Real.cos (φ' - θ)) ≤ H φ' - g θ; rw [hftc, ← hsin_int]
  rcases le_total θ φ' with hle | hge
  · refine intervalIntegral.integral_mono_on hle
      (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).const_mul
        δ).intervalIntegrable _ _) (hint_d θ φ') fun s hs ↦
      mul_le_mul_of_nonneg_right (by linarith [hcurv s])
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2] : 0 ≤ φ' - s)
          (by linarith [hs.1, hy.2, hd_eq] : φ' - s ≤ Real.pi))
  · rw [intervalIntegral.integral_symm φ' θ,
      intervalIntegral.integral_symm φ' θ (f := fun s ↦ (H s + deriv (deriv H) s) * _),
      neg_le_neg_iff]
    refine intervalIntegral.integral_mono_on hge (hint_d φ' θ)
      (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).const_mul
        δ).intervalIntegrable _ _) fun s hs ↦ ?_
    have hsin_nn : 0 ≤ Real.sin (s - φ') := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hs.1] : 0 ≤ s - φ') (by linarith [hs.2, hy.1, hd_eq] : s - φ' ≤ Real.pi)
    have hsin_np : Real.sin (φ' - s) ≤ 0 := by
      rw [show φ' - s = -(s - φ') by ring, Real.sin_neg]; linarith
    nlinarith [hcurv s]

/-- Injectivity of `supportEnvelopeCurve H` on `[0, 2π)`. -/
theorem injOn_supportEnvelopeCurve_Ico (hH : IsSupportEnvelope r₀ R₀ δ H) (hδ : 0 < δ) :
    InjOn (supportEnvelopeCurve H) (Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have h1 := sub_re_supportEnvelopeCurve_ge hH θ₂ θ₁
  have hre_self : (supportEnvelopeCurve H θ₁ * Complex.exp (-((θ₁ : ℂ) * I))).re = H θ₁ := by
    rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      mul_one]; simp
  rw [← heq, hre_self, sub_self] at h1
  have hcos1 : Real.cos (θ₁ - θ₂) = 1 := le_antisymm (Real.cos_le_one _) (by nlinarith)
  by_contra hne
  have hpos : 0 < |θ₁ - θ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt : |θ₁ - θ₂| < 2 * Real.pi :=
    abs_lt.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₂.1, hθ₁.2]⟩
  have hc : Real.cos |θ₁ - θ₂| = 1 := by
    rcases le_total 0 (θ₁ - θ₂) with h0 | h0
    · rwa [abs_of_nonneg h0]
    · rwa [abs_of_nonpos h0, Real.cos_neg]
  have h2 := Real.cos_two_mul' (|θ₁ - θ₂| / 2)
  rw [show 2 * (|θ₁ - θ₂| / 2) = |θ₁ - θ₂| by ring, hc, Real.cos_sq'] at h2
  have hsin0 : Real.sin (|θ₁ - θ₂| / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (|θ₁ - θ₂| / 2))]
  exact absurd hsin0 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

private noncomputable def supportExcess (H : ℝ → ℝ) (z : ℂ) : ℝ :=
  sSup ((fun φ : ℝ ↦ (z * Complex.exp (-((φ : ℂ) * I))).re - H φ) '' Icc 0 (2 * Real.pi))

private lemma supportExcess_properties (hH : IsSupportEnvelope r₀ R₀ δ H) :
    Continuous (supportExcess H) ∧ ∀ z : ℂ, ∃ θ₀ ∈ Icc 0 (2 * Real.pi),
      supportExcess H z = (z * Complex.exp (-((θ₀ : ℂ) * I))).re - H θ₀ ∧
      ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re - H φ ≤ supportExcess H z := by
  obtain ⟨hc3, hper, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := nonempty_Icc.mpr Real.two_pi_pos.le
  have hcont_q : ∀ z : ℂ, Continuous fun φ : ℝ ↦ (z * Complex.exp (-((φ : ℂ) * I))).re - H φ :=
    fun z ↦ (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg))).sub
        hc3.continuous
  have hex : ∀ z : ℂ, ∃ θ₀ ∈ Icc 0 (2 * Real.pi),
      supportExcess H z = (z * Complex.exp (-((θ₀ : ℂ) * I))).re - H θ₀ ∧
      ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re - H φ ≤ supportExcess H z := fun z ↦ by
    obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hcont_q z).continuousOn
    have hs : supportExcess H z = (z * Complex.exp (-((θ₀ : ℂ) * I))).re - H θ₀ :=
      le_antisymm (csSup_le (hne.image _) fun _ ⟨φ, hφ, hEq⟩ ↦ hEq ▸ isMaxOn_iff.mp hmax φ hφ)
        (le_csSup (isCompact_Icc.image (hcont_q z)).bddAbove ⟨θ₀, hθ₀, rfl⟩)
    refine ⟨θ₀, hθ₀, hs, fun φ ↦ ?_⟩
    obtain ⟨φ₀, hφ₀, k, rfl⟩ := exists_mem_Icc_two_pi_add_int_mul φ
    rw [periodic_exp_neg_mul_I φ₀ k, hper.int_mul k φ₀]
    exact le_csSup (isCompact_Icc.image (hcont_q z)).bddAbove ⟨φ₀, hφ₀, rfl⟩
  refine ⟨Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ ?_⟩, hex⟩
  have hle : ∀ a b : ℂ, supportExcess H a - supportExcess H b ≤ ‖a - b‖ := fun a b ↦ by
    obtain ⟨θ₀, _, hEq, _⟩ := hex a; have hb := (hex b).choose_spec.2.2 θ₀
    have hd : (a * Complex.exp (-((θ₀ : ℂ) * I))).re - (b * Complex.exp (-((θ₀ : ℂ) * I))).re ≤
        ‖a - b‖ := by
      rw [← Complex.sub_re, ← sub_mul]
      exact (Complex.re_le_norm _).trans (by rw [norm_mul, ← unitExp_neg, norm_unitExp, mul_one])
    linarith
  rw [Real.dist_eq]
  exact (abs_sub_le_iff.mpr ⟨hle w z, norm_sub_rev w z ▸ hle z w⟩).trans_lt
    (by simpa [dist_eq_norm] using hw)

/-- Openness of `supportEnvelopeDomain H`. -/
theorem isOpen_supportEnvelopeDomain (hH : IsSupportEnvelope r₀ R₀ δ H) :
    IsOpen (supportEnvelopeDomain H) := by
  obtain ⟨hcont, hex⟩ := supportExcess_properties hH
  have heq : supportEnvelopeDomain H = {z : ℂ | supportExcess H z < 0} := Set.ext fun z ↦ by
    obtain ⟨θ₀, _, hEq, hall⟩ := hex z; rw [mem_supportEnvelopeDomain_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ by linarith [hEq, hz θ₀], fun hlt φ ↦ by linarith [hall φ]⟩
  rw [heq]; exact isOpen_lt hcont continuous_const

/-- Convexity of `supportEnvelopeDomain H`. -/
theorem convex_supportEnvelopeDomain (H : ℝ → ℝ) : Convex ℝ (supportEnvelopeDomain H) := by
  intro x hx y hy a b ha hb hab φ
  have hsplit : (a • x + b • y) * Complex.exp (-((φ : ℂ) * I)) =
      (a : ℂ) * (x * Complex.exp (-((φ : ℂ) * I))) +
        (b : ℂ) * (y * Complex.exp (-((φ : ℂ) * I))) := by
    simp [Complex.real_smul]; ring
  rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy φ
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx φ) ha_pos)
      (mul_le_mul_of_nonneg_left (hy φ).le hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Origin membership $0 \in \Omega_H$ when $0 < r_0$. -/
theorem zero_mem_supportEnvelopeDomain (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) :
    (0 : ℂ) ∈ supportEnvelopeDomain H := fun φ ↦ by
  simp; linarith [(isSupportEnvelope_iff.mp hH).2.2.1 φ]

/-- Explicit closure characterization of `supportEnvelopeDomain H`. -/
theorem closure_supportEnvelopeDomain_eq (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) :
    closure (supportEnvelopeDomain H) =
      {z : ℂ | ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re ≤ H φ} := by
  obtain ⟨hcont, hex⟩ := supportExcess_properties hH
  have heq : {z : ℂ | ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re ≤ H φ} =
      {z : ℂ | supportExcess H z ≤ 0} := Set.ext fun z ↦ by
    obtain ⟨θ₀, _, hEq, hall⟩ := hex z; simp only [Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ by linarith [hEq, hz θ₀], fun hle φ ↦ by linarith [hall φ]⟩
  rw [heq]; apply le_antisymm
  · refine closure_minimal (fun z hz ↦ ?_) (isClosed_le hcont continuous_const)
    obtain ⟨θ₀, _, hEq, _⟩ := hex z
    rw [Set.mem_ofPred_eq]; linarith [hEq, mem_supportEnvelopeDomain_iff.mp hz θ₀]
  · intro z hz; rw [Set.mem_ofPred_eq] at hz; rw [Metric.mem_closure_iff]; intro ε hε
    let t : ℝ := max (1 / 2) (1 - ε / (2 * (‖z‖ + 1)))
    have ht_lt1 : t < 1 := max_lt (by norm_num) (sub_lt_self 1 (by positivity))
    refine ⟨(t : ℂ) * z, fun φ ↦ ?_, ?_⟩
    · rw [mul_assoc, Complex.re_ofReal_mul]
      have hle : (z * Complex.exp (-((φ : ℂ) * I))).re ≤ H φ := by
        linarith [(hex z).choose_spec.2.2 φ, hz]
      have hH_pos : 0 < H φ := lt_of_lt_of_le (half_pos hr₀) ((isSupportEnvelope_iff.mp hH).2.2.1 φ)
      have ht_nn : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
      nlinarith
    · rw [dist_eq_norm, show z - (t : ℂ) * z = ((1 - t : ℝ) : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt1.le)]
      have h1mt : 1 - t ≤ ε / (2 * (‖z‖ + 1)) := by
        linarith [le_max_right (1 / 2) (1 - ε / (2 * (‖z‖ + 1)))]
      exact (mul_le_mul_of_nonneg_right h1mt (norm_nonneg z)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg z])

/-- Containment of `closure (supportEnvelopeDomain H)` in `closedBall 0 R₀`. -/
theorem closure_supportEnvelopeDomain_subset_closedBall (hH : IsSupportEnvelope r₀ R₀ δ H)
    (hr₀ : 0 < r₀) : closure (supportEnvelopeDomain H) ⊆ closedBall (0 : ℂ) R₀ := by
  rw [closure_supportEnvelopeDomain_eq hH hr₀]; intro z hz; rw [mem_closedBall_zero_iff]
  have hm : z * Complex.exp (-((z.arg : ℂ) * I)) = (‖z‖ : ℂ) := by
    calc z * Complex.exp (-((z.arg : ℂ) * I))
        = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I)) * Complex.exp (-((z.arg : ℂ) * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnorm : (z * Complex.exp (-((z.arg : ℂ) * I))).re = ‖z‖ := by rw [hm, Complex.ofReal_re]
  exact hnorm ▸ (hz z.arg).trans ((isSupportEnvelope_iff.mp hH).2.2.2.1 z.arg)

/-- Regularity `interior (closure Ω_H) = Ω_H`. -/
theorem interior_closure_supportEnvelopeDomain (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) :
    interior (closure (supportEnvelopeDomain H)) = supportEnvelopeDomain H := by
  apply le_antisymm
  · intro z hz φ
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    rw [closure_supportEnvelopeDomain_eq hH hr₀] at hr_sub
    have hw : z + ((r / 2 : ℝ) : ℂ) * unitExp φ ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_unitExp, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]; exact half_lt_self hr_pos
    have hle := interior_subset (hr_sub hw) φ; rw [add_mul, Complex.add_re] at hle
    have h1 : (((r / 2 : ℝ) : ℂ) * unitExp φ * Complex.exp (-((φ : ℂ) * I))).re = r / 2 := by
      dsimp [unitExp]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
        Complex.ofReal_re]
    linarith
  · exact interior_maximal subset_closure (isOpen_supportEnvelopeDomain hH)

/-- Boundary identification `frontier Ω_H = supportEnvelopeCurve H '' Icc 0 (2 * π)`. -/
theorem frontier_supportEnvelopeDomain_eq_image (hH : IsSupportEnvelope r₀ R₀ δ H)
    (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    frontier (supportEnvelopeDomain H) = supportEnvelopeCurve H '' Icc 0 (2 * Real.pi) := by
  rw [(isOpen_supportEnvelopeDomain hH).frontier_eq]
  obtain ⟨_, hex⟩ := supportExcess_properties hH
  ext z; constructor
  · rintro ⟨hz_cl, hz_not⟩; rw [closure_supportEnvelopeDomain_eq hH hr₀] at hz_cl
    obtain ⟨θ₀, hθ₀, hEq, hall⟩ := hex z
    have hex0 : supportExcess H z = 0 := le_antisymm (by linarith [hEq, hz_cl θ₀])
      (not_lt.mp fun hlt ↦ hz_not fun φ ↦ by linarith [hall φ])
    let q : ℝ → ℝ := fun φ ↦ (z * Complex.exp (-((φ : ℂ) * I))).re - H φ
    have hloc_max : IsLocalMax q θ₀ := Filter.Eventually.of_forall fun φ ↦ by
      dsimp [q]; linarith [hz_cl φ, hEq, hex0]
    have hd_q := (hasDerivAt_re_mul_exp_neg z θ₀).sub
      ((isSupportEnvelope_iff.mp hH).1.differentiable (by simp) θ₀).hasDerivAt
    have him_eq : (z * Complex.exp (-((θ₀ : ℂ) * I))).im = deriv H θ₀ := by
      linarith [hd_q.deriv.symm.trans hloc_max.deriv_eq_zero]
    have hre_eq : (z * Complex.exp (-((θ₀ : ℂ) * I))).re = H θ₀ := by linarith [hEq, hex0]
    have hz_mul : z * Complex.exp (-((θ₀ : ℂ) * I)) = (H θ₀ : ℂ) + ((deriv H θ₀ : ℝ) : ℂ) * I :=
      Complex.ext (by simp [hre_eq]) (by simp [him_eq])
    refine ⟨θ₀, hθ₀, ?_⟩
    calc supportEnvelopeCurve H θ₀
        = (z * Complex.exp (-((θ₀ : ℂ) * I))) * Complex.exp ((θ₀ : ℂ) * I) := by
          rw [supportEnvelopeCurve_def, hz_mul]
      _ = z := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · rintro ⟨θ, _, rfl⟩; rw [closure_supportEnvelopeDomain_eq hH hr₀]
    refine ⟨fun φ ↦ ?_, fun hmem ↦ ?_⟩
    · have h1 := sub_re_supportEnvelopeCurve_ge hH θ φ
      have h2 := mul_nonneg hδ.le (sub_nonneg.mpr (Real.cos_le_one (φ - θ)))
      linarith
    · have hlt := hmem θ
      rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one] at hlt; simp at hlt

/-- Every boundary point $\gamma(\theta)$ lies in `frontier (supportEnvelopeDomain H)`. -/
theorem supportEnvelopeCurve_mem_frontier (hH : IsSupportEnvelope r₀ R₀ δ H)
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (θ : ℝ) :
    supportEnvelopeCurve H θ ∈ frontier (supportEnvelopeDomain H) := by
  rw [frontier_supportEnvelopeDomain_eq_image hH hr₀ hδ]
  obtain ⟨θ₀, hθ₀, k, rfl⟩ := exists_mem_Icc_two_pi_add_int_mul θ
  exact ⟨θ₀, hθ₀, ((periodic_supportEnvelopeCurve hH).int_mul k θ₀).symm⟩

end EnvelopeGeometry

end Papers.arxiv_2210_09567
