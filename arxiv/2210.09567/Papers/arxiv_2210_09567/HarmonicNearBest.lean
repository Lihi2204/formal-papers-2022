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

public import Papers.arxiv_2210_09567.HarmonicDoubleLayer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Hom.Basic

/-!
# Near-Best Harmonic Polynomial Approximation on Compact Convex Sets

This module proves Theorem 4 (`\label{th2}`) of `arXiv:2210.09567v1` under standard Lean axioms:
1. Uniform $k_0$-step Dobrushin oscillation contraction `exists_dlOperator_dobrushin_contraction`
   and iterated oscillation decay `abs_iterate_dlOperator_sub_le` for the double-layer boundary
   operator `dlOperator H`, with constants $(k_0, \eta_0)$ depending solely on $(r_0, R_0)$.
2. Explicit finite Neumann series construction of the double-layer boundary density on smooth
   interior convex envelopes, paired with Shirokov's squared-needle Cauchy kernel polynomials,
   establishing `exists_nearBestHarmonicPolySeq_convex`.
3. Concrete non-vacuity witness `nonvacuous_exists_nearBestHarmonicPolySeq_convex` on the closed
   unit disk $\overline{D}(0, 1)$ with $u(z) = \mathrm{Re}((z - 2)^{-1})$.

## Main declarations

* `Papers.«arxiv-2210.09567».exists_dlOperator_dobrushin_contraction`,
  `Papers.«arxiv-2210.09567».abs_iterate_dlOperator_sub_le`.
* `Papers.«arxiv-2210.09567».exists_nearBestHarmonicPolySeq_convex`,
  `Papers.«arxiv-2210.09567».nonvacuous_exists_nearBestHarmonicPolySeq_convex`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 3, Theorem 4 (`\label{th2}`, lines 314--322): `exists_nearBestHarmonicPolySeq_convex`.

-/

public section

namespace Papers.arxiv_2210_09567

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Polynomial Set Topology
open scoped Real

/-! ### 1. Uniform Dobrushin Contraction of the Boundary Double-Layer Operator -/

private lemma exists_mem_Icc_neg_pi_pi_shift (x : ℝ) :
    ∃ y ∈ Icc (-Real.pi) Real.pi, ∃ k : ℤ, x = y + k * (2 * Real.pi) := by
  let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  refine ⟨x - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
  · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((x + Real.pi) / (2 * Real.pi)))
    linarith
  · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi)))
    linarith

private lemma periodic_exists_min_max_vals {f : ℝ → ℝ} (hf_c : Continuous f)
    (hf_p : Function.Periodic f (2 * Real.pi)) :
    ∃ θ_min θ_max : ℝ, ∀ θ : ℝ, f θ_min ≤ f θ ∧ f θ ≤ f θ_max := by
  obtain ⟨θ_min, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hf_c.continuousOn
  obtain ⟨θ_max, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hf_c.continuousOn
  refine ⟨θ_min, θ_max, fun θ ↦ ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let y : ℝ := θ - k * (2 * Real.pi)
  have hy0 : 0 ≤ y := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp [y]; linarith
  have hy2 : y ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    dsimp [y]; linarith
  have hθ_eq : θ = y + k * (2 * Real.pi) := by dsimp [y]; ring
  rw [hθ_eq, hf_p.int_mul k y]
  exact ⟨isMinOn_iff.mp hmin y ⟨hy0, hy2⟩, isMaxOn_iff.mp hmax y ⟨hy0, hy2⟩⟩

private lemma dlDensity_lower_bound_polar {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hrR : r₀ < R₀) (hδ : 0 < δ)
    (θ φ : ℝ) (hcos : Real.cos (Real.arcsin (r₀ / (4 * R₀))) ≤
      Real.cos (supportEnvelopePolarAngle H θ - supportEnvelopePolarAngle H φ - Real.pi)) :
    (r₀ ^ 2 / (64 * Real.pi * R₀ ^ 2)) *
      (H θ * (H θ + deriv (deriv H) θ) / ‖supportEnvelopeCurve H θ‖ ^ 2) ≤
      dlDensity H θ (supportEnvelopeCurve H φ) := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  let c_ang : ℝ := r₀ / (4 * R₀)
  have hc_pos : 0 < c_ang := by dsimp [c_ang]; positivity
  have hc_lt1 : c_ang < 1 := by dsimp [c_ang]; rw [div_lt_one (by positivity)]; linarith
  let δ₁ : ℝ := Real.arcsin c_ang
  have hsin_δ : Real.sin δ₁ = c_ang := Real.sin_arcsin (by linarith) hc_lt1.le
  have hcos_δ_pos : 0 < Real.cos δ₁ := by
    dsimp [δ₁]; rw [Real.cos_arcsin]; exact Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨_, hψ_pol, _, _, _⟩ := supportEnvelopePolarAngle_properties hH hr₀ hδ
  have hre_polar : ∀ t s : ℝ,
      (supportEnvelopeCurve H t * Complex.exp (-((s : ℂ) * I))).re =
        ‖supportEnvelopeCurve H t‖ * Real.cos (supportEnvelopePolarAngle H t - s) := fun t s ↦ by
    conv_lhs => rw [hψ_pol t]
    rw [mul_assoc, ← Complex.exp_add,
      show (supportEnvelopePolarAngle H t : ℂ) * I + -((s : ℂ) * I) =
        ((supportEnvelopePolarAngle H t - s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hre_self :
      H θ = ‖supportEnvelopeCurve H θ‖ * Real.cos (supportEnvelopePolarAngle H θ - θ) := by
    have h1 := hre_polar θ θ
    have h2 : (supportEnvelopeCurve H θ * Complex.exp (-((θ : ℂ) * I))).re = H θ := by
      rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]; simp
    linarith
  have hγθ_lo := (norm_supportEnvelopeCurve_bounds hH hr₀ θ).1
  have hγθ_hi := (norm_supportEnvelopeCurve_bounds hH hr₀ θ).2
  have hγφ_hi := (norm_supportEnvelopeCurve_bounds hH hr₀ φ).2
  have hHθ_lo : r₀ / 2 ≤ H θ := (isSupportEnvelope_iff.mp hH).2.2.1 θ
  have hcos_α : Real.sin δ₁ ≤ Real.cos (supportEnvelopePolarAngle H θ - θ) := by
    rw [hsin_δ]; dsimp [c_ang]
    have hpos_n : 0 < ‖supportEnvelopeCurve H θ‖ := by linarith
    have h1 : r₀ / (4 * R₀) = (r₀ / 2) / (2 * R₀) := by ring
    rw [h1, show Real.cos (supportEnvelopePolarAngle H θ - θ) =
        H θ / ‖supportEnvelopeCurve H θ‖ by rw [hre_self]; field_simp [hpos_n.ne']]
    exact div_le_div₀ (by linarith) hHθ_lo hpos_n hγθ_hi
  let α : ℝ := supportEnvelopePolarAngle H θ - θ
  let β : ℝ := supportEnvelopePolarAngle H θ - supportEnvelopePolarAngle H φ - Real.pi
  have hcos_α_nn : 0 ≤ Real.cos α := by linarith [hsin_δ, hc_pos]
  have hsin_α_sq : Real.sin α ^ 2 ≤ Real.cos δ₁ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α; have h2 := Real.sin_sq_add_cos_sq δ₁
    have h3 : Real.sin δ₁ ^ 2 ≤ Real.cos α ^ 2 :=
      pow_le_pow_left₀ (by linarith [hsin_δ, hc_pos]) hcos_α 2
    linarith
  have hsin_β_sq : Real.sin β ^ 2 ≤ Real.sin δ₁ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq β; have h2 := Real.sin_sq_add_cos_sq δ₁
    have h3 : Real.cos δ₁ ^ 2 ≤ Real.cos β ^ 2 := pow_le_pow_left₀ hcos_δ_pos.le hcos 2
    linarith
  have habs_sin_α : |Real.sin α| ≤ Real.cos δ₁ := by
    rw [← abs_of_nonneg hcos_δ_pos.le, ← sq_le_sq]; exact hsin_α_sq
  have habs_sin_β : |Real.sin β| ≤ Real.sin δ₁ := by
    rw [← abs_of_nonneg (by linarith [hsin_δ, hc_pos] : 0 ≤ Real.sin δ₁), ← sq_le_sq]
    exact hsin_β_sq
  have hprod_sin : |Real.sin α * Real.sin β| ≤ Real.cos α * Real.cos β := by
    rw [abs_mul]
    calc |Real.sin α| * |Real.sin β| ≤ Real.cos δ₁ * Real.sin δ₁ :=
          mul_le_mul habs_sin_α habs_sin_β (abs_nonneg _) hcos_δ_pos.le
      _ = Real.sin δ₁ * Real.cos δ₁ := mul_comm _ _
      _ ≤ Real.cos α * Real.cos β := mul_le_mul hcos_α hcos hcos_δ_pos.le hcos_α_nn
  have hcos_φθ_np : Real.cos (supportEnvelopePolarAngle H φ - θ) ≤ 0 := by
    have hangle : supportEnvelopePolarAngle H φ - θ = (α - β) - Real.pi := by dsimp [α, β]; ring
    rw [hangle, Real.cos_sub_pi, Real.cos_sub]; linarith [(abs_le.mp hprod_sin).1]
  have hre_φ_np : (supportEnvelopeCurve H φ * Complex.exp (-((θ : ℂ) * I))).re ≤ 0 := by
    rw [hre_polar φ θ]; exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hcos_φθ_np
  have hdist_le : ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2 ≤ 16 * R₀ ^ 2 := by
    have h1 : ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ≤ 4 * R₀ :=
      (norm_sub_le _ _).trans (by linarith)
    calc ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2 ≤ (4 * R₀) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 16 * R₀ ^ 2 := by ring
  have hne : supportEnvelopeCurve H θ ≠ supportEnvelopeCurve H φ := fun hEq ↦ by
    have h1 : (supportEnvelopeCurve H θ * Complex.exp (-((θ : ℂ) * I))).re = H θ := by
      rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]; simp
    rw [hEq] at h1; linarith
  have hdist_pos : 0 < ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcurv_pos : 0 < H θ + deriv (deriv H) θ := by
    linarith [(isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ]
  have hγθ_sq : r₀ ^ 2 / 4 ≤ ‖supportEnvelopeCurve H θ‖ ^ 2 := by
    calc r₀ ^ 2 / 4 = (r₀ / 2) ^ 2 := by ring
      _ ≤ ‖supportEnvelopeCurve H θ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hγθ_lo 2
  rw [dlDensity_eq_formula]
  have hfrac : H θ / (16 * R₀ ^ 2) ≤
      (H θ - (supportEnvelopeCurve H φ * Complex.exp (-((θ : ℂ) * I))).re) /
        ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2 :=
    div_le_div₀ (by linarith) (by linarith) hdist_pos hdist_le
  have hstep1 : (1 / Real.pi) * (H θ / (16 * R₀ ^ 2)) * (H θ + deriv (deriv H) θ) ≤
      (1 / Real.pi) * ((H θ - (supportEnvelopeCurve H φ * Complex.exp (-((θ : ℂ) * I))).re) /
        ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2) * (H θ + deriv (deriv H) θ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity)) hcurv_pos.le
  refine le_trans ?_ hstep1
  have hγθ_pos : 0 < ‖supportEnvelopeCurve H θ‖ := by linarith
  have hHθ_pos : 0 < H θ := by linarith
  rw [show (1 / Real.pi) * (H θ / (16 * R₀ ^ 2)) * (H θ + deriv (deriv H) θ) =
      (‖supportEnvelopeCurve H θ‖ ^ 2 / (16 * Real.pi * R₀ ^ 2)) *
        (H θ * (H θ + deriv (deriv H) θ) / ‖supportEnvelopeCurve H θ‖ ^ 2) by
    field_simp [Real.pi_pos.ne', hR₀.ne', hγθ_pos.ne']]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show r₀ ^ 2 / (64 * Real.pi * R₀ ^ 2) = (r₀ ^ 2 / 4) / (16 * Real.pi * R₀ ^ 2) by ring]
  exact div_le_div_of_nonneg_right hγθ_sq (by positivity)

private lemma intervalIntegral_subinterval_le_of_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    ∫ x in c..d, f x ≤ ∫ x in a..b, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a c) (hf.intervalIntegrable (μ := volume) c d)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a d) (hf.intervalIntegrable (μ := volume) d b)
  have hl : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg (μ := volume) hac fun x _ ↦ hf_nn x
  have hr : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg (μ := volume) hdb fun x _ ↦ hf_nn x
  linarith

private lemma intervalIntegral_partition_exists_ge {f : ℝ → ℝ} (hf : Continuous f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ j < N, (1 / (N : ℝ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x ≤
      ∫ x in ((j : ℝ) * (2 * Real.pi / N))..(((j + 1 : ℕ) : ℝ) * (2 * Real.pi / N)), f x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let h : ℝ := 2 * Real.pi / N
  have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range k, ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), f x =
      ∫ x in (0 : ℝ)..((k : ℝ) * h), f x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih,
        intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have htot : ∑ j ∈ Finset.range N, ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), f x =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    rw [hsum N, show (N : ℝ) * h = 2 * Real.pi by dsimp [h]; field_simp [hN_pos.ne']]
  by_contra hall; push Not at hall
  have hlt : ∑ j ∈ Finset.range N, ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), f x <
      ∑ _j ∈ Finset.range N, (1 / (N : ℝ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      fun j hj ↦ hall j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htot,
    show (N : ℝ) * ((1 / (N : ℝ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x by field_simp [hN_pos.ne']] at hlt
  exact lt_irrefl _ hlt

/-- **Uniform $k_0$-step Dobrushin oscillation contraction**: for every inner/outer radius pair
$0 < r_0 < R_0$, there exist $k_0 \ge 1$ and $\eta_0 \in (0, 1)$, depending ONLY on $(r_0, R_0)$
(and NOT on the envelope $H$ or curvature lower bound $\delta$), such that the $k_0$-th iterate of
`dlOperator H` contracts oscillation by at least $1 - \eta_0$ on all continuous $2\pi$-periodic
functions. -/
theorem exists_dlOperator_dobrushin_contraction {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R₀) :
    ∃ (k₀ : ℕ) (η₀ : ℝ), 1 ≤ k₀ ∧ 0 < η₀ ∧ η₀ < 1 ∧
      ∀ {δ : ℝ} {H : ℝ → ℝ}, IsSupportEnvelope r₀ R₀ δ H → 0 < δ →
        ∀ {g : ℝ → ℝ}, Continuous g → Function.Periodic g (2 * Real.pi) →
          ∀ {m M : ℝ}, (∀ θ, m ≤ g θ ∧ g θ ≤ M) →
            ∀ θ φ : ℝ,
              ((dlOperator H)^[k₀] g) θ - ((dlOperator H)^[k₀] g) φ ≤ (1 - η₀) * (M - m) := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  let c_ang : ℝ := r₀ / (4 * R₀)
  have hc_pos : 0 < c_ang := by dsimp [c_ang]; positivity
  have hc_lt1 : c_ang < 1 := by dsimp [c_ang]; rw [div_lt_one (by positivity)]; linarith
  let δ₁ : ℝ := Real.arcsin c_ang
  have hδ₁_pos : 0 < δ₁ := Real.arcsin_pos.mpr hc_pos
  have hδ₁_lt_half_pi : δ₁ < Real.pi / 2 := by
    have h1 : Real.arcsin c_ang < Real.arcsin 1 :=
      Real.arcsin_lt_arcsin (by linarith) hc_lt1 le_rfl
    rw [Real.arcsin_one] at h1; exact h1
  let c₀ : ℝ := r₀ ^ 2 / (64 * Real.pi * R₀ ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let N_p : ℕ := Nat.ceil (2 * Real.pi / δ₁) + 1
  have hNp_pos : (0 : ℝ) < N_p := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hNp_le : 2 * Real.pi / (N_p : ℝ) ≤ δ₁ := by
    rw [div_le_iff₀ hNp_pos]
    have h1 : 2 * Real.pi / δ₁ ≤ (N_p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    linarith [(div_le_iff₀ hδ₁_pos).mp h1]
  let K_w : ℕ := Nat.ceil (2 * Real.pi / δ₁)
  have hKw_ge : Real.pi ≤ ((K_w : ℝ) + 1) * (δ₁ / 2) := by
    have h1 : 2 * Real.pi / δ₁ ≤ (K_w : ℝ) := Nat.le_ceil _
    have h2 : 2 * Real.pi ≤ (K_w : ℝ) * δ₁ := (div_le_iff₀ hδ₁_pos).mp h1
    linarith
  let k₀ : ℕ := 1 + K_w
  let c_doeb : ℝ := (c₀ / (N_p : ℝ)) * (c₀ * (δ₁ / 2)) ^ K_w
  have hc_doeb_pos : 0 < c_doeb := by dsimp [c_doeb]; positivity
  let η₀ : ℝ := min (2 * Real.pi * c_doeb) (1 / 2)
  refine ⟨k₀, η₀, by dsimp [k₀]; omega, lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),
    fun {δ H} hH hδ {g} hg_cont hg_per {m M} hbd θ φ ↦ ?_⟩
  obtain ⟨hψ_d, _, hψ_per, hψ_mono, hψ_surj⟩ := supportEnvelopePolarAngle_properties hH hr₀ hδ
  let ψIso : ℝ ≃o ℝ := hψ_mono.orderIsoOfSurjective (supportEnvelopePolarAngle H) hψ_surj
  have hψ_apply : ∀ t, ψIso t = supportEnvelopePolarAngle H t := fun _ ↦ rfl
  have hψ_cont : Continuous (supportEnvelopePolarAngle H) :=
    Differentiable.continuous fun t ↦ (hψ_d t).differentiableAt
  have hψ_symm_cont : Continuous ψIso.symm := ψIso.toHomeomorph.symm.continuous
  have hψ_symm_per : ∀ α, ψIso.symm (α + 2 * Real.pi) = ψIso.symm α + 2 * Real.pi := fun α ↦ by
    apply ψIso.injective
    rw [ψIso.apply_symm_apply, hψ_apply, hψ_per, ← hψ_apply, ψIso.apply_symm_apply]
  have hψ'_cont : Continuous fun t ↦ H t * (H t + deriv (deriv H) t) /
      ‖supportEnvelopeCurve H t‖ ^ 2 := by
    have hH_c := (isSupportEnvelope_iff.mp hH).1.continuous
    have hc2 : ContDiff ℝ 2 (deriv H) :=
      (contDiff_succ_iff_deriv (n := 2) |>.mp (isSupportEnvelope_iff.mp hH).1).2.2
    exact (hH_c.mul (hH_c.add (hc2.continuous_deriv one_le_two))).div
      ((contDiff_supportEnvelopeCurve hH).continuous.norm.pow 2) fun t ↦
        (sq_pos_of_pos (lt_of_lt_of_le (half_pos hr₀)
          (norm_supportEnvelopeCurve_bounds hH hr₀ t).1)).ne'
  let S : (ℝ → ℝ) → (ℝ → ℝ) := fun f α ↦ dlOperator H (fun t ↦ f (ψIso t)) (ψIso.symm α)
  have hS_reg : ∀ {f : ℝ → ℝ}, Continuous f → Function.Periodic f (2 * Real.pi) →
      Continuous (S f) ∧ Function.Periodic (S f) (2 * Real.pi) := fun {f} hf_c hf_p ↦
    ⟨(continuous_dlOperator hH hr₀ hδ (hf_c.comp hψ_cont)).comp hψ_symm_cont, fun α ↦ by
      dsimp only [S]; rw [hψ_symm_per α]; exact periodic_dlOperator hH _ _⟩
  have hS_step : ∀ {f : ℝ → ℝ}, Continuous f → Function.Periodic f (2 * Real.pi) →
      (∀ x, 0 ≤ f x) → ∀ α : ℝ,
        c₀ * ∫ β in (α + Real.pi - δ₁)..(α + Real.pi + δ₁), f β ≤ S f α :=
    fun {f} hf_c hf_p hf_nn α ↦ by
    let a : ℝ := ψIso.symm (α + Real.pi - δ₁)
    let b : ℝ := ψIso.symm (α + Real.pi + δ₁)
    have hab : a ≤ b := ψIso.symm.monotone (by linarith)
    have hba2 : b ≤ a + 2 * Real.pi := by
      rw [← hψ_symm_per (α + Real.pi - δ₁)]
      exact ψIso.symm.monotone (by linarith [hδ₁_lt_half_pi])
    have hper_f : Function.Periodic (fun t ↦ f (ψIso t)) (2 * Real.pi) := fun t ↦ by
      dsimp only; rw [hψ_apply, hψ_per, ← hψ_apply, hf_p]
    have hper_int : Function.Periodic (fun t ↦
        dlDensity H t (supportEnvelopeCurve H (ψIso.symm α)) * f (ψIso t)) (2 * Real.pi) :=
      fun t ↦ by
        have hp1 := periodic_dlDensity hH (supportEnvelopeCurve H (ψIso.symm α)) t
        have hp2 := hper_f t; dsimp only at hp1 hp2 ⊢; rw [hp1, hp2]
    have hsh := hper_int.intervalIntegral_add_eq a 0; rw [zero_add] at hsh
    have hSf_eq : S f α = ∫ t in a..(a + 2 * Real.pi),
        dlDensity H t (supportEnvelopeCurve H (ψIso.symm α)) * f (ψIso t) := by
      dsimp only [S]; rw [dlOperator_def, ← hsh]
    have hnn_int : ∀ t, 0 ≤ dlDensity H t (supportEnvelopeCurve H (ψIso.symm α)) * f (ψIso t) :=
      fun t ↦ mul_nonneg (dlDensity_nonneg_of_mem_closure hH hr₀ hδ
        (frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ _)) t) (hf_nn _)
    have hfψ_c : Continuous fun t ↦ f (ψIso t) := hf_c.comp hψ_cont
    have hsub : ∫ t in a..b, dlDensity H t (supportEnvelopeCurve H (ψIso.symm α)) * f (ψIso t) ≤
        S f α := by
      rw [hSf_eq]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_dlDensity_mul hH hr₀ hδ hfψ_c (ψIso.symm α) a b)
        (intervalIntegrable_dlDensity_mul hH hr₀ hδ hfψ_c (ψIso.symm α) b (a + 2 * Real.pi))
      have h2 : 0 ≤ ∫ t in b..(a + 2 * Real.pi),
          dlDensity H t (supportEnvelopeCurve H (ψIso.symm α)) * f (ψIso t) :=
        intervalIntegral.integral_nonneg (μ := volume) hba2 fun t _ ↦ hnn_int t
      linarith
    have hchvar : ∫ β in (α + Real.pi - δ₁)..(α + Real.pi + δ₁), f β =
        ∫ t in a..b, f (supportEnvelopePolarAngle H t) *
          (H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2) := by
      have hsub_eq := intervalIntegral.integral_comp_mul_deriv
        (f := supportEnvelopePolarAngle H) (g := f) (a := a) (b := b)
        (fun t _ ↦ hψ_d t) hψ'_cont.continuousOn hf_c
      have ha_ev : supportEnvelopePolarAngle H a = α + Real.pi - δ₁ := by
        rw [← hψ_apply]; exact ψIso.apply_symm_apply _
      have hb_ev : supportEnvelopePolarAngle H b = α + Real.pi + δ₁ := by
        rw [← hψ_apply]; exact ψIso.apply_symm_apply _
      rw [ha_ev, hb_ev] at hsub_eq
      exact hsub_eq.symm
    rw [hchvar, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on hab
      (((hf_c.comp hψ_cont).mul hψ'_cont).const_mul c₀ |>.intervalIntegrable a b)
      (intervalIntegrable_dlDensity_mul hH hr₀ hδ hfψ_c (ψIso.symm α) a b)
      fun t ht ↦ ?_).trans hsub
    have hψt_in : supportEnvelopePolarAngle H t ∈ Icc (α + Real.pi - δ₁) (α + Real.pi + δ₁) := by
      have ha_ev : supportEnvelopePolarAngle H a = α + Real.pi - δ₁ := by
        rw [← hψ_apply]; exact ψIso.apply_symm_apply _
      have hb_ev : supportEnvelopePolarAngle H b = α + Real.pi + δ₁ := by
        rw [← hψ_apply]; exact ψIso.apply_symm_apply _
      exact ⟨ha_ev ▸ hψ_mono.monotone ht.1, hb_ev ▸ hψ_mono.monotone ht.2⟩
    have hψ_symm_eq : supportEnvelopePolarAngle H (ψIso.symm α) = α := by
      rw [← hψ_apply]; exact ψIso.apply_symm_apply α
    have hcos_ge : Real.cos δ₁ ≤
        Real.cos (supportEnvelopePolarAngle H t - supportEnvelopePolarAngle H (ψIso.symm α) -
          Real.pi) := by
      rw [hψ_symm_eq]
      let u : ℝ := supportEnvelopePolarAngle H t - α - Real.pi
      have hu_abs : |u| ≤ δ₁ := abs_le.mpr ⟨by dsimp [u]; linarith [hψt_in.1],
        by dsimp [u]; linarith [hψt_in.2]⟩
      rw [show supportEnvelopePolarAngle H t - α - Real.pi = u by rfl, ← Real.cos_abs u]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith [hδ₁_lt_half_pi]) hu_abs
    have hlb := dlDensity_lower_bound_polar hH hr₀ hrR hδ t (ψIso.symm α) hcos_ge
    have hprod := mul_le_mul_of_nonneg_right hlb (hf_nn (supportEnvelopePolarAngle H t))
    calc c₀ * (f (supportEnvelopePolarAngle H t) *
            (H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2))
        = (c₀ * (H t * (H t + deriv (deriv H) t) / ‖supportEnvelopeCurve H t‖ ^ 2)) *
            f (supportEnvelopePolarAngle H t) := by ring
      _ ≤ dlDensity H t (supportEnvelopeCurve H (ψIso.symm α)) * f (ψIso t) := hprod
  have hS_widen : ∀ {f : ℝ → ℝ}, Continuous f → Function.Periodic f (2 * Real.pi) →
      (∀ x, 0 ≤ f x) → ∀ {β₀ w c_val : ℝ}, δ₁ / 2 ≤ w → 0 ≤ c_val →
        (∀ β ∈ Icc (β₀ - w) (β₀ + w), c_val ≤ f β) →
          ∀ α ∈ Icc ((β₀ - Real.pi) - (w + δ₁ / 2)) ((β₀ - Real.pi) + (w + δ₁ / 2)),
            c₀ * (δ₁ / 2) * c_val ≤ S f α :=
    fun {f} hf_c hf_p hf_nn {β₀ w c_val} hw hc_nn hbox α hα ↦ by
    let lo : ℝ := max (α + Real.pi - δ₁) (β₀ - w)
    let hi : ℝ := min (α + Real.pi + δ₁) (β₀ + w)
    have hlen : δ₁ / 2 ≤ hi - lo := by
      dsimp [lo, hi]
      rcases max_choice (α + Real.pi - δ₁) (β₀ - w) with hlo | hlo <;>
        rcases min_choice (α + Real.pi + δ₁) (β₀ + w) with hhi | hhi <;>
        rw [hlo, hhi] <;> linarith [hα.1, hα.2, hw]
    have hsub_i : ∫ β in lo..hi, f β ≤ ∫ β in (α + Real.pi - δ₁)..(α + Real.pi + δ₁), f β :=
      intervalIntegral_subinterval_le_of_nonneg hf_c hf_nn (le_max_left _ _) (min_le_left _ _)
    have hlo_int : c_val * (hi - lo) ≤ ∫ β in lo..hi, f β := by
      have h1 : ∫ _β in lo..hi, c_val = c_val * (hi - lo) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← h1]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hf_c.intervalIntegrable _ _)
        fun β hβ ↦ hbox β ⟨(le_max_right _ _).trans hβ.1, hβ.2.trans (min_le_right _ _)⟩
    calc c₀ * (δ₁ / 2) * c_val = c₀ * (c_val * (δ₁ / 2)) := by ring
      _ ≤ c₀ * (c_val * (hi - lo)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hc_nn) hc₀_pos.le
      _ ≤ c₀ * ∫ β in lo..hi, f β := mul_le_mul_of_nonneg_left hlo_int hc₀_pos.le
      _ ≤ c₀ * ∫ β in (α + Real.pi - δ₁)..(α + Real.pi + δ₁), f β :=
          mul_le_mul_of_nonneg_left hsub_i hc₀_pos.le
      _ ≤ S f α := hS_step hf_c hf_p hf_nn α
  have hS_doeblin : ∀ {f : ℝ → ℝ}, Continuous f → Function.Periodic f (2 * Real.pi) →
      (∀ x, 0 ≤ f x) → ∀ α : ℝ,
        c_doeb * ∫ β in (0 : ℝ)..(2 * Real.pi), f β ≤ (S^[k₀] f) α :=
    fun {f} hf_c hf_p hf_nn α ↦ by
    obtain ⟨j₀, hj₀, hpart⟩ := intervalIntegral_partition_exists_ge hf_c (N := N_p)
      (Nat.succ_pos _)
    let L_p : ℝ := 2 * Real.pi / N_p
    let β₀ : ℝ := ((j₀ : ℝ) + 1 / 2) * L_p
    have hI_nn : 0 ≤ ∫ β in (0 : ℝ)..(2 * Real.pi), f β :=
      intervalIntegral.integral_nonneg (μ := volume) Real.two_pi_pos.le fun x _ ↦ hf_nn x
    have hstep1 : ∀ γ ∈ Icc ((β₀ - Real.pi) - δ₁ / 2) ((β₀ - Real.pi) + δ₁ / 2),
        (c₀ / (N_p : ℝ)) * ∫ β in (0 : ℝ)..(2 * Real.pi), f β ≤ S f γ := fun γ hγ ↦ by
      have ha_le : γ + Real.pi - δ₁ ≤ (j₀ : ℝ) * L_p := by dsimp [β₀, L_p] at hγ ⊢; linarith [hγ.2]
      have hb_le : ((j₀ + 1 : ℕ) : ℝ) * L_p ≤ γ + Real.pi + δ₁ := by
        push_cast; dsimp [β₀, L_p] at hγ ⊢; linarith [hγ.1]
      have hsub := intervalIntegral_subinterval_le_of_nonneg hf_c hf_nn ha_le hb_le
      calc (c₀ / (N_p : ℝ)) * ∫ β in (0 : ℝ)..(2 * Real.pi), f β
          = c₀ * ((1 / (N_p : ℝ)) * ∫ β in (0 : ℝ)..(2 * Real.pi), f β) := by ring
        _ ≤ c₀ * ∫ β in ((j₀ : ℝ) * L_p)..(((j₀ + 1 : ℕ) : ℝ) * L_p), f β :=
            mul_le_mul_of_nonneg_left hpart hc₀_pos.le
        _ ≤ c₀ * ∫ β in (γ + Real.pi - δ₁)..(γ + Real.pi + δ₁), f β :=
            mul_le_mul_of_nonneg_left hsub hc₀_pos.le
        _ ≤ S f γ := hS_step hf_c hf_p hf_nn γ
    have hind : ∀ j : ℕ, Continuous (S^[1 + j] f) ∧ Function.Periodic (S^[1 + j] f) (2 * Real.pi) ∧
        (∀ x, 0 ≤ (S^[1 + j] f) x) ∧
        ∃ center : ℝ, ∀ γ ∈ Icc (center - ((j : ℝ) + 1) * (δ₁ / 2))
            (center + ((j : ℝ) + 1) * (δ₁ / 2)),
          (c₀ / (N_p : ℝ)) * (c₀ * (δ₁ / 2)) ^ j * ∫ β in (0 : ℝ)..(2 * Real.pi), f β ≤
            (S^[1 + j] f) γ := fun j ↦ by
      induction j with
      | zero =>
        refine ⟨(hS_reg hf_c hf_p).1, (hS_reg hf_c hf_p).2, fun x ↦ ?_, β₀ - Real.pi, fun γ hγ ↦ ?_⟩
        · simp only [add_zero, Function.iterate_one]
          have := hS_step hf_c hf_p hf_nn x
          have hnn := intervalIntegral.integral_nonneg (μ := volume) (a := x + Real.pi - δ₁)
            (b := x + Real.pi + δ₁) (by linarith) fun β _ ↦ hf_nn β
          nlinarith
        · simpa using hstep1 γ (by simpa using hγ)
      | succ j ih =>
        obtain ⟨hc_j, hp_j, hnn_j, center, hbox_j⟩ := ih
        have hstep_eq : S^[1 + (j + 1)] f = S (S^[1 + j] f) := by
          rw [show 1 + (j + 1) = (1 + j) + 1 by omega, Function.iterate_succ_apply']
        rw [hstep_eq]
        refine ⟨(hS_reg hc_j hp_j).1, (hS_reg hc_j hp_j).2, fun x ↦ ?_, center - Real.pi,
          fun γ hγ ↦ ?_⟩
        · have := hS_step hc_j hp_j hnn_j x
          have hnn := intervalIntegral.integral_nonneg (μ := volume) (a := x + Real.pi - δ₁)
            (b := x + Real.pi + δ₁) (by linarith) fun β _ ↦ hnn_j β
          nlinarith
        · have hw : δ₁ / 2 ≤ ((j : ℝ) + 1) * (δ₁ / 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have hwid := hS_widen hc_j hp_j hnn_j hw (by positivity) hbox_j γ (by
            push_cast at hγ; exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩)
          calc (c₀ / (N_p : ℝ)) * (c₀ * (δ₁ / 2)) ^ (j + 1) *
                  ∫ β in (0 : ℝ)..(2 * Real.pi), f β
              = c₀ * (δ₁ / 2) * ((c₀ / (N_p : ℝ)) * (c₀ * (δ₁ / 2)) ^ j *
                  ∫ β in (0 : ℝ)..(2 * Real.pi), f β) := by rw [pow_succ]; ring
            _ ≤ S (S^[1 + j] f) γ := hwid
    obtain ⟨_, hp_k, _, center, hbox_k⟩ := hind K_w
    obtain ⟨y, hy, n_int, hy_eq⟩ := exists_mem_Icc_neg_pi_pi_shift (α - center)
    have hα_eq : α = (center + y) + n_int * (2 * Real.pi) := by linarith
    rw [hα_eq, hp_k.int_mul n_int (center + y)]
    exact hbox_k (center + y) ⟨by linarith [hy.1, hKw_ge], by linarith [hy.2, hKw_ge]⟩
  have hS_iter : ∀ (k : ℕ) (f : ℝ → ℝ) (t : ℝ),
      (S^[k] f) (ψIso t) = ((dlOperator H)^[k] (fun s ↦ f (ψIso s))) t := fun k ↦ by
    induction k with
    | zero => intro f t; rfl
    | succ k ih =>
      intro f t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [S]; rw [ψIso.symm_apply_apply]; congr 1; ext s; exact ih f s
  let g_pol : ℝ → ℝ := fun α ↦ g (ψIso.symm α)
  have hg_pol_c : Continuous g_pol := hg_cont.comp hψ_symm_cont
  have hg_pol_p : Function.Periodic g_pol (2 * Real.pi) := fun α ↦ by
    dsimp only [g_pol]; rw [hψ_symm_per α]; exact hg_per _
  have hcomp_g : (fun s ↦ g_pol (ψIso s)) = g := funext fun s ↦ by
    dsimp only [g_pol]; rw [ψIso.symm_apply_apply]
  have hS_const_sub : ∀ (k : ℕ) (f : ℝ → ℝ) (c : ℝ), Continuous f →
      (∀ α, (S^[k] (fun β ↦ c - f β)) α = c - (S^[k] f) α) ∧
      (∀ α, (S^[k] (fun β ↦ f β - c)) α = (S^[k] f) α - c) := fun k ↦ by
    induction k with
    | zero => intro f c _; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ k ih =>
      intro f c hf_c
      have hreg_iter : ∀ {q : ℝ → ℝ}, Continuous q → Continuous (S^[k] q) := by
        intro q hq; clear ih
        induction k with
        | zero => exact hq
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          exact (continuous_dlOperator hH hr₀ hδ (ihj.comp hψ_cont)).comp hψ_symm_cont
      have hSk_c : Continuous fun t ↦ (S^[k] f) (ψIso t) := (hreg_iter hf_c).comp hψ_cont
      constructor <;> intro α
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfun : (fun t ↦ (S^[k] (fun β ↦ c - f β)) (ψIso t)) =
            fun t ↦ c - (S^[k] f) (ψIso t) := funext fun t ↦ (ih f c hf_c).1 (ψIso t)
        dsimp only [S]; rw [hfun, dlOperator_sub hH hr₀ hδ continuous_const hSk_c,
          dlOperator_const hH hr₀ hδ c]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfun : (fun t ↦ (S^[k] (fun β ↦ f β - c)) (ψIso t)) =
            fun t ↦ (S^[k] f) (ψIso t) - c := funext fun t ↦ (ih f c hf_c).2 (ψIso t)
        dsimp only [S]; rw [hfun, dlOperator_sub hH hr₀ hδ hSk_c continuous_const,
          dlOperator_const hH hr₀ hδ c]
  have h1 := hS_doeblin (f := fun β ↦ g_pol β - m) (hg_pol_c.sub continuous_const)
    (fun α ↦ by dsimp; rw [hg_pol_p α]) (fun α ↦ sub_nonneg.mpr (hbd (ψIso.symm α)).1) (ψIso φ)
  have h2 := hS_doeblin (f := fun β ↦ M - g_pol β) (continuous_const.sub hg_pol_c)
    (fun α ↦ by dsimp; rw [hg_pol_p α]) (fun α ↦ sub_nonneg.mpr (hbd (ψIso.symm α)).2) (ψIso θ)
  rw [(hS_const_sub k₀ g_pol m hg_pol_c).2 (ψIso φ), hS_iter k₀ g_pol φ, hcomp_g] at h1
  rw [(hS_const_sub k₀ g_pol M hg_pol_c).1 (ψIso θ), hS_iter k₀ g_pol θ, hcomp_g] at h2
  have hsum_int : (∫ β in (0 : ℝ)..(2 * Real.pi), (g_pol β - m)) +
      (∫ β in (0 : ℝ)..(2 * Real.pi), (M - g_pol β)) = 2 * Real.pi * (M - m) := by
    have hi1 : IntervalIntegrable (fun β ↦ g_pol β - m) volume 0 (2 * Real.pi) :=
      (hg_pol_c.sub continuous_const).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun β ↦ M - g_pol β) volume 0 (2 * Real.pi) :=
      (continuous_const.sub hg_pol_c).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_add hi1 hi2]
    simp only [sub_add_sub_cancel', intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmM : 0 ≤ M - m := by linarith [(hbd 0).1, (hbd 0).2]
  have hη_le : η₀ ≤ 2 * Real.pi * c_doeb := min_le_left _ _
  nlinarith [h1, h2, hsum_int, hη_le, hmM]

/-- **Iterated Dobrushin oscillation decay** for `dlOperator H`. -/
theorem abs_iterate_dlOperator_sub_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {k₀ : ℕ} {η₀ : ℝ} (hη₀_lt1 : η₀ < 1)
    (hcontr : ∀ {g : ℝ → ℝ}, Continuous g → Function.Periodic g (2 * Real.pi) →
      ∀ {m M : ℝ}, (∀ θ, m ≤ g θ ∧ g θ ≤ M) →
        ∀ θ φ : ℝ, ((dlOperator H)^[k₀] g) θ - ((dlOperator H)^[k₀] g) φ ≤ (1 - η₀) * (M - m))
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    {B : ℝ} (hg_bd : ∀ θ, |g θ| ≤ B) (j : ℕ) (θ φ : ℝ) :
    |((dlOperator H)^[j] g) θ - ((dlOperator H)^[j] g) φ| ≤ 2 * B * (1 - η₀) ^ (j / k₀) := by
  have hreg : ∀ n : ℕ, Continuous ((dlOperator H)^[n] g) ∧
      Function.Periodic ((dlOperator H)^[n] g) (2 * Real.pi) := fun n ↦ by
    induction n with
    | zero => exact ⟨hg_cont, hg_per⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨continuous_dlOperator hH hr₀ hδ ih.1, periodic_dlOperator hH _⟩
  have hstep_le : ∀ {f : ℝ → ℝ}, Continuous f → Function.Periodic f (2 * Real.pi) →
      ∀ {D : ℝ}, (∀ t s, f t - f s ≤ D) → ∀ t s, dlOperator H f t - dlOperator H f s ≤ D := by
    intro f hf_c hf_p D hD t s
    obtain ⟨u_min, u_max, hmm⟩ := periodic_exists_min_max_vals hf_c hf_p
    have hup : dlOperator H f t ≤ f u_max := by
      have hm := dlOperator_mono hH hr₀ hδ hf_c continuous_const (fun u ↦ (hmm u).2) t
      rwa [dlOperator_const hH hr₀ hδ] at hm
    have hdn : f u_min ≤ dlOperator H f s := by
      have hm := dlOperator_mono hH hr₀ hδ continuous_const hf_c (fun u ↦ (hmm u).1) s
      rwa [dlOperator_const hH hr₀ hδ] at hm
    linarith [hD u_max u_min]
  have hblock : ∀ q : ℕ, ∀ t s : ℝ,
      ((dlOperator H)^[q * k₀] g) t - ((dlOperator H)^[q * k₀] g) s ≤ 2 * B * (1 - η₀) ^ q := by
    intro q
    induction q with
    | zero =>
      intro t s; simp only [zero_mul, Function.iterate_zero_apply, pow_zero, mul_one]
      linarith [(abs_le.mp (hg_bd t)).2, (abs_le.mp (hg_bd s)).1]
    | succ q ih =>
      intro t s
      rw [show (q + 1) * k₀ = k₀ + q * k₀ by ring, Function.iterate_add_apply]
      obtain ⟨u_min, u_max, hmm⟩ := periodic_exists_min_max_vals (hreg (q * k₀)).1 (hreg (q * k₀)).2
      have hc := hcontr (hreg (q * k₀)).1 (hreg (q * k₀)).2 hmm t s
      have hosc : ((dlOperator H)^[q * k₀] g) u_max - ((dlOperator H)^[q * k₀] g) u_min ≤
          2 * B * (1 - η₀) ^ q := ih u_max u_min
      calc ((dlOperator H)^[k₀] ((dlOperator H)^[q * k₀] g)) t -
              ((dlOperator H)^[k₀] ((dlOperator H)^[q * k₀] g)) s
          ≤ (1 - η₀) * (((dlOperator H)^[q * k₀] g) u_max -
              ((dlOperator H)^[q * k₀] g) u_min) := hc
        _ ≤ (1 - η₀) * (2 * B * (1 - η₀) ^ q) :=
            mul_le_mul_of_nonneg_left hosc (by linarith)
        _ = 2 * B * (1 - η₀) ^ (q + 1) := by rw [pow_succ]; ring
  have hrem : ∀ q r : ℕ, ∀ t s : ℝ,
      ((dlOperator H)^[q * k₀ + r] g) t - ((dlOperator H)^[q * k₀ + r] g) s ≤
        2 * B * (1 - η₀) ^ q := fun q r ↦ by
    induction r with
    | zero => simpa using hblock q
    | succ r ih =>
      intro t s
      rw [show q * k₀ + (r + 1) = (q * k₀ + r) + 1 by omega, Function.iterate_succ_apply']
      exact hstep_le (hreg (q * k₀ + r)).1 (hreg (q * k₀ + r)).2 ih t s
  have hj_eq : (j / k₀) * k₀ + j % k₀ = j := by
    rw [mul_comm]; exact Nat.div_add_mod j k₀
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hrem (j / k₀) (j % k₀) φ θ; rw [hj_eq] at h; linarith
  · have h := hrem (j / k₀) (j % k₀) θ φ; rw [hj_eq] at h; linarith

/-! ### 2. Finite Neumann Density and Origin-Centered Theorem 4 -/

private lemma sum_pow_div_le {k₀ : ℕ} {η₀ : ℝ} (hk₀ : 1 ≤ k₀) (hη₀_pos : 0 < η₀)
    (hη₀_lt1 : η₀ < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 - η₀) ^ (j / k₀) ≤ (k₀ : ℝ) / η₀ := by
  have hsub : ∑ j ∈ Finset.range N, (1 - η₀) ^ (j / k₀) ≤
      ∑ j ∈ Finset.range (k₀ * N), (1 - η₀) ^ (j / k₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_left N hk₀))
      fun _ _ _ ↦ pow_nonneg (by linarith) _
  have hblock_sum : ∀ M : ℕ, ∑ j ∈ Finset.range (k₀ * M), (1 - η₀) ^ (j / k₀) =
      (k₀ : ℝ) * ∑ q ∈ Finset.range M, (1 - η₀) ^ q := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ r ∈ Finset.range k₀, (1 - η₀) ^ ((k₀ * M + r) / k₀) = (1 - η₀) ^ M := by
        intro r hr
        have hr_lt : r < k₀ := Finset.mem_range.mp hr
        rw [Nat.mul_add_div (by omega : 0 < k₀), Nat.div_eq_of_lt hr_lt, add_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : ∑ q ∈ Finset.range N, (1 - η₀) ^ q ≤ 1 / η₀ := by
    rw [geom_sum_eq (by linarith : 1 - η₀ ≠ 1)]
    have hpow_nn : 0 ≤ (1 - η₀) ^ N := pow_nonneg (by linarith) N
    rw [show ((1 - η₀) ^ N - 1) / ((1 - η₀) - 1) = (1 - (1 - η₀) ^ N) / η₀ by
      field_simp [hη₀_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hη₀_pos.le
  calc ∑ j ∈ Finset.range N, (1 - η₀) ^ (j / k₀)
      ≤ (k₀ : ℝ) * ∑ q ∈ Finset.range N, (1 - η₀) ^ q := hsub.trans_eq (hblock_sum N)
    _ ≤ (k₀ : ℝ) * (1 / η₀) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg k₀)
    _ = (k₀ : ℝ) / η₀ := by ring

private lemma continuous_sum_range (F : ℕ → ℝ → ℝ) (hF : ∀ j, Continuous (F j)) (N : ℕ) :
    Continuous fun θ ↦ ∑ j ∈ Finset.range N, F j θ := by
  induction N with
  | zero => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]; exact ih.add (hF N)

private lemma dlOperator_finset_sum_range {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (F : ℕ → ℝ → ℝ) (hF : ∀ j, Continuous (F j)) (N : ℕ) (φ : ℝ) :
    dlOperator H (fun θ ↦ ∑ j ∈ Finset.range N, F j θ) φ =
      ∑ j ∈ Finset.range N, dlOperator H (F j) φ := by
  induction N with
  | zero => simp [dlOperator_const hH hr₀ hδ 0]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [dlOperator_add hH hr₀ hδ (continuous_sum_range F hF N) (hF N), ih]

private lemma exists_nearBestHarmonicPolySeq_convex_origin {K : Set ℂ} {r₀ R₀ : ℝ}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hr₀ : 0 < r₀) (hrR : r₀ < R₀)
    (h_in : closedBall (0 : ℂ) r₀ ⊆ interior K) (h_out : K ⊆ closedBall (0 : ℂ) R₀)
    {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u) :
    ∃ h : ℕ → (ℂ → ℝ), IsNearBestHarmonicPolySeq K u h ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.uniformNormOn (fun z ↦ u z - h n z) E *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  have hR₀ : 0 < R₀ := hr₀.trans hrR
  have hK_in : closedBall (0 : ℂ) r₀ ⊆ K := h_in.trans interior_subset
  have hK_ne : K.Nonempty := ⟨0, hK_in (mem_closedBall_self hr₀.le)⟩
  let l : ℝ := 4 * R₀; have hl : 0 < l := by dsimp [l]; positivity
  let B : ℝ := 2 * R₀; have hB : 0 ≤ B := by dsimp [B]; positivity
  let c₀ : ℝ := 3 * r₀ / 2; have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨C_rem, hC_rem_pos, hC_rem⟩ :=
    exists_norm_integral_fastKernelPoly_sq_le hr₀ hrR hl hB hc₀
  obtain ⟨k₀, η₀, hk₀, hη₀_pos, hη₀_lt1, hdob⟩ :=
    exists_dlOperator_dobrushin_contraction hr₀ hrR
  choose u_star hu_star_deg hu_star_err using fun n ↦
    exists_bestHarmonicPolyApprox hK_compact hu.continuousOn n
  let u_res : ℕ → ℂ → ℝ := fun n z ↦ u z - u_star n z
  let H_seq : ℕ → ℝ → ℝ := fun m ↦ smoothSupportFun K r₀ R₀ m
  let γ_seq : ℕ → ℝ → ℂ := fun m ↦ supportEnvelopeCurve (H_seq m)
  let g_bd : ℕ → ℝ → ℝ := fun n θ ↦ u_res n (γ_seq (n / 8) θ)
  let μ_seq : ℕ → ℝ → ℝ := fun n θ ↦
    (1 / 2) * ((dlOperator (H_seq (n / 8)))^[2 * n] (g_bd n)) 0 +
      ∑ j ∈ Finset.range n,
        (((dlOperator (H_seq (n / 8)))^[2 * j] (g_bd n)) θ -
          ((dlOperator (H_seq (n / 8)))^[2 * j + 1] (g_bd n)) θ)
  let C_μ : ℝ := 1 / 2 + 2 * (k₀ : ℝ) / η₀
  have hC_μ_pos : 0 < C_μ := by dsimp [C_μ]; positivity
  have hcl_sub_int : ∀ {m : ℕ}, 8 ≤ m →
      closure (supportEnvelopeDomain (H_seq m)) ⊆ interior K := fun {m} hm z hz ↦ by
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    rw [closure_supportEnvelopeDomain_eq hH_env.1 hr₀] at hz
    have hb_sub : ball z (c₀ / (m : ℝ)) ⊆ K :=
      ball_subset_of_forall_re_le_convexSupportFun_sub hK_compact hK_convex hK_ne fun φ ↦
        (hz φ).trans ((hH_env.2 φ).2.trans_eq (by dsimp [c₀]; ring))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    exact mem_interior.mpr ⟨_, hb_sub, isOpen_ball, mem_ball_self (by positivity)⟩
  have hu_res_mem : ∀ n, MemHarmonicSpaceOn K (u_res n) := fun n ↦
    hu.sub (memHarmonicSpaceOn_of_isHarmonicPolyOfDeg (hu_star_deg n) K)
  have hu_res_bd : ∀ n z, z ∈ K → |u_res n z| ≤ bestHarmonicPolyApproxError n K u :=
    fun n z hz ↦ by
      have h := Complex.norm_le_uniformNormOn_of_isCompact hK_compact (hu_res_mem n).continuousOn hz
      rw [Real.norm_eq_abs] at h; exact h.trans_eq (hu_star_err n)
  have hμ_props : ∀ {n : ℕ}, 64 ≤ n →
      Continuous (μ_seq n) ∧ Function.Periodic (μ_seq n) (2 * Real.pi) ∧
      (∀ θ, |μ_seq n θ| ≤ C_μ * bestHarmonicPolyApproxError n K u) ∧
      (∀ θ, |dlPotential (H_seq (n / 8)) (μ_seq n) (γ_seq (n / 8) θ) - u_res n (γ_seq (n / 8) θ)| ≤
        2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ ((2 * n) / k₀)) := by
    intro n hn64
    let m : ℕ := n / 8; have hm : 8 ≤ m := by dsimp [m]; omega
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    have hδ_pos : 0 < r₀ / (4 * (m : ℝ)) := by positivity
    have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
    have hγ_in_K : ∀ θ, γ_seq m θ ∈ K := fun θ ↦
      interior_subset (hcl_sub_int hm (frontier_subset_closure
        (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ hδ_pos θ)))
    have hg_cont : Continuous (g_bd n) :=
      (hu_res_mem n).continuousOn.comp_continuous hγ_c2.continuous hγ_in_K
    have hg_per : Function.Periodic (g_bd n) (2 * Real.pi) := fun θ ↦ by
      dsimp only [g_bd, γ_seq]; rw [periodic_supportEnvelopeCurve hH_env.1 θ]
    have hg_bd_E : ∀ θ, |g_bd n θ| ≤ bestHarmonicPolyApproxError n K u := fun θ ↦
      hu_res_bd n (γ_seq m θ) (hγ_in_K θ)
    have hE_nn : 0 ≤ bestHarmonicPolyApproxError n K u := bestHarmonicPolyApproxError_nonneg n K u
    have hiter_reg : ∀ k : ℕ, Continuous ((dlOperator (H_seq m))^[k] (g_bd n)) ∧
        Function.Periodic ((dlOperator (H_seq m))^[k] (g_bd n)) (2 * Real.pi) ∧
        (∀ θ, |((dlOperator (H_seq m))^[k] (g_bd n)) θ| ≤ bestHarmonicPolyApproxError n K u) := by
      intro k; induction k with
      | zero => exact ⟨hg_cont, hg_per, hg_bd_E⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨continuous_dlOperator hH_env.1 hr₀ hδ_pos ih.1, periodic_dlOperator hH_env.1 _,
          fun θ ↦ abs_dlOperator_le hH_env.1 hr₀ hδ_pos ih.1 ih.2.2 θ⟩
    have hμ_cont : Continuous (μ_seq n) := continuous_const.add
      (continuous_sum_range _ (fun j ↦ (hiter_reg (2 * j)).1.sub (hiter_reg (2 * j + 1)).1) n)
    have hμ_per : Function.Periodic (μ_seq n) (2 * Real.pi) := fun θ ↦ by
      dsimp only [μ_seq]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hiter_reg (2 * j)).2.1 θ, (hiter_reg (2 * j + 1)).2.1 θ]
    have hosc_dec : ∀ k θ φ, |((dlOperator (H_seq m))^[k] (g_bd n)) θ -
        ((dlOperator (H_seq m))^[k] (g_bd n)) φ| ≤
        2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ (k / k₀) := fun k θ φ ↦
      abs_iterate_dlOperator_sub_le hH_env.1 hr₀ hδ_pos hη₀_lt1
        (hdob hH_env.1 hδ_pos) hg_cont hg_per hg_bd_E k θ φ
    have hμ_bd : ∀ θ, |μ_seq n θ| ≤ C_μ * bestHarmonicPolyApproxError n K u := fun θ ↦ by
      have hterm0 : |(1 / 2) * ((dlOperator (H_seq m))^[2 * n] (g_bd n)) 0| ≤
          (1 / 2) * bestHarmonicPolyApproxError n K u := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left ((hiter_reg (2 * n)).2.2 0) (by norm_num)
      have htermj : ∀ j ∈ Finset.range n,
          |((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
            ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ| ≤
            2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ (j / k₀) := fun j _ ↦ by
        have hstep := abs_sub_dlOperator_le hH_env.1 hr₀ hδ_pos (hiter_reg (2 * j)).1
          (fun t s ↦ hosc_dec (2 * j) t s) θ
        rw [show (dlOperator (H_seq m))^[2 * j + 1] (g_bd n) =
            dlOperator (H_seq m) ((dlOperator (H_seq m))^[2 * j] (g_bd n)) by
          rw [Function.iterate_succ_apply']]
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact pow_le_pow_of_le_one (by linarith) (by linarith)
          (Nat.div_le_div_right (by omega : j ≤ 2 * j))
      have hsum_bd : |∑ j ∈ Finset.range n,
          (((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
            ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ)| ≤
          (2 * (k₀ : ℝ) / η₀) * bestHarmonicPolyApproxError n K u := by
        calc |∑ j ∈ Finset.range n,
                (((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
                  ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ)|
            ≤ ∑ j ∈ Finset.range n,
                |((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
                  ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n,
                (2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ (j / k₀)) :=
              Finset.sum_le_sum htermj
          _ = 2 * bestHarmonicPolyApproxError n K u *
                ∑ j ∈ Finset.range n, (1 - η₀) ^ (j / k₀) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * bestHarmonicPolyApproxError n K u * ((k₀ : ℝ) / η₀) :=
              mul_le_mul_of_nonneg_left (sum_pow_div_le hk₀ hη₀_pos hη₀_lt1 n) (by positivity)
          _ = (2 * (k₀ : ℝ) / η₀) * bestHarmonicPolyApproxError n K u := by ring
      calc |μ_seq n θ|
          ≤ |(1 / 2) * ((dlOperator (H_seq m))^[2 * n] (g_bd n)) 0| +
              |∑ j ∈ Finset.range n, (((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
                ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ)| := abs_add_le _ _
        _ ≤ (1 / 2) * bestHarmonicPolyApproxError n K u +
              (2 * (k₀ : ℝ) / η₀) * bestHarmonicPolyApproxError n K u :=
            add_le_add hterm0 hsum_bd
        _ = C_μ * bestHarmonicPolyApproxError n K u := by dsimp [C_μ]; ring
    have hpot_err : ∀ θ,
        |dlPotential (H_seq m) (μ_seq n) (γ_seq m θ) - u_res n (γ_seq m θ)| ≤
          2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ ((2 * n) / k₀) := fun θ ↦ by
      rw [dlPotential_boundary hH_env.1 hr₀ hδ_pos hμ_per θ]
      have hTμ : dlOperator (H_seq m) (μ_seq n) θ =
          (1 / 2) * ((dlOperator (H_seq m))^[2 * n] (g_bd n)) 0 +
            ∑ j ∈ Finset.range n,
              (((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ -
                ((dlOperator (H_seq m))^[2 * (j + 1)] (g_bd n)) θ) := by
        let F_sum : ℕ → ℝ → ℝ := fun j t ↦
          ((dlOperator (H_seq m))^[2 * j] (g_bd n)) t -
            ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) t
        have hF_c : ∀ j, Continuous (F_sum j) := fun j ↦
          (hiter_reg (2 * j)).1.sub (hiter_reg (2 * j + 1)).1
        have hμ_eq : μ_seq n = fun t ↦
            (1 / 2) * ((dlOperator (H_seq m))^[2 * n] (g_bd n)) 0 +
              ∑ j ∈ Finset.range n, F_sum j t := rfl
        rw [hμ_eq, dlOperator_add hH_env.1 hr₀ hδ_pos continuous_const
          (continuous_sum_range F_sum hF_c n), dlOperator_const hH_env.1 hr₀ hδ_pos,
          dlOperator_finset_sum_range hH_env.1 hr₀ hδ_pos F_sum hF_c n θ]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [F_sum]
        rw [dlOperator_sub hH_env.1 hr₀ hδ_pos (hiter_reg (2 * j)).1 (hiter_reg (2 * j + 1)).1]
        have h1 : dlOperator (H_seq m) ((dlOperator (H_seq m))^[2 * j] (g_bd n)) =
            (dlOperator (H_seq m))^[2 * j + 1] (g_bd n) :=
          (Function.iterate_succ_apply' _ _ _).symm
        have h2 : dlOperator (H_seq m) ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) =
            (dlOperator (H_seq m))^[2 * (j + 1)] (g_bd n) := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
          exact (Function.iterate_succ_apply' (dlOperator (H_seq m)) (2 * j + 1) (g_bd n)).symm
        rw [h1, h2]
      have htelesc : (∑ j ∈ Finset.range n,
            (((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
              ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ)) +
          (∑ j ∈ Finset.range n,
            (((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ -
              ((dlOperator (H_seq m))^[2 * (j + 1)] (g_bd n)) θ)) =
          g_bd n θ - ((dlOperator (H_seq m))^[2 * n] (g_bd n)) θ := by
        rw [← Finset.sum_add_distrib]
        have heq : ∑ j ∈ Finset.range n,
            ((((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
              ((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ) +
            (((dlOperator (H_seq m))^[2 * j + 1] (g_bd n)) θ -
              ((dlOperator (H_seq m))^[2 * (j + 1)] (g_bd n)) θ)) =
            ∑ j ∈ Finset.range n,
              (((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ -
                ((dlOperator (H_seq m))^[2 * (j + 1)] (g_bd n)) θ) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq, Finset.sum_range_sub' (fun j ↦ ((dlOperator (H_seq m))^[2 * j] (g_bd n)) θ) n]
        simp
      have hdiff : μ_seq n θ + dlOperator (H_seq m) (μ_seq n) θ - u_res n (γ_seq m θ) =
          ((dlOperator (H_seq m))^[2 * n] (g_bd n)) 0 -
            ((dlOperator (H_seq m))^[2 * n] (g_bd n)) θ := by
        rw [hTμ]; dsimp only [μ_seq]
        have hg_eq : u_res n (γ_seq m θ) = g_bd n θ := rfl
        linarith [htelesc, hg_eq]
      rw [hdiff]; exact hosc_dec (2 * n) 0 θ
    exact ⟨hμ_cont, hμ_per, hμ_bd, hpot_err⟩
  let Q_op : ℕ → ℂ[X] := fun n ↦
    let m : ℕ := n / 8
    polyIntervalIntegral 0 (2 * Real.pi) (8 * m - 1) fun θ ↦
      Polynomial.C (((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ)) *
        fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)
  let q_op : ℕ → ℂ → ℝ := fun n z ↦ ((Q_op n).eval z).re
  let h : ℕ → (ℂ → ℝ) := fun n z ↦ if 64 ≤ n then u_star n z + q_op n z else u_star n z
  have hh_deg : ∀ n ≥ 1, IsHarmonicPolyOfDeg n (h n) := fun n _ ↦ by
    by_cases hn64 : 64 ≤ n
    · have heq : h n = fun z ↦ u_star n z + q_op n z := funext fun z ↦ by simp [h, hn64]
      rw [heq]
      refine (hu_star_deg n).add (isHarmonicPolyOfDeg_iff.mpr ⟨Q_op n, ?_, fun _ ↦ rfl⟩)
      exact (natDegree_polyIntervalIntegral_le _ _ _ _).trans (by omega)
    · have heq : h n = u_star n := funext fun z ↦ by simp [h, hn64]
      rw [heq]; exact hu_star_deg n
  have hQ_eval : ∀ {n : ℕ}, 64 ≤ n → ∀ z : ℂ,
      (Q_op n).eval z = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq (n / 8)) θ * (μ_seq n θ : ℂ) *
          (fastCauchyKernelSqPoly l (n / 8) (Complex.exp (-((θ : ℂ) * I)))
            (γ_seq (n / 8) θ)).eval z := by
    intro n hn64 z
    let m : ℕ := n / 8; have hm : 8 ≤ m := by dsimp [m]; omega
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
    have hμ_c := (hμ_props hn64).1
    have hg_cont : Continuous fun θ : ℝ ↦
        ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ) :=
      (continuous_const.mul (hγ_c2.continuous_deriv one_le_two)).mul
        (Complex.continuous_ofReal.comp hμ_c)
    have hF_deg : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).natDegree ≤
          8 * m - 1 := fun θ _ ↦ natDegree_fastCauchyKernelSqPoly_le hl (by omega) _ _
    have hF_cont : ∀ w : ℂ, ContinuousOn (fun θ : ℝ ↦
        (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval w)
        (uIcc (0 : ℝ) (2 * Real.pi)) := fun w ↦
      (continuous_eval_fastCauchyKernelSqPoly l m hγ_c2.continuous w).continuousOn
    have htot_deg : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        (Polynomial.C (((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ)) *
          fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).natDegree ≤
            8 * m - 1 := fun θ hθ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (hF_deg θ hθ)
    have hint_coeff : ∀ k ≤ 8 * m - 1, IntervalIntegrable (fun θ : ℝ ↦
        (Polynomial.C (((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ)) *
          fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).coeff k)
        volume 0 (2 * Real.pi) := fun k _ ↦
      intervalIntegrable_coeff_C_mul_of_continuousOn
        (hg_cont.intervalIntegrable 0 (2 * Real.pi)) hF_deg hF_cont k
    dsimp [Q_op]
    rw [eval_polyIntervalIntegral htot_deg hint_coeff z]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C]; rfl
  have hdiff_dl_q : ∀ {n : ℕ}, 64 ≤ n → ∀ {z : ℂ}, (∀ θ, γ_seq (n / 8) θ ≠ z) →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq (n / 8)) θ z) - q_op n z =
        (((Real.pi : ℂ) * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (γ_seq (n / 8)) θ * (μ_seq n θ : ℂ) *
            (((fastKernelPoly l (n / 8)).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq (n / 8) θ))) ^ 2 /
                (γ_seq (n / 8) θ - z))).re := by
    intro n hn64 z hne
    let m : ℕ := n / 8; have hm : 8 ≤ m := by dsimp [m]; omega
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
    have hμ_c := (hμ_props hn64).1
    have h1_cont : Continuous fun θ : ℝ ↦ ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ *
        (μ_seq n θ : ℂ) * (γ_seq m θ - z)⁻¹ :=
      (((continuous_const.mul (hγ_c2.continuous_deriv one_le_two)).mul
        (Complex.continuous_ofReal.comp hμ_c)).mul
          ((hγ_c2.continuous.sub continuous_const).inv₀ fun θ ↦ sub_ne_zero.mpr (hne θ)))
    have h2_cont : Continuous fun θ : ℝ ↦ ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ *
        (μ_seq n θ : ℂ) * (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I)))
          (γ_seq m θ)).eval z :=
      ((continuous_const.mul (hγ_c2.continuous_deriv one_le_two)).mul
        (Complex.continuous_ofReal.comp hμ_c)).mul
          (continuous_eval_fastCauchyKernelSqPoly l m hγ_c2.continuous z)
    have hdl_re : ∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ *
          (μ_seq n θ : ℂ) * (γ_seq m θ - z)⁻¹).re := by
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (h1_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      have hcomm' : (∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ *
          (μ_seq n θ : ℂ) * (γ_seq m θ - z)⁻¹).re) = (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ) * (γ_seq m θ - z)⁻¹).re := by
        simpa using hcomm
      rw [← hcomm']
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [dlDensity_eq_re_cauchy hH_env.1 θ z, show ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ *
          (μ_seq n θ : ℂ) * (γ_seq m θ - z)⁻¹ = (μ_seq n θ : ℂ) *
            (((Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ / (γ_seq m θ - z))) by
        rw [div_eq_mul_inv]; ring, Complex.re_ofReal_mul]
    rw [hdl_re, show q_op n z = (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ *
        deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
          (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval z).re from
      congrArg Complex.re (hQ_eval hn64 z), ← Complex.sub_re,
      ← intervalIntegral.integral_sub (h1_cont.intervalIntegrable _ _)
        (h2_cont.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hrem := inv_sub_eval_fastCauchyKernelSqPoly_of_ne l m
      (Complex.exp (-((θ : ℂ) * I))) (hne θ).symm
    calc ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ) * (γ_seq m θ - z)⁻¹ -
          ((Real.pi : ℂ) * I)⁻¹ * deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
            (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I))) (γ_seq m θ)).eval z
        = ((Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
            ((γ_seq m θ - z)⁻¹ - (fastCauchyKernelSqPoly l m (Complex.exp (-((θ : ℂ) * I)))
              (γ_seq m θ)).eval z)) := by ring
      _ = ((Real.pi : ℂ) * I)⁻¹ * (deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
            (((fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))) := by
          rw [hrem]
  have hfat_all : ∀ {m : ℕ}, 8 ≤ m → ∀ {z : ℂ}, z ∈ K → ∀ θ : ℝ,
      Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ) ∈ shirokovFattenedSquare l (B / (m : ℝ)) := by
    intro m hm z hz θ
    have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
    have hnorm_w : ‖Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)‖ ≤ 3 * R₀ := by
      rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_sub_le z (γ_seq m θ)).trans
        (by linarith [mem_closedBall_zero_iff.mp (h_out hz),
          (norm_supportEnvelopeCurve_bounds hH_env.1 hr₀ θ).2])
    have hre_γ : (γ_seq m θ * Complex.exp (-((θ : ℂ) * I))).re = H_seq m θ := by
      dsimp [γ_seq]; rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]; simp
    have hre_z : (z * Complex.exp (-((θ : ℂ) * I))).re ≤ convexSupportFun K θ :=
      re_mul_exp_neg_le_convexSupportFun hK_compact hz θ
    have hre_w : (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)).re ≤ B / (m : ℝ) := by
      rw [mul_sub, Complex.sub_re, mul_comm _ z, mul_comm _ (γ_seq m θ), hre_γ]
      linarith [(hH_env.2 θ).1]
    have hBm_nn : 0 ≤ B / (m : ℝ) := by positivity
    rw [mem_shirokovFattenedSquare_iff]
    refine ⟨?_, hre_w, ?_⟩
    · have := (abs_le.mp
        (Complex.abs_re_le_norm (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)))).1
      dsimp [l]; linarith
    · have := Complex.abs_im_le_norm (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))
      dsimp [l]; linarith
  have hnear : IsNearBestHarmonicPolySeq K u h := by
    rw [isNearBestHarmonicPolySeq_iff]
    refine ⟨hh_deg, 2 + (2 + C_rem / Real.pi) * C_μ,
      by linarith [mul_pos (add_pos two_pos (div_pos hC_rem_pos Real.pi_pos)) hC_μ_pos],
      fun n hn1 ↦ ?_⟩
    by_cases hn64 : 64 ≤ n
    · let m : ℕ := n / 8; have hm : 8 ≤ m := by dsimp [m]; omega
      have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm
      have hδ_pos : 0 < r₀ / (4 * (m : ℝ)) := by positivity
      have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
      have hh_mem : MemHarmonicSpaceOn K (fun z ↦ u z - h n z) :=
        hu.sub (memHarmonicSpaceOn_of_isHarmonicPolyOfDeg (hh_deg n hn1) K)
      rw [uniformNormOn_eq_frontier_of_memHarmonicSpaceOn hK_compact hh_mem]
      refine Complex.uniformNormOn_le_of_forall_le
        (mul_nonneg (by positivity) (bestHarmonicPolyApproxError_nonneg n K u))
        fun z hz_fr ↦ ?_
      have hz_K : z ∈ K := hK_compact.isClosed.frontier_subset hz_fr
      have hz_not_int : z ∉ interior K := hz_fr.2
      have hz_not_cl : z ∉ closure (supportEnvelopeDomain (H_seq m)) := fun hz_cl ↦
        hz_not_int (hcl_sub_int hm hz_cl)
      have hne_z : ∀ θ : ℝ, γ_seq m θ ≠ z := fun θ hEq ↦
        hz_not_cl (hEq ▸ frontier_subset_closure
          (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ hδ_pos θ))
      have hdist_z : ∀ θ ∈ Icc 0 (2 * Real.pi), c₀ / (m : ℝ) ≤ ‖γ_seq m θ - z‖ := fun θ _ ↦ by
        have hcl : γ_seq m θ ∈ closure (supportEnvelopeDomain (H_seq m)) :=
          frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ hδ_pos θ)
        rw [closure_supportEnvelopeDomain_eq hH_env.1 hr₀] at hcl
        have hb_sub : ball (γ_seq m θ) (c₀ / (m : ℝ)) ⊆ K :=
          ball_subset_of_forall_re_le_convexSupportFun_sub hK_compact hK_convex hK_ne fun φ ↦
            (hcl φ).trans ((hH_env.2 φ).2.trans_eq (by dsimp [c₀]; ring))
        by_contra hlt; push Not at hlt
        exact hz_not_int (mem_interior.mpr ⟨_, hb_sub, isOpen_ball,
          by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt⟩)
      obtain ⟨hμ_c, _, hμ_bd, _⟩ := hμ_props hn64
      have hE_nn : 0 ≤ bestHarmonicPolyApproxError n K u := bestHarmonicPolyApproxError_nonneg n K u
      have hw_ext_bd : |∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z| ≤
          2 * C_μ * bestHarmonicPolyApproxError n K u := by
        have hdl_c : Continuous fun θ ↦ dlDensity (H_seq m) θ z := by
          rw [show (fun θ ↦ dlDensity (H_seq m) θ z) = fun θ ↦ (1 / Real.pi) *
              ((H_seq m θ - (z * Complex.exp (-((θ : ℂ) * I))).re) /
                ‖γ_seq m θ - z‖ ^ 2) * (H_seq m θ + deriv (deriv (H_seq m)) θ) from
            funext fun θ ↦ dlDensity_eq_formula _ θ z]
          have hHc := (isSupportEnvelope_iff.mp hH_env.1).1.continuous
          have hc2 :=
            (contDiff_succ_iff_deriv (n := 2) |>.mp (isSupportEnvelope_iff.mp hH_env.1).1).2.2
          have hexp_c : Continuous fun θ : ℝ ↦ Complex.exp (-((θ : ℂ) * I)) :=
            Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg
          exact (continuous_const.mul ((hHc.sub (Complex.continuous_re.comp
            (continuous_const.mul hexp_c))).div
              ((hγ_c2.continuous.sub continuous_const).norm.pow 2) fun θ ↦
                (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_z θ)))).ne')).mul
            (hHc.add (hc2.continuous_deriv one_le_two))
        have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z‖ ≤
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (C_μ * bestHarmonicPolyApproxError n K u) * |dlDensity (H_seq m) θ z| := by
          refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
            (Eventually.of_forall fun θ _ ↦ ?_)
            ((hdl_c.abs.const_mul _).intervalIntegrable 0 (2 * Real.pi))
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hμ_bd θ) (abs_nonneg _)
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
        have htv := integral_abs_dlDensity_le_two hH_env.1 hr₀ hδ_pos hz_not_cl
        calc |∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z|
            ≤ C_μ * bestHarmonicPolyApproxError n K u * 2 :=
              h1.trans (mul_le_mul_of_nonneg_left htv (by positivity))
          _ = 2 * C_μ * bestHarmonicPolyApproxError n K u := by ring
      have hrem_bd : |(∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z) -
          q_op n z| ≤ (C_rem / Real.pi) * C_μ * bestHarmonicPolyApproxError n K u := by
        rw [hdiff_dl_q hn64 hne_z]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_inv, norm_mul, norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        have hμ_co : Continuous fun θ : ℝ ↦ (μ_seq n θ : ℂ) := Complex.continuous_ofReal.comp hμ_c
        have hrem_int := hC_rem (g := fun θ ↦ (μ_seq n θ : ℂ)) hδ_pos hH_env.1 (by omega)
          (by positivity : 0 ≤ C_μ * bestHarmonicPolyApproxError n K u)
          hμ_co.continuousOn
          (fun θ _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hμ_bd θ)
          hdist_z (fun θ _ ↦ hfat_all hm hz_K θ)
        have hnorm_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
            (((fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))‖ ≤
            C_rem * (C_μ * bestHarmonicPolyApproxError n K u) := by
          refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
            (Eventually.of_forall fun θ _ ↦ ?_) ?_).trans hrem_int
          · rw [norm_mul, norm_mul, norm_div, Complex.norm_pow, mul_comm ‖deriv (γ_seq m) θ‖]
          · refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le Real.two_pi_pos.le]
            have hw_c : ContinuousOn (fun θ : ℝ ↦ (fastKernelPoly l m).eval
                (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) (Icc 0 (2 * Real.pi)) :=
              (fastKernelPoly l m).continuous.comp_continuousOn
                (((Complex.continuous_exp.comp
                  (Complex.continuous_ofReal.mul continuous_const).neg).mul
                    (continuous_const.sub hγ_c2.continuous)).continuousOn)
            exact ((hμ_co.continuousOn.norm.mul
              (hγ_c2.continuous_deriv one_le_two).norm.continuousOn).mul
              ((hw_c.norm.pow 2).div ((hγ_c2.continuous.sub continuous_const).norm.continuousOn)
                fun θ hθ ↦ (lt_of_lt_of_le (by positivity) (hdist_z θ hθ)).ne'))
        exact (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq (by ring)
      have hsplit : u z - h n z = u_res n z - q_op n z := by
        dsimp [h, u_res]; simp [hn64]; ring
      rw [Real.norm_eq_abs, hsplit]
      have hq_bd :
          |q_op n z| ≤ (2 + C_rem / Real.pi) * C_μ * bestHarmonicPolyApproxError n K u := by
        have htri := abs_sub (∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z)
          ((∫ θ in (0 : ℝ)..(2 * Real.pi), μ_seq n θ * dlDensity (H_seq m) θ z) - q_op n z)
        rw [sub_sub_cancel] at htri; linarith
      calc |u_res n z - q_op n z| ≤ |u_res n z| + |q_op n z| := abs_sub _ _
        _ ≤ bestHarmonicPolyApproxError n K u +
              (2 + C_rem / Real.pi) * C_μ * bestHarmonicPolyApproxError n K u :=
            add_le_add (hu_res_bd n z hz_K) hq_bd
        _ ≤ (2 + (2 + C_rem / Real.pi) * C_μ) * bestHarmonicPolyApproxError n K u := by
            nlinarith [hE_nn]
    · have hcongr : Complex.uniformNormOn (fun z ↦ u z - h n z) K =
          Complex.uniformNormOn (fun z ↦ u z - u_star n z) K :=
        congrArg sSup (Set.image_congr fun z _ ↦ congrArg norm (by simp [h, hn64]))
      rw [hcongr, hu_star_err n]
      nlinarith [bestHarmonicPolyApproxError_nonneg n K u,
        mul_pos (add_pos two_pos (div_pos hC_rem_pos Real.pi_pos)) hC_μ_pos]
  refine ⟨h, hnear, fun E hE_compact hE_sub ↦ ?_⟩
  obtain ⟨d, hd_pos, hd_E⟩ := exists_re_le_convexSupportFun_sub_of_isCompact
    hK_compact hE_compact hE_sub
  let d' : ℝ := min d R₀; have hd'_pos : 0 < d' := lt_min hd_pos hR₀
  let ε_E : ℝ := d' / (2 * l)
  have hε_pos : 0 < ε_E := div_pos hd'_pos (by positivity)
  have hε_lt1 : ε_E < 1 := by
    dsimp [ε_E, l]; rw [div_lt_one (by positivity)]; linarith [min_le_right d R₀]
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exists_norm_eval_fastKernelPoly_le_exp_of_re_le hl hε_pos hε_lt1
  have hlog_neg : Real.log (1 - η₀) < 0 := Real.log_neg (by linarith) (by linarith)
  let c_dob : ℝ := (-Real.log (1 - η₀)) / (2 * (k₀ : ℝ))
  have hc_dob_pos : 0 < c_dob := by
    have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
    dsimp [c_dob]; exact div_pos (by linarith) (by positivity)
  let c : ℝ := min (ε_E / 192) (c_dob / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (half_pos hc_dob_pos)
  refine ⟨c, hc_pos, ?_⟩
  let M_pot : ℝ := 2 * (Complex.uniformNormOn u K + 1)
  let M_kern : ℝ := C_μ * (Complex.uniformNormOn u K + 1) * (64 * R₀ ^ 2 / r₀) *
    (2 * C_exp ^ 2) / (Real.pi * d')
  have hM_nn : 0 ≤ M_pot + M_kern := by
    have := Complex.uniformNormOn_nonneg u K; dsimp [M_pot, M_kern]; positivity
  let N₀ : ℕ := max (max 64 k₀) (8 * (Nat.ceil (4 * R₀ / d') + 8))
  refine ereal_limsup_mul_exp_eq_zero_of_eventually_le
    (Eventually.of_forall fun n ↦ Complex.uniformNormOn_nonneg _ E)
    (C := M_pot + M_kern) (c₀ := 2 * c)
    (by linarith) (Filter.eventually_atTop.mpr ⟨N₀, fun n hnN₀ ↦ ?_⟩)
  have hn64 : 64 ≤ n := (le_max_left 64 k₀).trans ((le_max_left _ _).trans hnN₀)
  have hnk₀ : k₀ ≤ n := (le_max_right 64 k₀).trans ((le_max_left _ _).trans hnN₀)
  let m : ℕ := n / 8; have hm8 : 8 ≤ m := by dsimp [m]; omega
  have hm_ge : 4 * R₀ / d' < m := by
    have h1 : 8 * (Nat.ceil (4 * R₀ / d') + 8) ≤ n := (le_max_right _ _).trans hnN₀
    have h2 : Nat.ceil (4 * R₀ / d') + 8 ≤ m := by dsimp [m]; omega
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (4 * R₀ / d') < m))
  have hH_env := isSupportEnvelope_smoothSupportFun hK_compact hr₀ hrR hK_in h_out hm8
  have hδ_pos : 0 < r₀ / (4 * (m : ℝ)) := by positivity
  have hγ_c2 := contDiff_supportEnvelopeCurve hH_env.1
  obtain ⟨hμ_c, hμ_p, hμ_bd, hpot_err⟩ := hμ_props hn64
  have hE_le_u : bestHarmonicPolyApproxError n K u ≤ Complex.uniformNormOn u K + 1 := by
    linarith [bestHarmonicPolyApproxError_le_uniformNormOn n K u]
  have hpot_cl_bd : ∀ z ∈ closure (supportEnvelopeDomain (H_seq m)),
      |u_res n z - dlPotential (H_seq m) (μ_seq n) z| ≤
        2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ ((2 * n) / k₀) := by
    have hcl_comp : IsCompact (closure (supportEnvelopeDomain (H_seq m))) :=
      (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset isClosed_closure
        (closure_supportEnvelopeDomain_subset_closedBall hH_env.1 hr₀)
    have hmem_diff : MemHarmonicSpaceOn (closure (supportEnvelopeDomain (H_seq m)))
        (fun z ↦ u_res n z - dlPotential (H_seq m) (μ_seq n) z) :=
      ((hu_res_mem n).mono ((hcl_sub_int hm8).trans interior_subset)).sub
        (memHarmonicSpaceOn_dlPotential hH_env.1 hr₀ hδ_pos hμ_c hμ_p)
    have hsup_eq := uniformNormOn_eq_frontier_of_memHarmonicSpaceOn hcl_comp hmem_diff
    have hfr_sub : frontier (closure (supportEnvelopeDomain (H_seq m))) ⊆
        frontier (supportEnvelopeDomain (H_seq m)) := by
      rw [frontier, closure_closure, interior_closure_supportEnvelopeDomain hH_env.1 hr₀,
        (isOpen_supportEnvelopeDomain hH_env.1).frontier_eq]
    have hfr_bd : Complex.uniformNormOn
        (fun z ↦ u_res n z - dlPotential (H_seq m) (μ_seq n) z)
        (frontier (closure (supportEnvelopeDomain (H_seq m)))) ≤
        2 * bestHarmonicPolyApproxError n K u * (1 - η₀) ^ ((2 * n) / k₀) := by
      refine Complex.uniformNormOn_le_of_forall_le (mul_nonneg (mul_nonneg zero_le_two
        (bestHarmonicPolyApproxError_nonneg n K u)) (pow_nonneg (by linarith) _)) fun w hw ↦ ?_
      have hw_fr : w ∈ frontier (supportEnvelopeDomain (H_seq m)) := hfr_sub hw
      rw [frontier_supportEnvelopeDomain_eq_image hH_env.1 hr₀ hδ_pos] at hw_fr
      obtain ⟨φ, -, rfl⟩ := hw_fr
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hpot_err φ
    intro z hz
    have h1 := Complex.norm_le_uniformNormOn_of_isCompact hcl_comp hmem_diff.continuousOn hz
    rw [Real.norm_eq_abs, hsup_eq] at h1; exact h1.trans hfr_bd
  have hdob_exp : (1 - η₀) ^ ((2 * n) / k₀) ≤ Real.exp (-(2 * c) * (n : ℝ)) := by
    have h1 : (1 - η₀) ^ ((2 * n) / k₀) =
        Real.exp ((((2 * n) / k₀ : ℕ) : ℝ) * Real.log (1 - η₀)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h1]; refine Real.exp_le_exp.mpr ?_
    have hdiv_ge : (n : ℝ) / (k₀ : ℝ) ≤ (((2 * n) / k₀ : ℕ) : ℝ) := by
      have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hk₀_pos]
      have hnat : n ≤ ((2 * n) / k₀) * k₀ := by
        have := Nat.div_add_mod (2 * n) k₀
        have := Nat.mod_lt (2 * n) (by omega : 0 < k₀)
        have hmul : k₀ * ((2 * n) / k₀) = ((2 * n) / k₀) * k₀ := mul_comm _ _
        omega
      exact_mod_cast hnat
    have hc_le : 2 * c ≤ c_dob := by linarith [min_le_right (ε_E / 192) (c_dob / 2)]
    have h2 : (((2 * n) / k₀ : ℕ) : ℝ) * Real.log (1 - η₀) ≤
        ((n : ℝ) / (k₀ : ℝ)) * Real.log (1 - η₀) :=
      mul_le_mul_of_nonpos_right hdiv_ge hlog_neg.le
    have h3 : ((n : ℝ) / (k₀ : ℝ)) * Real.log (1 - η₀) = -(2 * c_dob) * (n : ℝ) := by
      have hk₀_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [c_dob]; field_simp [hk₀_ne]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine Complex.uniformNormOn_le_of_forall_le
    (mul_nonneg hM_nn (Real.exp_pos _).le) fun z hzE ↦ ?_
  have hzK : z ∈ K := interior_subset (hE_sub hzE)
  have h2R_lt : 2 * R₀ / (m : ℝ) < d' / 2 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hm_pos]; linarith [(div_lt_iff₀ hd'_pos).mp hm_ge]
  have hz_re_margin : ∀ φ : ℝ, (z * Complex.exp (-((φ : ℂ) * I))).re ≤ H_seq m φ - d' / 2 :=
    fun φ ↦ by linarith [hd_E z hzE φ, (hH_env.2 φ).1, min_le_left d R₀]
  have hz_in_Ω : z ∈ supportEnvelopeDomain (H_seq m) := by
    rw [mem_supportEnvelopeDomain_iff]; intro φ; linarith [hz_re_margin φ]
  have hγ_ne_z : ∀ θ : ℝ, γ_seq m θ ≠ z := fun θ hEq ↦ by
    have hmem := supportEnvelopeCurve_mem_frontier hH_env.1 hr₀ hδ_pos θ
    dsimp [γ_seq] at hEq
    rw [(isOpen_supportEnvelopeDomain hH_env.1).frontier_eq, hEq] at hmem; exact hmem.2 hz_in_Ω
  have hw_exp : ∀ θ : ℝ, ‖((fastKernelPoly l m).eval
      (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z)‖ ≤
      (2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ)) := fun θ ↦ by
    let w : ℂ := Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ)
    have hre_γ : (γ_seq m θ * Complex.exp (-((θ : ℂ) * I))).re = H_seq m θ := by
      dsimp [γ_seq]; rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]; simp
    have hw_re : w.re ≤ -ε_E * l := by
      dsimp [w, ε_E]; rw [mul_sub, Complex.sub_re, mul_comm _ z, mul_comm _ (γ_seq m θ), hre_γ]
      have := hz_re_margin θ; field_simp [hl.ne']; linarith
    have hw_norm : ‖w‖ ≤ 3 * R₀ := by
      dsimp [w]; rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_sub_le z (γ_seq m θ)).trans
        (by linarith [mem_closedBall_zero_iff.mp (h_out hzK),
          (norm_supportEnvelopeCurve_bounds hH_env.1 hr₀ θ).2])
    have hw_sq : w ∈ shirokovSquare l := by
      rw [mem_shirokovSquare_iff]
      have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
      have h2 := Complex.abs_im_le_norm w
      refine ⟨by dsimp [l]; linarith, hw_re.trans (by linarith [mul_pos hε_pos hl]),
        by dsimp [l]; linarith⟩
    have hP_bd := hC_exp m (by omega) w hw_sq hw_re
    have hdist_lo : d' / 2 ≤ ‖γ_seq m θ - z‖ := by
      have hn_eq : ‖γ_seq m θ - z‖ = ‖w‖ := by
        dsimp [w]; rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
      rw [hn_eq]
      have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
      have he : ε_E * l = d' / 2 := by dsimp [ε_E]; field_simp [hl.ne']
      linarith
    rw [norm_div, Complex.norm_pow]
    have hsq_bd : ‖(fastKernelPoly l m).eval w‖ ^ 2 ≤
        C_exp ^ 2 * Real.exp (-(ε_E / 6) * (m : ℝ)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hP_bd 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      exact congrArg (C_exp ^ 2 * ·) (congrArg Real.exp (by push_cast; ring))
    exact (div_le_div₀ (by positivity) hsq_bd (by positivity) hdist_lo).trans_eq
      (by field_simp [hd'_pos.ne'])
  have htot_len := integral_norm_deriv_supportEnvelopeCurve_le hH_env.1 hr₀ hrR hδ_pos
  have hkern_bd : |dlPotential (H_seq m) (μ_seq n) z - q_op n z| ≤
      M_kern * Real.exp (-(2 * c) * (n : ℝ)) := by
    rw [dlPotential_of_mem hz_in_Ω, hdiff_dl_q hn64 hγ_ne_z]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_inv, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hμ_le_u : ∀ θ, ‖(μ_seq n θ : ℂ)‖ ≤ C_μ * (Complex.uniformNormOn u K + 1) := fun θ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hμ_bd θ).trans (mul_le_mul_of_nonneg_left hE_le_u hC_μ_pos.le)
    have hint_norm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
        (((fastKernelPoly l m).eval
          (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))‖ ≤
        C_μ * (Complex.uniformNormOn u K + 1) * (64 * R₀ ^ 2 / r₀) * (2 * C_exp ^ 2 / d') *
          Real.exp (-(ε_E / 6) * (m : ℝ)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
        (Eventually.of_forall fun θ _ ↦ ?_)
        ((((hγ_c2.continuous_deriv one_le_two).norm.mul_const
          (C_μ * (Complex.uniformNormOn u K + 1))).mul_const
          ((2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ)))).intervalIntegrable
            _ _)).trans ?_
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hμ_le_u θ) (norm_nonneg _))
          (hw_exp θ) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
            (mul_nonneg hC_μ_pos.le (add_nonneg (Complex.uniformNormOn_nonneg u K) zero_le_one)))
      · simp only [intervalIntegral.integral_mul_const]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htot_len
            (mul_nonneg hC_μ_pos.le (add_nonneg (Complex.uniformNormOn_nonneg u K) zero_le_one)))
          (by positivity : 0 ≤ (2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ)))
        linarith [show (64 * R₀ ^ 2 / r₀) * (C_μ * (Complex.uniformNormOn u K + 1)) *
            ((2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ))) =
          C_μ * (Complex.uniformNormOn u K + 1) * (64 * R₀ ^ 2 / r₀) * (2 * C_exp ^ 2 / d') *
            Real.exp (-(ε_E / 6) * (m : ℝ)) by ring]
    have hexp_cmp : Real.exp (-(ε_E / 6) * (m : ℝ)) ≤ Real.exp (-(2 * c) * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmn : (n : ℝ) ≤ 16 * (m : ℝ) := by
        have : n ≤ 16 * m := by dsimp [m]; omega
        exact_mod_cast this
      have hc_le : c ≤ ε_E / 192 := min_le_left _ _
      nlinarith [hε_pos, Nat.cast_nonneg (α := ℝ) n]
    calc Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (γ_seq m) θ * (μ_seq n θ : ℂ) *
            (((fastKernelPoly l m).eval
              (Complex.exp (-((θ : ℂ) * I)) * (z - γ_seq m θ))) ^ 2 / (γ_seq m θ - z))‖
        ≤ Real.pi⁻¹ * (C_μ * (Complex.uniformNormOn u K + 1) * (64 * R₀ ^ 2 / r₀) *
            (2 * C_exp ^ 2 / d') * Real.exp (-(ε_E / 6) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = M_kern * Real.exp (-(ε_E / 6) * (m : ℝ)) := by
          dsimp [M_kern]; field_simp [Real.pi_pos.ne', hd'_pos.ne']
      _ ≤ M_kern * Real.exp (-(2 * c) * (n : ℝ)) := by
          have hMk_nn : 0 ≤ M_kern := by
            have := Complex.uniformNormOn_nonneg u K; dsimp [M_kern]; positivity
          exact mul_le_mul_of_nonneg_left hexp_cmp hMk_nn
  have hpot_z_bd : |u_res n z - dlPotential (H_seq m) (μ_seq n) z| ≤
      M_pot * Real.exp (-(2 * c) * (n : ℝ)) := by
    have h1 := hpot_cl_bd z (subset_closure hz_in_Ω)
    have h2 : 2 * bestHarmonicPolyApproxError n K u ≤ M_pot := by dsimp [M_pot]; linarith
    have hMp_nn : 0 ≤ M_pot := by
      have := Complex.uniformNormOn_nonneg u K; dsimp [M_pot]; positivity
    calc |u_res n z - dlPotential (H_seq m) (μ_seq n) z|
        ≤ M_pot * (1 - η₀) ^ ((2 * n) / k₀) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _))
      _ ≤ M_pot * Real.exp (-(2 * c) * (n : ℝ)) := mul_le_mul_of_nonneg_left hdob_exp hMp_nn
  have hsplit_z : u z - h n z = (u_res n z - dlPotential (H_seq m) (μ_seq n) z) +
      (dlPotential (H_seq m) (μ_seq n) z - q_op n z) := by
    dsimp [h, u_res]; simp [hn64]; ring
  rw [Real.norm_eq_abs, hsplit_z]
  calc |(u_res n z - dlPotential (H_seq m) (μ_seq n) z) +
          (dlPotential (H_seq m) (μ_seq n) z - q_op n z)|
      ≤ |u_res n z - dlPotential (H_seq m) (μ_seq n) z| +
          |dlPotential (H_seq m) (μ_seq n) z - q_op n z| := abs_add_le _ _
    _ ≤ M_pot * Real.exp (-(2 * c) * (n : ℝ)) + M_kern * Real.exp (-(2 * c) * (n : ℝ)) :=
        add_le_add hpot_z_bd hkern_bd
    _ = (M_pot + M_kern) * Real.exp (-(2 * c) * (n : ℝ)) := by ring

/-! ### 3. Translation Invariance, Theorem 4, and Non-Vacuity Witness -/

private lemma memHarmonicSpaceOn_image_sub {K : Set ℂ} {u : ℂ → ℝ}
    (hu : MemHarmonicSpaceOn K u) (z₀ : ℂ) :
    MemHarmonicSpaceOn ((fun z ↦ z - z₀) '' K) (fun w ↦ u (w + z₀)) := by
  rw [memHarmonicSpaceOn_iff] at hu ⊢
  refine ⟨hu.1.comp (continuousOn_id.add continuousOn_const) fun w ⟨z, hz, hEq⟩ ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [← hEq] using hz
  · have hint_eq : interior ((fun z ↦ z - z₀) '' K) = (fun z ↦ z - z₀) '' interior K := by
      simpa using ((Homeomorph.subRight z₀).image_interior K).symm
    rw [hint_eq] at hw
    obtain ⟨z, hz_int, rfl⟩ := hw
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    obtain ⟨F, hFa, hFre⟩ := (hu.2.mono hball).exists_analyticOnNhd_ball_re_eq
    have hadd_an : AnalyticAt ℂ (fun x : ℂ ↦ x + z₀) (z - z₀) :=
      (analyticAt_id (𝕜 := ℂ)).add (analyticAt_const (𝕜 := ℂ))
    have hG_an : AnalyticAt ℂ (fun x ↦ F (x + z₀)) (z - z₀) :=
      AnalyticAt.comp (g := F) (f := fun x : ℂ ↦ x + z₀) (x := z - z₀)
        (by simpa [sub_add_cancel] using hFa z (mem_ball_self hr_pos)) hadd_an
    refine (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (z - z₀) hr_pos) fun x hx ↦ ?_)).mp
        hG_an.harmonicAt_re
    have hx_ball : x + z₀ ∈ ball z r := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      rwa [show x + z₀ - z = x - (z - z₀) by ring]
    exact hFre hx_ball

private lemma isHarmonicPolyOfDeg_shift {n : ℕ} {h : ℂ → ℝ} (hh : IsHarmonicPolyOfDeg n h)
    (c : ℂ) : IsHarmonicPolyOfDeg n (fun z ↦ h (z + c)) := by
  obtain ⟨P, hP_deg, hP_eq⟩ := isHarmonicPolyOfDeg_iff.mp hh
  exact isHarmonicPolyOfDeg_iff.mpr ⟨P.comp (X + C c), (natDegree_comp_X_add_C_le c).trans hP_deg,
    fun z ↦ by simp [hP_eq (z + c), Polynomial.eval_comp]⟩

private lemma bestHarmonicPolyApproxError_image_sub (n : ℕ) (K : Set ℂ) (z₀ : ℂ) (u : ℂ → ℝ) :
    bestHarmonicPolyApproxError n ((fun z ↦ z - z₀) '' K) (fun w ↦ u (w + z₀)) =
      bestHarmonicPolyApproxError n K u := by
  have hne0 : {h : ℂ → ℝ | IsHarmonicPolyOfDeg n h}.Nonempty :=
    ⟨fun _ ↦ 0, isHarmonicPolyOfDeg_zero n⟩
  apply le_antisymm
  · rw [bestHarmonicPolyApproxError_def n K u]; refine le_csInf (hne0.image _) ?_
    rintro _ ⟨h, hh_deg, rfl⟩; dsimp only
    have hsup : Complex.uniformNormOn (fun w ↦ u (w + z₀) - h (w + z₀)) ((fun z ↦ z - z₀) '' K) =
        Complex.uniformNormOn (fun z ↦ u z - h z) K :=
      uniformNormOn_image_sub K z₀ (fun z ↦ u z - h z)
    rw [← hsup]; exact bestHarmonicPolyApproxError_le (isHarmonicPolyOfDeg_shift hh_deg z₀)
  · rw [bestHarmonicPolyApproxError_def n ((fun z ↦ z - z₀) '' K) (fun w ↦ u (w + z₀))]
    refine le_csInf (hne0.image _) ?_
    rintro _ ⟨h, hh_deg, rfl⟩; dsimp only
    have hsup : Complex.uniformNormOn (fun z ↦ u z - h (z - z₀)) K =
        Complex.uniformNormOn (fun w ↦ u (w + z₀) - h w) ((fun z ↦ z - z₀) '' K) := by
      rw [← uniformNormOn_image_sub K z₀]
      exact congrArg sSup (Set.image_congr fun w _ ↦ by simp)
    have hsh : IsHarmonicPolyOfDeg n (fun z ↦ h (z - z₀)) := by
      simpa [sub_eq_add_neg] using isHarmonicPolyOfDeg_shift hh_deg (-z₀)
    rw [← hsup]; exact bestHarmonicPolyApproxError_le hsh

/-- **Theorem 4 (`\label{th2}`) — Near-best harmonic polynomial approximation on compact convex
sets**: for any compact convex set $K \subseteq \mathbb{C}$ with nonempty interior and any
$u \in H(K)$, there exists a sequence of near-best harmonic polynomial approximants
$\{h_n\}_{n \ge 1}$ converging exponentially fast to $u$ on every compact subset
$E \subseteq \mathrm{int}(K)$. -/
theorem exists_nearBestHarmonicPolySeq_convex {K : Set ℂ}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u) :
    ∃ h : ℕ → (ℂ → ℝ), IsNearBestHarmonicPolySeq K u h ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.uniformNormOn (fun z ↦ u z - h n z) E *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  obtain ⟨z₀, r₀, R₀, hr₀, hrR, hK₀_comp, hK₀_conv, h_in, h_out⟩ :=
    exists_origin_centered_convex_shift hK_compact hK_convex hK_int
  let K₀ : Set ℂ := (fun z ↦ z - z₀) '' K
  let u₀ : ℂ → ℝ := fun w ↦ u (w + z₀)
  obtain ⟨h₀, hh₀_near, hh₀_exp⟩ := exists_nearBestHarmonicPolySeq_convex_origin
    hK₀_comp hK₀_conv hr₀ hrR h_in h_out (memHarmonicSpaceOn_image_sub hu z₀)
  let h : ℕ → (ℂ → ℝ) := fun n z ↦ h₀ n (z - z₀)
  rw [isNearBestHarmonicPolySeq_iff] at hh₀_near
  obtain ⟨hh₀_deg, C, hC1, hh₀_err⟩ := hh₀_near
  refine ⟨h, isNearBestHarmonicPolySeq_iff.mpr ⟨fun n hn ↦ ?_, C, hC1, fun n hn ↦ ?_⟩,
    fun E hE_comp hE_sub ↦ ?_⟩
  · simpa [h, sub_eq_add_neg] using isHarmonicPolyOfDeg_shift (hh₀_deg n hn) (-z₀)
  · have hsup : Complex.uniformNormOn (fun z ↦ u z - h n z) K =
        Complex.uniformNormOn (fun w ↦ u₀ w - h₀ n w) K₀ := by
      rw [← uniformNormOn_image_sub K z₀]
      exact congrArg sSup (Set.image_congr fun w _ ↦ by dsimp [u₀, h]; simp)
    rw [hsup, ← bestHarmonicPolyApproxError_image_sub n K z₀ u]; exact hh₀_err n hn
  · let E₀ : Set ℂ := (fun z ↦ z - z₀) '' E
    have hE₀_comp : IsCompact E₀ := hE_comp.image (continuous_id.sub continuous_const)
    have hE₀_sub : E₀ ⊆ interior K₀ := by
      have hint_eq : interior K₀ = (fun z ↦ z - z₀) '' interior K := by
        simpa [K₀] using ((Homeomorph.subRight z₀).image_interior K).symm
      rw [hint_eq]; exact Set.image_mono hE_sub
    obtain ⟨c, hc_pos, hlim⟩ := hh₀_exp E₀ hE₀_comp hE₀_sub
    refine ⟨c, hc_pos, ?_⟩
    have hsup : ∀ n, Complex.uniformNormOn (fun z ↦ u z - h n z) E =
        Complex.uniformNormOn (fun w ↦ u₀ w - h₀ n w) E₀ :=
      fun n ↦ by
        rw [← uniformNormOn_image_sub E z₀]
        exact congrArg sSup (Set.image_congr fun w _ ↦ by dsimp [u₀, h]; simp)
    simpa only [hsup] using hlim

/-- Non-vacuity witness for `exists_nearBestHarmonicPolySeq_convex` on the closed unit disk
$\overline{D}(0, 1)$ with $u(z) = \mathrm{Re}((z - 2)^{-1})$ and $E = \overline{D}(0, 1/2)$. -/
theorem nonvacuous_exists_nearBestHarmonicPolySeq_convex :
    ∃ h : ℕ → (ℂ → ℝ),
      IsNearBestHarmonicPolySeq (closedBall (0 : ℂ) 1) (fun z ↦ ((z - 2)⁻¹).re) h ∧
      ∃ c > (0 : ℝ),
        limsup (fun n : ℕ ↦
          ((Complex.uniformNormOn (fun z ↦ ((z - 2)⁻¹).re - h n z) (closedBall (0 : ℂ) (1 / 2)) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  have hK_comp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hK_conv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have hK_int : (interior (closedBall (0 : ℂ) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact mem_ball_self zero_lt_one⟩
  have hne2 : ∀ z ∈ closedBall (0 : ℂ) 1, z - (2 : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h2 : z = 2 := sub_eq_zero.mp h0
    rw [h2, Complex.norm_ofNat] at hz1; norm_num at hz1
  have hf : MemDiskAlgebraOn (closedBall (0 : ℂ) 1) (fun z ↦ (z - 2)⁻¹) :=
    memDiskAlgebraOn_iff.mpr
      ⟨(continuousOn_id.sub continuousOn_const).inv₀ hne2,
       (differentiableOn_id.sub (differentiableOn_const 2)).inv fun z hz ↦
         hne2 z (interior_subset hz)⟩
  obtain ⟨h, hnear, hexp⟩ :=
    exists_nearBestHarmonicPolySeq_convex hK_comp hK_conv hK_int hf.re_memHarmonicSpaceOn
  refine ⟨h, hnear, hexp (closedBall 0 (1 / 2)) (isCompact_closedBall 0 (1 / 2)) ?_⟩
  rw [interior_closedBall 0 one_ne_zero]
  exact closedBall_subset_ball (by norm_num)

end Papers.arxiv_2210_09567
