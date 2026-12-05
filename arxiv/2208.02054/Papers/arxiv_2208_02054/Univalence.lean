module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
"An extremal problem for odd univalent polynomials", arXiv:2208.02054 (2022-08-03),
https://arxiv.org/abs/2208.02054.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_02054.BoundaryCurve

import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Positivity

/-!
# Statement D, Univalence of the Extremal Polynomial, and Section 1 Optimality

This module completes the univalence proof and extremal characterization for
`Papers.arxiv_2208_02054.extPolynomial N` from Sections 1 and 3 of Dmitrishin, Gray, Stokolos,
and Tarasenko (`arXiv:2208.02054`, `2022-08-03`):

1. **Statement D**:
   for `2 ≤ N`, the derivative of `extBoundaryIm N` (`v'(t)`) is strictly negative on
   `(π / (N + 1), π / 2)` (`\eqref{der}`--`\eqref{aux}`), so `extBoundaryIm N` is strictly
   decreasing on `[π / (N + 1), π / 2]`.
2. **Theorem 3**:
   `Papers.arxiv_2208_02054.isOddSchlichtPoly_extPolynomial` proves that `extPolynomial N` is
   schlicht on `Metric.ball (0 : ℂ) 1` for every `1 ≤ N`, using
   `Complex.isSchlicht_of_re_unitCircleWindingNumber_le_one`, oddness and conjugation reduction to
   the first quadrant, and piecewise slit-plane angular-variation bounds from Statements A--D.
3. **Section 1 optimality**:
   `Papers.arxiv_2208_02054.isLeast_imagEvalAtI_schlicht`,
   `Papers.arxiv_2208_02054.schlichtMinValue_eq`, and
   `Papers.arxiv_2208_02054.isOddSchlichtPoly_eq_iff`.

## Main declarations

* `Papers.arxiv_2208_02054.hasDerivAt_extBoundaryIm`,
  `Papers.arxiv_2208_02054.deriv_extBoundaryIm_neg_of_mem_Ioo`,
  `Papers.arxiv_2208_02054.extBoundaryIm_strictAntiOn`.
* `Papers.arxiv_2208_02054.isOddSchlichtPoly_extPolynomial`.
* `Papers.arxiv_2208_02054.isLeast_imagEvalAtI_schlicht`,
  `Papers.arxiv_2208_02054.schlichtMinValue_eq`,
  `Papers.arxiv_2208_02054.isOddSchlichtPoly_eq_iff`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`):

* `\label{jn}`: `Papers.arxiv_2208_02054.isLeast_imagEvalAtI_schlicht`,
  `Papers.arxiv_2208_02054.schlichtMinValue_eq`,
  `Papers.arxiv_2208_02054.isOddSchlichtPoly_eq_iff`.
* `\label{03}` and Statement D:
  `Papers.arxiv_2208_02054.hasDerivAt_extBoundaryIm`,
  `Papers.arxiv_2208_02054.deriv_extBoundaryIm_neg_of_mem_Ioo`,
  `Papers.arxiv_2208_02054.extBoundaryIm_strictAntiOn`,
  `Papers.arxiv_2208_02054.isOddSchlichtPoly_extPolynomial`.

## Formalization Notes

* In the proof of Statement D (lines 472--637), the paper prints a missing square on the
  denominator `sin^2 t - sin^2(π / (2N + 2))` of `v'(t)` (line 472), prints
  `2 cos^2(π / (2N + 2)) + 1` instead of `+ 1 / 2` (line 498), asserts
  `|cos ((N + 1) τ)| ≤ 1 - (N + 1)^2 τ^2 / 2` in Case 1 (lines 540--541, replaced here by the
  exact quartic bound `cos θ ≤ 1 - θ^2 / 2 + θ^4 / 24`), and prints `3 / 13824` instead of
  `1 / 13824` in the expanded polynomial of line 637.
-/

public section

namespace Papers.arxiv_2208_02054

open Metric Set
open scoped Polynomial Real Topology

/-! ### 1. Statement D: derivative and strict antitonicity of `v(t)` on `[π / (N + 1), π / 2]` -/

private lemma sin_alpha_pos' (N : ℕ) : 0 < Real.sin (Real.pi / (2 * (N : ℝ) + 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private lemma pi_div_add_one_eq_two_mul_alpha (N : ℕ) :
    Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * (N : ℝ) + 2)) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

private lemma sin_sq_sub_sin_sq_alpha_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    0 < Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt_t : α < t := by
    have hlt : α < Real.pi / ((N : ℝ) + 1) := by
      dsimp [α]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
      linarith
    exact hlt.trans ht.1
  have hsin_lt : Real.sin α < Real.sin t :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht.2.le hα_lt_t
  have hsin_α_nn : 0 ≤ Real.sin α := (sin_alpha_pos' N).le
  nlinarith

private lemma cos_two_mul_ne_on_Ioo {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    Real.cos (2 * t) ≠ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
  intro hcos
  have ht1_pos : 0 < Real.pi / ((N : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
  have h1 : 2 * t ∈ Set.Icc 0 Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : Real.pi / ((N : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨ht1_pos.le, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have heq := Real.injOn_cos h1 h2 hcos
  linarith [ht.1]

/-- The exact derivative formula for `extBoundaryIm N` on `(π / (N + 1), π / 2)` (`2 ≤ N`). -/
theorem hasDerivAt_extBoundaryIm {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    HasDerivAt (extBoundaryIm N)
      ((Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * Real.cos t /
          (Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2) *
        (-(Real.sin t ^ 2 + Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) /
            (2 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) +
          Real.cos ((2 * (N : ℝ) + 2) * t) -
          (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
            (Real.tan t +
              4 * Real.cos t * Real.sin t /
                (Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2))))
      t := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let sα : ℝ := Real.sin α
  let c : ℝ := 2 * (N : ℝ) + 2
  let g : ℝ → ℝ := fun x ↦
    (sα ^ 2 / c) * (Real.sin (c * x) * Real.cos x / (Real.sin x ^ 2 - sα ^ 2) ^ 2) +
      (1 / 2) * (Real.sin x / (Real.sin x ^ 2 - sα ^ 2))
  have heq : ∀ x ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2), extBoundaryIm N x = g x := by
    intro x hx
    rw [extBoundaryIm_eq_trig (by omega) (cos_two_mul_ne_on_Ioo hN hx)]
    have hδ := pi_div_add_one_eq_two_mul_alpha N
    have h1cos : 1 - Real.cos (Real.pi / ((N : ℝ) + 1)) = 2 * sα ^ 2 := by
      rw [hδ, Real.cos_two_mul']; dsimp [sα, α]; linarith [Real.sin_sq_add_cos_sq α]
    have hΔ : Real.cos (2 * x) - Real.cos (Real.pi / ((N : ℝ) + 1)) =
        -2 * (Real.sin x ^ 2 - sα ^ 2) := by
      dsimp [sα, α]
      rw [hδ, Real.cos_two_mul' x, Real.cos_two_mul' (Real.pi / (2 * (N : ℝ) + 2))]
      linarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq (Real.pi / (2 * (N : ℝ) + 2))]
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have hΔ_ne : Real.sin x ^ 2 - sα ^ 2 ≠ 0 := (sin_sq_sub_sin_sq_alpha_pos hN hx).ne'
    dsimp [g, c]
    rw [h1cos, hΔ]
    set X := Real.sin x ^ 2 - sα ^ 2
    have hX_ne : X ≠ 0 := hΔ_ne
    field_simp [hN_ne, hX_ne]
    ring
  have hΔ_ne : Real.sin t ^ 2 - sα ^ 2 ≠ 0 := (sin_sq_sub_sin_sq_alpha_pos hN ht).ne'
  have ht1_pos : 0 < Real.pi / ((N : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht1_pos, ht.1], ht.2⟩
  have hsin_α_ne : sα ≠ 0 := (sin_alpha_pos' N).ne'
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  have hd_Δ : HasDerivAt (fun x ↦ Real.sin x ^ 2 - sα ^ 2) (2 * Real.sin t * Real.cos t) t := by
    have h1 : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin t ^ 1 * Real.cos t) t :=
      (Real.hasDerivAt_sin t).pow 2
    simpa only [pow_one, mul_assoc] using h1.sub_const (sα ^ 2)
  have hd_Δ2 : HasDerivAt (fun x ↦ (Real.sin x ^ 2 - sα ^ 2) ^ 2)
      (2 * (Real.sin t ^ 2 - sα ^ 2) ^ 1 * (2 * Real.sin t * Real.cos t)) t :=
    hd_Δ.pow 2
  have hd_sin_c : HasDerivAt (fun x ↦ Real.sin (c * x)) (Real.cos (c * t) * c) t := by
    have hcx : HasDerivAt (fun x ↦ c * x) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (Real.hasDerivAt_sin (c * t)).comp t hcx
  have hd_num1 : HasDerivAt (fun x ↦ Real.sin (c * x) * Real.cos x)
      ((Real.cos (c * t) * c) * Real.cos t + Real.sin (c * t) * (-Real.sin t)) t :=
    hd_sin_c.mul (Real.hasDerivAt_cos t)
  have hd_q1 : HasDerivAt (fun x ↦ Real.sin (c * x) * Real.cos x / (Real.sin x ^ 2 - sα ^ 2) ^ 2)
      (((Real.cos (c * t) * c * Real.cos t + Real.sin (c * t) * (-Real.sin t)) *
          (Real.sin t ^ 2 - sα ^ 2) ^ 2 -
        (Real.sin (c * t) * Real.cos t) *
          (2 * (Real.sin t ^ 2 - sα ^ 2) ^ 1 * (2 * Real.sin t * Real.cos t))) /
        ((Real.sin t ^ 2 - sα ^ 2) ^ 2) ^ 2) t :=
    hd_num1.div hd_Δ2 (pow_ne_zero 2 hΔ_ne)
  have hd_q2 : HasDerivAt (fun x ↦ Real.sin x / (Real.sin x ^ 2 - sα ^ 2))
      ((Real.cos t * (Real.sin t ^ 2 - sα ^ 2) - Real.sin t * (2 * Real.sin t * Real.cos t)) /
        (Real.sin t ^ 2 - sα ^ 2) ^ 2) t :=
    (Real.hasDerivAt_sin t).div hd_Δ hΔ_ne
  have hd_g := (hd_q1.const_mul (sα ^ 2 / c)).add (hd_q2.const_mul (1 / 2))
  have hg_ev : extBoundaryIm N =ᶠ[𝓝 t] g :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq
  have hd_final := hd_g.congr_of_eventuallyEq hg_ev
  refine hd_final.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  dsimp [c, sα, α] at hd_final ⊢
  set S : ℝ := Real.sin (Real.pi / (2 * (N : ℝ) + 2))
  set X : ℝ := Real.sin t ^ 2 - S ^ 2
  set D : ℝ := 2 * (N : ℝ) + 2
  have hS_ne : S ≠ 0 := hsin_α_ne
  have hX_ne : X ≠ 0 := hΔ_ne
  have hD_ne : D ≠ 0 := hc_ne
  have hcos_ne : Real.cos t ≠ 0 := hcos_pos.ne'
  change (S ^ 2 / D) *
      (((Real.cos (D * t) * D * Real.cos t + Real.sin (D * t) * -Real.sin t) * X ^ 2 -
          Real.sin (D * t) * Real.cos t * (2 * X ^ 1 * (2 * Real.sin t * Real.cos t))) /
        (X ^ 2) ^ 2) +
      (1 / 2) * ((Real.cos t * X - Real.sin t * (2 * Real.sin t * Real.cos t)) / X ^ 2) =
    (S ^ 2 * Real.cos t / X ^ 2) *
      (-(Real.sin t ^ 2 + S ^ 2) / (2 * S ^ 2) + Real.cos (D * t) -
        (Real.sin (D * t) / D) * (Real.sin t / Real.cos t + 4 * Real.cos t * Real.sin t / X))
  field_simp [hS_ne, hX_ne, hD_ne, hcos_ne]
  have hX_eq : X = Real.sin t ^ 2 - S ^ 2 := rfl
  rw [hX_eq]
  ring

private lemma cos_le_quartic {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  let f : ℝ → ℝ := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      have hd : HasDerivAt f (-Real.sin x + x - x ^ 3 / 6) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x :=
          (((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
            ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos x).fun_sub hp).congr_deriv (by ring)
      rw [hd.deriv]
      have hsin := Real.sin_ge_sub_cube hx0
      linarith
  have hle := hf_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ
  dsimp [f] at hle
  norm_num at hle
  linarith

private lemma abs_sin_nat_mul_le (n : ℕ) (τ : ℝ) :
    |Real.sin ((n : ℝ) * τ)| ≤ (n : ℝ) * |Real.sin τ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      |Real.sin ((k : ℝ) * τ) * Real.cos τ + Real.cos ((k : ℝ) * τ) * Real.sin τ|
        ≤ |Real.sin ((k : ℝ) * τ) * Real.cos τ| + |Real.cos ((k : ℝ) * τ) * Real.sin τ| :=
            abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * τ)| * |Real.cos τ| + |Real.cos ((k : ℝ) * τ)| * |Real.sin τ| := by
            rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * τ)| * 1 + 1 * |Real.sin τ| := by
            gcongr
            · exact Real.abs_cos_le_one τ
            · exact Real.abs_cos_le_one ((k : ℝ) * τ)
      _ ≤ (k : ℝ) * |Real.sin τ| + |Real.sin τ| := by linarith
      _ = ((k : ℝ) + 1) * |Real.sin τ| := by ring

private lemma psi_case1_ge_neg_one {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht_lo : Real.pi / 2 - Real.pi / (2 * (N : ℝ) + 2) ≤ t) (ht_hi : t < Real.pi / 2) :
    -1 ≤ (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
      (Real.tan t + 4 * Real.cos t * Real.sin t /
        (Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let τ : ℝ := Real.pi / 2 - t
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hτ_pos : 0 < τ := sub_pos.mpr ht_hi
  have hτ_le : τ ≤ α := by dsimp [τ, α]; linarith
  have hα_le_pi6 : α ≤ Real.pi / 6 := by
    dsimp [α]; rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have h_gt : Real.pi / ((N : ℝ) + 1) ≤ t := by
    have hle : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 - α := by
      have h1 : Real.pi / ((N : ℝ) + 1) + α = 3 * α := by
        rw [pi_div_add_one_eq_two_mul_alpha N]; ring
      linarith [hα_le_pi6]
    linarith
  have hα_lt_t : α < t := by
    have h1 : α < Real.pi / ((N : ℝ) + 1) := by
      dsimp [α]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
      linarith
    exact h1.trans_le h_gt
  have hsin_lt : Real.sin α < Real.sin t :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht_hi.le hα_lt_t
  have hΔ_pos : 0 < Real.sin t ^ 2 - Real.sin α ^ 2 := by
    have h0 : 0 ≤ Real.sin α := (sin_alpha_pos' N).le
    nlinarith
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_hi⟩
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan t := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hbrack_pos :
      0 < Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2) :=
    add_pos htan_pos (div_pos (mul_pos (mul_pos (by norm_num) hcos_pos) hsin_pos) hΔ_pos)
  have ht_eq : t = Real.pi / 2 - τ := by dsimp [τ]; ring
  have harg : (2 * (N : ℝ) + 2) * t = ((N + 1 : ℕ) : ℝ) * Real.pi - (2 * (N : ℝ) + 2) * τ := by
    rw [ht_eq]; push_cast; ring
  have hsin_nat : Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi - (2 * (N : ℝ) + 2) * τ) =
      (-1 : ℝ) ^ N * Real.sin ((2 * (N : ℝ) + 2) * τ) := by
    rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub,
      show ((-1 : ℝ) ^ (N + 1)) = -((-1 : ℝ) ^ N) by rw [pow_succ]; ring]
    ring
  by_cases hNeven : Even N
  · have hpow : (-1 : ℝ) ^ N = 1 := hNeven.neg_one_pow
    have harg_nn : 0 ≤ (2 * (N : ℝ) + 2) * τ := by positivity
    have harg_le : (2 * (N : ℝ) + 2) * τ ≤ Real.pi := by
      have h : (2 * (N : ℝ) + 2) * α = Real.pi := by
        have hden : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
        dsimp [α]; field_simp [hden]
      nlinarith
    have hsin_nn : 0 ≤ Real.sin ((2 * (N : ℝ) + 2) * t) := by
      rw [harg, hsin_nat, hpow, one_mul]
      exact Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le
    have hprod_nn : 0 ≤ (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
        (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) :=
      mul_nonneg (div_nonneg hsin_nn (by positivity)) hbrack_pos.le
    linarith
  · have hNodd : Odd N := Nat.not_even_iff_odd.mp hNeven
    have hN3 : 3 ≤ N := by
      rcases hNodd with ⟨k, rfl⟩
      omega
    have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hpow : (-1 : ℝ) ^ N = -1 := hNodd.neg_one_pow
    let θ : ℝ := ((N : ℝ) + 1) * τ
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ Real.pi / 2 := by
      have h : ((N : ℝ) + 1) * α = Real.pi / 2 := by
        have hden : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
        dsimp [α]; field_simp [hden]
      nlinarith
    have hsin_τ_eq : Real.cos t = Real.sin τ ∧ Real.sin t = Real.cos τ :=
      ⟨by rw [ht_eq, Real.cos_pi_div_two_sub], by rw [ht_eq, Real.sin_pi_div_two_sub]⟩
    have hsin_τ_pos : 0 < Real.sin τ := hsin_τ_eq.1 ▸ hcos_pos
    have hcos_τ_pos : 0 < Real.cos τ := hsin_τ_eq.2 ▸ hsin_pos
    have hsin_dbl : Real.sin ((2 * (N : ℝ) + 2) * τ) = 2 * Real.sin θ * Real.cos θ := by
      have h := Real.sin_two_mul θ
      rwa [show 2 * θ = (2 * (N : ℝ) + 2) * τ by dsimp [θ]; ring] at h
    have hcos_θ_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
    have hsin_θ_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos])
    have hratio : Real.sin θ / (((N : ℝ) + 1) * Real.sin τ) ≤ 1 := by
      have h := abs_sin_nat_mul_le (N + 1) τ
      rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg hsin_θ_nn, abs_of_pos hsin_τ_pos] at h
      rw [div_le_one (by positivity)]
      exact h
    have hcos_two_α_ge : 1 / Real.sqrt 2 ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
      have hpi4 : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 4 := by
        rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]; linarith
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by positivity))
        (by linarith [Real.pi_pos]) hpi4
      rwa [Real.cos_pi_div_four, Real.sqrt_div_self, ← one_div] at hle
    have hden_ge : Real.cos (Real.pi / ((N : ℝ) + 1)) ≤ Real.sin t ^ 2 - Real.sin α ^ 2 := by
      have hcos_le : Real.cos α ≤ Real.cos τ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hτ_pos.le (by linarith [hα_le_pi6, Real.pi_pos]) hτ_le
      have hcos_sq : Real.cos α ^ 2 ≤ Real.cos τ ^ 2 := by
        have h1 : 0 ≤ Real.cos α :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos], by linarith [hα_le_pi6, Real.pi_pos]⟩
        nlinarith only [hcos_le, h1]
      have hcos2α : Real.cos (Real.pi / ((N : ℝ) + 1)) = Real.cos α ^ 2 - Real.sin α ^ 2 := by
        rw [pi_div_add_one_eq_two_mul_alpha N, Real.cos_two_mul']
      rw [hcos2α, hsin_τ_eq.2]
      linarith only [hcos_sq]
    have hinv_le : 1 / (Real.sin t ^ 2 - Real.sin α ^ 2) ≤ Real.sqrt 2 := by
      have h1 : 1 / Real.sqrt 2 ≤ Real.sin t ^ 2 - Real.sin α ^ 2 := hcos_two_α_ge.trans hden_ge
      have hrt : 0 < Real.sqrt 2 := by positivity
      rw [div_le_iff₀ hΔ_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hrt.le
      rw [one_div_mul_cancel hrt.ne'] at h2
      linarith only [h2]
    have hsin_τ_le_τ : Real.sin τ ≤ τ := (Real.sin_lt hτ_pos).le
    have hbrack_le :
        (Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ *
            (1 + 4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2)) ≤
          1 + 4 * Real.sqrt 2 * τ ^ 2 := by
      have h1 :
          4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2) ≤ 4 * Real.sqrt 2 * τ ^ 2 := by
        calc
          4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2)
            = 4 * Real.sin τ ^ 2 * (1 / (Real.sin t ^ 2 - Real.sin α ^ 2)) := by ring
          _ ≤ 4 * τ ^ 2 * Real.sqrt 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hsin_τ_pos.le hsin_τ_le_τ 2) (by norm_num))
                hinv_le (div_nonneg one_pos.le hΔ_pos.le) (by positivity)
          _ = 4 * Real.sqrt 2 * τ ^ 2 := by ring
      have h2 : (Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ ≤ 1 := by
        calc
          (Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ
            ≤ 1 * 1 := mul_le_mul hratio (Real.cos_le_one τ) hcos_τ_pos.le zero_le_one
          _ = 1 := one_mul 1
      have h3 : 0 ≤ 1 + 4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2) := by positivity
      calc
        (Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ *
            (1 + 4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2))
          ≤ 1 * (1 + 4 * Real.sqrt 2 * τ ^ 2) := mul_le_mul h2 (by linarith) h3 zero_le_one
        _ = 1 + 4 * Real.sqrt 2 * τ ^ 2 := one_mul _
    have hpsi_eq :
        (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
            (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) =
          -(Real.cos θ *
            ((Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ *
              (1 + 4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2)))) := by
      rw [harg, hsin_nat, hpow, neg_one_mul, hsin_dbl, Real.tan_eq_sin_div_cos,
        hsin_τ_eq.1, hsin_τ_eq.2]
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have hsin_ne : Real.sin τ ≠ 0 := hsin_τ_pos.ne'
      have hcos_ne : Real.cos τ ≠ 0 := hcos_τ_pos.ne'
      field_simp [hN1, hsin_ne, hcos_ne, hΔ_pos.ne']
    have hcos_quartic : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := cos_le_quartic hθ_pos.le
    have hpi_lt : Real.pi < 3.15 := by linarith only [Real.pi_lt_d4]
    have hθ_le_1575 : θ ≤ 1.575 := by linarith only [hθ_le, hpi_lt]
    have hθ_sq : θ ^ 2 ≤ 2.5 := by
      have h1 : θ ^ 2 ≤ 1.575 ^ 2 := pow_le_pow_left₀ hθ_pos.le hθ_le_1575 2
      linarith only [h1]
    have hq_le_one : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 ≤ 1 := by
      have hθ4 : θ ^ 4 = (θ ^ 2) ^ 2 := by ring
      have h1 : θ ^ 4 ≤ 2.5 * θ ^ 2 := by
        rw [hθ4, sq]
        exact mul_le_mul_of_nonneg_right hθ_sq (sq_nonneg θ)
      linarith only [h1, sq_nonneg θ]
    let c : ℝ := 4 * Real.sqrt 2 / ((N : ℝ) + 1) ^ 2
    have hc_nn : 0 ≤ c := by positivity
    have hc_le : c ≤ Real.sqrt 2 / 4 := by
      dsimp [c]
      have hsq : (16 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith only [hN3']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg 2)
      linarith only [hmul]
    have htau_sq : 4 * Real.sqrt 2 * τ ^ 2 = c * θ ^ 2 := by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp [c, θ]; field_simp [hN1]
    have hrt_lt : Real.sqrt 2 / 4 < 19 / 48 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [h2, Real.sqrt_nonneg 2]
    have hpoly_le : (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + c * θ ^ 2) ≤ 1 := by
      have h1 : c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) ≤ Real.sqrt 2 / 4 := by
        calc
          c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) ≤ c * 1 := mul_le_mul_of_nonneg_left hq_le_one hc_nn
          _ = c := mul_one c
          _ ≤ Real.sqrt 2 / 4 := hc_le
      have h2 : 19 / 48 ≤ 1 / 2 - θ ^ 2 / 24 := by linarith only [hθ_sq]
      have hneg : c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - (1 / 2 - θ ^ 2 / 24) ≤ 0 := by
        linarith only [h1, hrt_lt, h2]
      have hmul : θ ^ 2 * (c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - (1 / 2 - θ ^ 2 / 24)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hneg
      have hid : (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + c * θ ^ 2) - 1 =
          θ ^ 2 * (c * (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - (1 / 2 - θ ^ 2 / 24)) := by ring
      linarith only [hmul, hid]
    have hprod_le :
        Real.cos θ *
          ((Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ *
            (1 + 4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2))) ≤ 1 := by
      have hA_nn : 0 ≤ (Real.sin θ / (((N : ℝ) + 1) * Real.sin τ)) * Real.cos τ *
          (1 + 4 * Real.sin τ ^ 2 / (Real.sin t ^ 2 - Real.sin α ^ 2)) := by
        have : 0 ≤ Real.sin θ / (((N : ℝ) + 1) * Real.sin τ) := by positivity
        positivity
      calc
        Real.cos θ * _ ≤ (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + 4 * Real.sqrt 2 * τ ^ 2) :=
            mul_le_mul hcos_quartic hbrack_le hA_nn (hcos_θ_nn.trans hcos_quartic)
        _ = (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * (1 + c * θ ^ 2) := by rw [htau_sq]
        _ ≤ 1 := hpoly_le
    rw [hpsi_eq]
    linarith

private lemma kernel_ratio_strictAntiOn {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun s ↦ s / (s ^ 2 - a ^ 2)) (Set.Ioi a) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 : s₁ / (s₁ ^ 2 - a ^ 2) = 1 / (s₁ + a) + a / (s₁ ^ 2 - a ^ 2) := by
    have hne1 : s₁ + a ≠ 0 := by linarith [hs₁.out]
    have hne2 : s₁ ^ 2 - a ^ 2 ≠ 0 := by nlinarith [hs₁.out]
    field_simp [hne1, hne2]; ring
  have h2 : s₂ / (s₂ ^ 2 - a ^ 2) = 1 / (s₂ + a) + a / (s₂ ^ 2 - a ^ 2) := by
    have hne1 : s₂ + a ≠ 0 := by linarith [hs₂.out]
    have hne2 : s₂ ^ 2 - a ^ 2 ≠ 0 := by nlinarith [hs₂.out]
    field_simp [hne1, hne2]; ring
  dsimp only
  rw [h1, h2]
  have hstep1 : 1 / (s₂ + a) < 1 / (s₁ + a) :=
    one_div_lt_one_div_of_lt (by linarith [hs₁.out]) (by linarith)
  have hstep2 : a / (s₂ ^ 2 - a ^ 2) < a / (s₁ ^ 2 - a ^ 2) :=
    div_lt_div_of_pos_left ha (by nlinarith [hs₁.out]) (by nlinarith [hs₁.out])
  linarith

private lemma cos_add_half_sin_sq_div_cos_strictMono {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo 0 (Real.pi / 2)) (ht₂ : t₂ ∈ Set.Ioo 0 (Real.pi / 2))
    (hlt : t₁ < t₂) :
    Real.cos t₁ + (1 / 2) * (Real.sin t₁ ^ 2 / Real.cos t₁) <
      Real.cos t₂ + (1 / 2) * (Real.sin t₂ ^ 2 / Real.cos t₂) := by
  have hc1 : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2⟩
  have hc2 : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩
  have hclt : Real.cos t₂ < Real.cos t₁ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi ht₁.1.le (by linarith [ht₂.2, Real.pi_pos]) hlt
  have hc1_le1 : Real.cos t₁ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht₁.2, Real.pi_pos]) ht₁.1
  have hid : ∀ t : ℝ, Real.cos t ≠ 0 →
      Real.cos t + (1 / 2) * (Real.sin t ^ 2 / Real.cos t) =
        (1 / 2) * (Real.cos t + 1 / Real.cos t) := fun t hne ↦ by
    have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    rw [hs]; field_simp [hne]; ring
  rw [hid t₁ hc1.ne', hid t₂ hc2.ne']
  have hdiff : (Real.cos t₂ + 1 / Real.cos t₂) - (Real.cos t₁ + 1 / Real.cos t₁) =
      (Real.cos t₁ - Real.cos t₂) * (1 - Real.cos t₁ * Real.cos t₂) /
        (Real.cos t₁ * Real.cos t₂) := by
    field_simp [hc1.ne', hc2.ne']; ring
  have hprod_lt1 : Real.cos t₁ * Real.cos t₂ < 1 := by nlinarith
  have hpos : 0 < (Real.cos t₁ - Real.cos t₂) * (1 - Real.cos t₁ * Real.cos t₂) /
      (Real.cos t₁ * Real.cos t₂) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hc1 hc2)
  linarith

private lemma aux_ineq_on_Ioc {x : ℝ} (hx0 : 0 < x) (hx_le : x ≤ Real.pi / 7) :
    (4 / Real.pi) * x * Real.sin x < 1 - Real.cos x ^ 3 := by
  have hsin_lt : Real.sin x < x := Real.sin_lt hx0
  have hsin_gt : 1 - (4 / Real.pi) * x ^ 2 < 1 - (4 / Real.pi) * x * Real.sin x := by
    have hmul : (4 / Real.pi) * x * Real.sin x < (4 / Real.pi) * x * x :=
      mul_lt_mul_of_pos_left hsin_lt (by positivity)
    nlinarith
  have hcos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := cos_le_quartic hx0.le
  have hcos_cube_le : Real.cos x ^ 3 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3 :=
    pow_le_pow_left₀ hcos_nn hcos_le 3
  have hx_le_045 : x ≤ 0.45 := by linarith [Real.pi_lt_d4]
  have hx_sq : x ^ 2 ≤ 0.2025 := by nlinarith
  have hterm1 : x ^ 2 * ((3 * Real.pi - 8) / (2 * Real.pi) - (7 / 8) * x ^ 2) ≥ 0 := by
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have h1 : (7 / 8 : ℝ) * x ^ 2 < (3 * Real.pi - 8) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1.le)
  have hterm2 : x ^ 6 * (1 / 4 - (7 / 192) * x ^ 2) ≥ 0 :=
    mul_nonneg (pow_nonneg hx0.le 6) (by linarith)
  have hterm3 : x ^ 10 * (1 / 384 - (1 / 13824) * x ^ 2) ≥ 0 :=
    mul_nonneg (pow_nonneg hx0.le 10) (by linarith)
  have hid :
      1 - (4 / Real.pi) * x ^ 2 - (1 - x ^ 2 / 2 + x ^ 4 / 24) ^ 3 =
        x ^ 2 * ((3 * Real.pi - 8) / (2 * Real.pi) - (7 / 8) * x ^ 2) +
          x ^ 6 * (1 / 4 - (7 / 192) * x ^ 2) +
          x ^ 10 * (1 / 384 - (1 / 13824) * x ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  linarith

private lemma sinq_at_pi_div {N : ℕ} (hN : 4 ≤ N) :
    let t := Real.pi / ((N : ℝ) + 1)
    let α := Real.pi / (2 * (N : ℝ) + 2)
    Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2) <
      ((N : ℝ) + 1) / 2 * (Real.cos t + (1 / 2) * (Real.sin t ^ 2 / Real.cos t)) := by
  intro t α
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hα_def : α = t / 2 := by
    dsimp [α, t]
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  have ht_lt_pi2 : t < Real.pi / 2 := by
    dsimp [t]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]; linarith
  have hcos_t_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt_pi2⟩
  have hsin_t_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  have hcos_t_lt1 : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ht_pos
  have hden_id : Real.sin t ^ 2 - Real.sin α ^ 2 = (1 - Real.cos t) * (1 / 2 + Real.cos t) := by
    rw [hα_def, Real.sin_sq_eq_half_sub (t / 2), mul_div_cancel₀ t two_ne_zero]
    have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    rw [hs]; ring
  have hden_pos : 0 < Real.sin t ^ 2 - Real.sin α ^ 2 := by rw [hden_id]; nlinarith
  rcases eq_or_lt_of_le hN with rfl | hN5
  · -- N = 4: t = π / 5
    have ht5 : t = Real.pi / 5 := by dsimp [t]; norm_num
    rw [ht5] at hcos_t_pos hsin_t_pos hden_id hden_pos ⊢
    set c : ℝ := Real.cos (Real.pi / 5)
    have hq := Real.quadratic_root_cos_pi_div_five
    change 4 * c ^ 2 - 2 * c - 1 = 0 at hq
    have hc_gt : 0.8 < c := by by_contra hle; push Not at hle; nlinarith
    have hc_lt : c < 0.81 := by by_contra hle; push Not at hle; nlinarith
    have hsin_sq : Real.sin (Real.pi / 5) ^ 2 = 1 - c ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
    have hsin_lt : Real.sin (Real.pi / 5) < 0.6 := by
      have : Real.sin (Real.pi / 5) ^ 2 < 0.6 ^ 2 := by rw [hsin_sq]; nlinarith
      nlinarith
    have hden_gt : (0.2489 : ℝ) < (1 - c) * (1 / 2 + c) := by nlinarith
    have hlhs_lt :
        Real.sin (Real.pi / 5) / (Real.sin (Real.pi / 5) ^ 2 - Real.sin α ^ 2) < 2.5 := by
      rw [hden_id, div_lt_iff₀ (by positivity)]
      nlinarith
    have hrhs_ge :
        (2.5 : ℝ) ≤ ((4 : ℝ) + 1) / 2 * (c + (1 / 2) * (Real.sin (Real.pi / 5) ^ 2 / c)) := by
      have hid : ((4 : ℝ) + 1) / 2 * (c + (1 / 2) * (Real.sin (Real.pi / 5) ^ 2 / c)) =
          (5 / 4) * (c + 1 / c) := by
        rw [hsin_sq]; field_simp [hcos_t_pos.ne']; ring
      rw [hid]
      have ham : 2 ≤ c + 1 / c := by
        have h : 0 ≤ (c - 1) ^ 2 / c := div_nonneg (sq_nonneg _) hcos_t_pos.le
        have hEq : (c - 1) ^ 2 / c = c + 1 / c - 2 := by field_simp [hcos_t_pos.ne']; ring
        linarith
      linarith
    linarith
  · rcases eq_or_lt_of_le (show 5 ≤ N by omega) with rfl | hN6
    · -- N = 5: t = π / 6
      have ht6 : t = Real.pi / 6 := by dsimp [t]; norm_num
      have hα12 : α = Real.pi / 12 := by rw [hα_def, ht6]; ring
      rw [ht6, hα12]
      have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
      have hsin6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
      have hsin12 : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
        rw [show Real.pi / 12 = (Real.pi / 6) / 2 by ring, Real.sin_sq_eq_half_sub,
          mul_div_cancel₀ _ two_ne_zero, hcos6]
        ring
      rw [hcos6, hsin6, hsin12]
      have hrt3 : 0 < Real.sqrt 3 := by positivity
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hden_pos' : (0 : ℝ) < (1 / 2) ^ 2 - (2 - Real.sqrt 3) / 4 := by nlinarith
      rw [div_lt_iff₀ hden_pos']
      have hrhs_eq :
          ((5 : ℝ) + 1) / 2 * (Real.sqrt 3 / 2 + 1 / 2 * ((1 / 2) ^ 2 / (Real.sqrt 3 / 2))) *
              ((1 / 2) ^ 2 - (2 - Real.sqrt 3) / 4) =
            (7 * Real.sqrt 3 * (Real.sqrt 3 - 1)) / 16 := by
        have hid1 : ((5 : ℝ) + 1) / 2 *
            (Real.sqrt 3 / 2 + 1 / 2 * ((1 / 2) ^ 2 / (Real.sqrt 3 / 2))) =
            7 * Real.sqrt 3 / 4 := by
          calc
            ((5 : ℝ) + 1) / 2 * (Real.sqrt 3 / 2 + 1 / 2 * ((1 / 2) ^ 2 / (Real.sqrt 3 / 2)))
              = (3 * (2 * Real.sqrt 3 ^ 2 + 1)) / (4 * Real.sqrt 3) := by
                  field_simp [hrt3.ne']; ring
            _ = 21 / (4 * Real.sqrt 3) := by rw [hsq3]; norm_num
            _ = 7 * Real.sqrt 3 / 4 := by
                  field_simp [hrt3.ne']; rw [hsq3]; norm_num
        rw [hid1]
        ring
      norm_num at hrhs_eq ⊢
      rw [hrhs_eq]
      nlinarith
    · -- N ≥ 6: t ≤ π / 7
      have hN6' : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
      have ht_le_pi7 : t ≤ Real.pi / 7 := by
        dsimp [t]
        rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
        linarith
      have haux := aux_ineq_on_Ioc ht_pos ht_le_pi7
      have hxinq2 : Real.cos t * (1 - Real.cos t) * (1 + Real.cos t + Real.cos t ^ 2) <
          (1 - Real.cos t) * (1 + Real.cos t ^ 2) * (1 / 2 + Real.cos t) := by
        have h1 : 0 < 1 - Real.cos t := sub_pos.mpr hcos_t_lt1
        have h2 : 0 < Real.sin t ^ 2 := sq_pos_of_pos hsin_t_pos
        have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
        have hid : (1 + Real.cos t ^ 2) * (1 / 2 + Real.cos t) -
            Real.cos t * (1 + Real.cos t + Real.cos t ^ 2) = 1 / 2 * Real.sin t ^ 2 := by
          rw [hs]; ring
        nlinarith
      have h1_sub_cube : 1 - Real.cos t ^ 3 =
          (1 - Real.cos t) * (1 + Real.cos t + Real.cos t ^ 2) := by ring
      rw [h1_sub_cube] at haux
      have hxinq1 : (4 / Real.pi) * t * Real.sin t * Real.cos t <
          (1 + Real.cos t ^ 2) * (1 - Real.cos t) * (1 / 2 + Real.cos t) := by
        have hmul := mul_lt_mul_of_pos_right haux hcos_t_pos
        nlinarith
      have hN_eq : (N : ℝ) + 1 = Real.pi / t := by
        have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
        dsimp [t]; field_simp [hN_ne]
      rw [hden_id]
      rw [div_lt_iff₀ (by rw [← hden_id]; exact hden_pos)]
      have hrhs_eq : ((N : ℝ) + 1) / 2 * (Real.cos t + 1 / 2 * (Real.sin t ^ 2 / Real.cos t)) *
          ((1 - Real.cos t) * (1 / 2 + Real.cos t)) =
          (Real.pi / (4 * t * Real.cos t)) *
            ((1 + Real.cos t ^ 2) * (1 - Real.cos t) * (1 / 2 + Real.cos t)) := by
        rw [hN_eq]
        have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
        rw [hs]
        field_simp [ht_pos.ne', hcos_t_pos.ne']
        ring
      rw [hrhs_eq,
        ← mul_lt_mul_iff_of_pos_left (by positivity : 0 < (4 / Real.pi) * t * Real.cos t)]
      calc
        (4 / Real.pi) * t * Real.cos t * Real.sin t
          = (4 / Real.pi) * t * Real.sin t * Real.cos t := by ring
        _ < (1 + Real.cos t ^ 2) * (1 - Real.cos t) * (1 / 2 + Real.cos t) := hxinq1
        _ = (4 / Real.pi) * t * Real.cos t *
              ((Real.pi / (4 * t * Real.cos t)) *
                ((1 + Real.cos t ^ 2) * (1 - Real.cos t) * (1 / 2 + Real.cos t))) := by
            field_simp [Real.pi_ne_zero, ht_pos.ne', hcos_t_pos.ne']

private lemma psi_case2_ge_neg_one {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht_lo : Real.pi / ((N : ℝ) + 1) < t)
    (ht_hi : t < Real.pi / 2 - Real.pi / (2 * (N : ℝ) + 2)) :
    -1 ≤ (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
      (Real.tan t + 4 * Real.cos t * Real.sin t /
        (Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let t1 : ℝ := Real.pi / ((N : ℝ) + 1)
  have ht1_pos : 0 < t1 := div_pos Real.pi_pos (by positivity)
  have ht_pos : 0 < t := ht1_pos.trans ht_lo
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have ht_lt_pi2 : t < Real.pi / 2 := lt_trans ht_hi (by linarith)
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt_pi2⟩
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  have hΔ_pos : 0 < Real.sin t ^ 2 - Real.sin α ^ 2 :=
    sin_sq_sub_sin_sq_alpha_pos hN ⟨ht_lo, ht_lt_pi2⟩
  have htan_pos : 0 < Real.tan t := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hbrack_pos :
      0 < Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2) :=
    add_pos htan_pos (div_pos (mul_pos (mul_pos (by norm_num) hcos_pos) hsin_pos) hΔ_pos)
  rcases eq_or_lt_of_le hN with rfl | hN3
  · exfalso; linarith
  · rcases eq_or_lt_of_le (show 3 ≤ N by omega) with rfl | hN4
    · -- N = 3: 8t ∈ (2π, 3π), so sin(8t) ≥ 0
      have h8 : 2 * ((3 : ℕ) : ℝ) + 2 = 8 := by norm_num
      have h4 : Real.pi / ((3 : ℕ) + 1 : ℝ) = Real.pi / 4 := by norm_num
      have harg_lo : 2 * Real.pi < 8 * t := by
        rw [h4] at ht_lo; linarith
      have harg_hi : 8 * t < 3 * Real.pi := by
        have hpi8 : Real.pi / 2 - Real.pi / (2 * ((3 : ℕ) : ℝ) + 2) = 3 * Real.pi / 8 := by ring
        rw [hpi8] at ht_hi; linarith
      have hsin_nn : 0 ≤ Real.sin (8 * t) := by
        have hper := Real.sin_add_two_pi (8 * t - 2 * Real.pi)
        rw [sub_add_cancel] at hper
        rw [hper]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hbrack_pos' := hbrack_pos
      rw [show α = Real.pi / 8 by dsimp [α]; norm_num] at hbrack_pos'
      have hnn := mul_nonneg (div_nonneg hsin_nn (by norm_num : (0 : ℝ) ≤ 8)) hbrack_pos'.le
      rw [h8]
      linarith
    · -- N ≥ 4
      have hN4' : 4 ≤ N := by omega
      have hα_lt_t1 : α < t1 := by
        dsimp [α, t1]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
        linarith
      have ht1_lt_pi2 : t1 < Real.pi / 2 := lt_trans ht_lo ht_lt_pi2
      have hsin_α_lt_t1 : Real.sin α < Real.sin t1 :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht1_lt_pi2.le hα_lt_t1
      have hsin_t1_lt_t : Real.sin t1 < Real.sin t :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht_lt_pi2.le ht_lo
      have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos' N
      have hk_mono := kernel_ratio_strictAntiOn hsin_α_pos hsin_α_lt_t1
        (hsin_α_lt_t1.trans hsin_t1_lt_t) hsin_t1_lt_t
      have hrhs_mono := cos_add_half_sin_sq_div_cos_strictMono ⟨ht1_pos, ht1_lt_pi2⟩
        ⟨ht_pos, ht_lt_pi2⟩ ht_lo
      have hsinq_t1 := sinq_at_pi_div hN4'
      have hsinq_t : Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2) <
          ((N : ℝ) + 1) / 2 * (Real.cos t + (1 / 2) * (Real.sin t ^ 2 / Real.cos t)) := by
        calc
          Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)
            < Real.sin t1 / (Real.sin t1 ^ 2 - Real.sin α ^ 2) := hk_mono
          _ < ((N : ℝ) + 1) / 2 * (Real.cos t1 + (1 / 2) * (Real.sin t1 ^ 2 / Real.cos t1)) :=
              hsinq_t1
          _ < ((N : ℝ) + 1) / 2 * (Real.cos t + (1 / 2) * (Real.sin t ^ 2 / Real.cos t)) :=
              mul_lt_mul_of_pos_left hrhs_mono (by positivity)
      have hterm_lt : (4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) /
          (2 * (N : ℝ) + 2) < Real.cos t ^ 2 + (1 / 2) * Real.sin t ^ 2 := by
        have hmul :=
          mul_lt_mul_of_pos_left hsinq_t (by positivity : 0 < 2 * Real.cos t / ((N : ℝ) + 1))
        have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
        have h1 :
            2 * Real.cos t / ((N : ℝ) + 1) * (Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) =
              (4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) /
                (2 * (N : ℝ) + 2) := by
          field_simp [hN_ne, hΔ_pos.ne']; ring
        have h2 : 2 * Real.cos t / ((N : ℝ) + 1) *
            (((N : ℝ) + 1) / 2 * (Real.cos t + (1 / 2) * (Real.sin t ^ 2 / Real.cos t))) =
            Real.cos t ^ 2 + (1 / 2) * Real.sin t ^ 2 := by
          field_simp [hN_ne, hcos_pos.ne']
        rwa [h1, h2] at hmul
      have h2t_hi : 2 * t < Real.pi - t1 := by
        have h : 2 * (Real.pi / 2 - α) = Real.pi - t1 := by
          dsimp [t1, α]; rw [pi_div_add_one_eq_two_mul_alpha N]; ring
        linarith
      have hsin_2t_ge : Real.sin t1 < Real.sin (2 * t) := by
        rcases le_or_gt (2 * t) (Real.pi / 2) with hle | hgt
        · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle
            (by linarith [ht_lo, ht1_pos])
        · rw [← Real.sin_pi_sub (2 * t)]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith)
      have hsin_gt_two : 2 / ((N : ℝ) + 1) < Real.sin t1 := by
        have hx := Real.mul_lt_sin ht1_pos ht1_lt_pi2
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have hcalc : (2 / Real.pi) * t1 = 2 / ((N : ℝ) + 1) := by
          dsimp [t1]; field_simp [hpi, hN1]
        linarith
      have habs_sin : |Real.sin ((2 * (N : ℝ) + 2) * t)| ≤ 1 := Real.abs_sin_le_one _
      have hpsi_abs :
          |(Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
            (Real.tan t +
              4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2))| < 1 := by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) + 2),
          abs_of_pos hbrack_pos]
        have hstep1 :
            (|Real.sin ((2 * (N : ℝ) + 2) * t)| / (2 * (N : ℝ) + 2)) *
              (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) ≤
              (1 / (2 * (N : ℝ) + 2)) *
                (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right habs_sin (by positivity)) hbrack_pos.le
        have hstep2 :
            (1 / (2 * (N : ℝ) + 2)) *
                (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) <
              (1 / (2 * (N : ℝ) + 2)) * Real.tan t +
                (Real.cos t ^ 2 + (1 / 2) * Real.sin t ^ 2) := by
          have : (1 / (2 * (N : ℝ) + 2)) *
              (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) =
              (1 / (2 * (N : ℝ) + 2)) * Real.tan t +
              (4 * Real.cos t * Real.sin t /
                (Real.sin t ^ 2 - Real.sin α ^ 2)) / (2 * (N : ℝ) + 2) := by
            ring
          linarith
        have hstep3 :
            (1 / (2 * (N : ℝ) + 2)) * Real.tan t + (Real.cos t ^ 2 + (1 / 2) * Real.sin t ^ 2) =
              1 + (1 / 4) * Real.tan t * (2 / ((N : ℝ) + 1) - Real.sin (2 * t)) := by
          rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
          have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
          have hcos_ne : Real.cos t ≠ 0 := hcos_pos.ne'
          have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
          have hden2 : 2 * (N : ℝ) + 2 ≠ 0 := by positivity
          rw [hcs]
          field_simp [hcos_ne, hN_ne, hden2]
          ring
        have hstep4 : 1 + (1 / 4) * Real.tan t * (2 / ((N : ℝ) + 1) - Real.sin (2 * t)) < 1 := by
          have hneg : 2 / ((N : ℝ) + 1) - Real.sin (2 * t) < 0 := by linarith
          nlinarith
        linarith
      exact (abs_lt.mp hpsi_abs).1.le

/-- Strict negativity of `deriv (extBoundaryIm N) t` on `(π / (N + 1), π / 2)` (`2 ≤ N`). -/
theorem deriv_extBoundaryIm_neg_of_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    deriv (extBoundaryIm N) t < 0 := by
  rw [(hasDerivAt_extBoundaryIm hN ht).deriv]
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have ht1_pos : 0 < Real.pi / ((N : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht1_pos, ht.1], ht.2⟩
  have hpref_pos : 0 < Real.sin α ^ 2 * Real.cos t / (Real.sin t ^ 2 - Real.sin α ^ 2) ^ 2 :=
    div_pos (mul_pos (sq_pos_of_pos (sin_alpha_pos' N)) hcos_pos)
      (sq_pos_of_pos (sin_sq_sub_sin_sq_alpha_pos hN ht))
  have hsin_t1_lt_t : Real.sin (Real.pi / ((N : ℝ) + 1)) < Real.sin t :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht.2.le ht.1
  have hsin_t1_nn : 0 ≤ Real.sin (Real.pi / ((N : ℝ) + 1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht1_pos.le (by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have hsin_sq_lt : Real.sin (Real.pi / ((N : ℝ) + 1)) ^ 2 < Real.sin t ^ 2 := by nlinarith
  have h2_lt_ratio : 2 < (Real.sin t ^ 2 + Real.sin α ^ 2) / (2 * Real.sin α ^ 2) := by
    have hsin_dbl : Real.sin (Real.pi / ((N : ℝ) + 1)) = 2 * Real.sin α * Real.cos α := by
      rw [pi_div_add_one_eq_two_mul_alpha N, Real.sin_two_mul]
    have hcos_α_sq : 3 / 4 ≤ Real.cos α ^ 2 := by
      have hα_le : α ≤ Real.pi / 6 := by
        dsimp [α]; rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos α := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos (by positivity)).le
          (by linarith [Real.pi_pos]) hα_le
      have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ Real.cos α ^ 2 := by
        have h1 := mul_self_le_mul_self (by positivity) hcos_ge
        rwa [← sq, ← sq] at h1
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [hsq, show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring]
    have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos' N
    rw [lt_div_iff₀ (by positivity)]
    have hid : (Real.sin (Real.pi / ((N : ℝ) + 1)) ^ 2 + Real.sin α ^ 2) =
        Real.sin α ^ 2 * (4 * Real.cos α ^ 2 + 1) := by
      rw [hsin_dbl]; ring
    nlinarith [sq_pos_of_pos hsin_α_pos]
  have hcos_le : Real.cos ((2 * (N : ℝ) + 2) * t) ≤ 1 := (abs_le.mp (Real.abs_cos_le_one _)).2
  have hpsi : -1 ≤ (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
      (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) := by
    rcases le_or_gt (Real.pi / 2 - α) t with h1 | h2
    · exact psi_case1_ge_neg_one hN h1 ht.2
    · exact psi_case2_ge_neg_one hN ht.1 h2
  have hbracket :
      -(Real.sin t ^ 2 + Real.sin α ^ 2) / (2 * Real.sin α ^ 2) +
          Real.cos ((2 * (N : ℝ) + 2) * t) -
          (Real.sin ((2 * (N : ℝ) + 2) * t) / (2 * (N : ℝ) + 2)) *
            (Real.tan t + 4 * Real.cos t * Real.sin t / (Real.sin t ^ 2 - Real.sin α ^ 2)) < 0 := by
    linarith [show -(Real.sin t ^ 2 + Real.sin α ^ 2) / (2 * Real.sin α ^ 2) =
      -((Real.sin t ^ 2 + Real.sin α ^ 2) / (2 * Real.sin α ^ 2)) by ring]
  exact mul_neg_of_pos_of_neg hpref_pos hbracket

/-- For `2 ≤ N`, `extBoundaryIm N` is strictly decreasing on `[π / (N + 1), π / 2]`. -/
theorem extBoundaryIm_strictAntiOn {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (extBoundaryIm N) (Set.Icc (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_extBoundaryIm N).continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  exact deriv_extBoundaryIm_neg_of_mem_Ioo hN ht

/-! ### 2. Univalence of the extremal polynomial (Theorem 3) -/

private lemma extPolynomial_analyticOnNhd (N : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z)
      (Metric.closedBall (0 : ℂ) 1) := by
  have hfun : (fun z : ℂ ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) =
      fun z ↦ ∑ j ∈ Finset.range N, (extCoeff N j : ℂ) * z ^ (2 * j + 1) := by
    ext z; rw [extPolynomial_def, oddRealPoly_complex_eval]
  rw [hfun]
  fun_prop

private lemma extBoundary_circle_isPiecewiseC1On (N : ℕ) (w : ℂ) (a b : ℝ) :
    TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦
        ((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I)) - w)
      a b :=
  (Complex.isPiecewiseC1On_comp_exp_mul_I
    ((extPolynomial_analyticOnNhd N).mono Metric.sphere_subset_closedBall) a b).sub
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const (c := w)))

private lemma re_unitCircleWindingNumber_neg {N : ℕ} (hN : 1 ≤ N) (w : ℂ)
    (hw : w ∉ (fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) '' Metric.sphere 0 1) :
    (Complex.unitCircleWindingNumber
      (fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) (-w)).re =
      (Complex.unitCircleWindingNumber
        (fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) w).re := by
  let f : ℂ → ℂ := fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z
  have hnorm := isNormalizedOddRealPoly_extPolynomial hN
  have hnw : -w ∉ f '' Metric.sphere 0 1 := fun ⟨z, hz, hfz⟩ ↦ by
    refine hw ⟨-z, by simpa [Metric.mem_sphere, dist_zero_right] using hz, ?_⟩
    dsimp [f] at hfz ⊢
    rw [hnorm.eval_neg, hfz, neg_neg]
  have hγ := Complex.isPiecewiseC1On_comp_exp_mul_I
    ((extPolynomial_analyticOnNhd N).mono Metric.sphere_subset_closedBall) (-Real.pi) Real.pi
  rw [Complex.re_unitCircleWindingNumber_eq_integral hγ hnw,
    Complex.re_unitCircleWindingNumber_eq_integral hγ hw]
  congr 1
  let g : ℝ → ℝ := fun t ↦
    (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
      (f (Complex.exp ((t : ℂ) * Complex.I)) - w)).im
  have hpi_exp : ∀ s : ℝ, Complex.exp (((s + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((s : ℂ) * Complex.I) := fun s ↦ by
    rw [show (((s + Real.pi : ℝ) : ℂ) * Complex.I) =
        (s : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h_eq : ∀ t : ℝ,
      (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) (t + Real.pi) /
        (f (Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I)) - (-w))).im = g t := fun t ↦ by
    have hcomp : (fun s : ℝ ↦ f (Complex.exp (((s + Real.pi : ℝ) : ℂ) * Complex.I))) =
        fun s : ℝ ↦ -f (Complex.exp ((s : ℂ) * Complex.I)) := funext fun s ↦ by
      rw [hpi_exp s]; exact hnorm.eval_neg _
    have hder : deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) (t + Real.pi) =
        -deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t := by
      have h1 := (deriv_comp_add_const (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I)))
        Real.pi t).symm
      rw [hcomp] at h1
      have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t := by
        have h1 : DifferentiableAt ℂ f (Complex.exp ((t : ℂ) * Complex.I)) :=
          ((extPolynomial_analyticOnNhd N) (Complex.exp ((t : ℂ) * Complex.I)) (by
            rw [Metric.mem_closedBall, dist_zero_right,
              Complex.norm_exp_ofReal_mul_I])).differentiableAt
        exact ((h1.hasDerivAt.comp ((t : ℂ) * Complex.I) (Complex.hasDerivAt_exp _)).scomp t
          (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I)).differentiableAt
      exact h1.trans (hdiff.hasDerivAt.neg.deriv)
    rw [hder, hpi_exp t]
    change (-deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
        (f (-Complex.exp ((t : ℂ) * Complex.I)) - (-w))).im = g t
    rw [show f (-Complex.exp ((t : ℂ) * Complex.I)) = -f (Complex.exp ((t : ℂ) * Complex.I)) from
      hnorm.eval_neg _, show -f (Complex.exp ((t : ℂ) * Complex.I)) - (-w) =
      -(f (Complex.exp ((t : ℂ) * Complex.I)) - w) by ring, neg_div_neg_eq]
  have h1 : ∫ t in (-Real.pi)..Real.pi,
      (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) (t + Real.pi) /
        (f (Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I)) - (-w))).im =
      ∫ t in (-Real.pi)..Real.pi, g t :=
    intervalIntegral.integral_congr fun t _ ↦ h_eq t
  have h2 : ∫ t in (-Real.pi)..Real.pi,
      (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) (t + Real.pi) /
        (f (Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I)) - (-w))).im =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
          (f (Complex.exp ((t : ℂ) * Complex.I)) - (-w))).im := by
    have hsub := intervalIntegral.integral_comp_add_right
      (fun t ↦ (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
        (f (Complex.exp ((t : ℂ) * Complex.I)) - (-w))).im) Real.pi
      (a := -Real.pi) (b := Real.pi)
    simpa [show -Real.pi + Real.pi = (0 : ℝ) by ring,
      show Real.pi + Real.pi = 2 * Real.pi by ring] using hsub
  have hper_nw : Function.Periodic
      (fun t : ℝ ↦ (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
        (f (Complex.exp ((t : ℂ) * Complex.I)) - (-w))).im) (2 * Real.pi) := fun t ↦ by
    dsimp only
    have hexp : ∀ s : ℝ, Complex.exp (((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((s : ℂ) * Complex.I) := fun s ↦ by
      rw [show (((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (s : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hcomp : (fun s : ℝ ↦ f (Complex.exp (((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I))) =
        (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) :=
      funext fun s ↦ congrArg f (hexp s)
    have hder := (deriv_comp_add_const (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I)))
      (2 * Real.pi) t).symm
    rw [hcomp] at hder
    rw [hder, hexp]
  calc
    ∫ t in (-Real.pi)..Real.pi,
        (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
          (f (Complex.exp ((t : ℂ) * Complex.I)) - (-w))).im
      = ∫ t in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t /
            (f (Complex.exp ((t : ℂ) * Complex.I)) - (-w))).im := by
          have h := hper_nw.intervalIntegral_add_eq (-Real.pi) (0 : ℝ)
          simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using h
    _ = ∫ t in (-Real.pi)..Real.pi, g t := by rw [← h2, h1]

private lemma re_unitCircleWindingNumber_extPolynomial_le_one_first_quadrant {N : ℕ} (hN : 2 ≤ N)
    {w : ℂ}
    (hw : w ∉ (fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) '' Metric.sphere 0 1)
    (hw_re : 0 ≤ w.re) (hw_im : 0 ≤ w.im) :
    (Complex.unitCircleWindingNumber
      (fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) w).re ≤ 1 := by
  let f : ℂ → ℂ := fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z
  let γ : ℝ → ℂ := fun t ↦ f (Complex.exp ((t : ℂ) * Complex.I)) - w
  have hN1 : 1 ≤ N := by omega
  have hγ_full : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi :=
    extBoundary_circle_isPiecewiseC1On N w (-Real.pi) Real.pi
  have hγ_mono : ∀ {a b : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi →
      TauCeti.IsPiecewiseC1On γ a b := fun {a b} ha hab hb ↦
    hγ_full.mono (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact Set.Icc_subset_Icc ha hb)
  have hγ_avoid : ∀ t : ℝ, γ t ≠ 0 := fun t h0 ↦
    hw ⟨Complex.exp ((t : ℂ) * Complex.I), by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I],
      sub_eq_zero.mp h0⟩
  have hint : ∃ n : ℤ, Complex.unitCircleWindingNumber f w = n :=
    Complex.exists_int_unitCircleWindingNumber
      (Complex.isPiecewiseC1On_comp_exp_mul_I
        ((extPolynomial_analyticOnNhd N).mono Metric.sphere_subset_closedBall)
        (-Real.pi) Real.pi) hw
  obtain ⟨n, hn⟩ := hint
  suffices hlt : Complex.pathAngleVar γ (-Real.pi) Real.pi < 4 * Real.pi by
    have hre : (Complex.unitCircleWindingNumber f w).re =
        Complex.pathAngleVar γ (-Real.pi) Real.pi / (2 * Real.pi) :=
      Complex.re_unitCircleWindingNumber_eq_pathAngleVar_div f w
    have hn_lt : (n : ℝ) < 2 := by
      have h1 : (n : ℝ) = (Complex.unitCircleWindingNumber f w).re := by rw [hn]; simp
      rw [h1, hre, div_lt_iff₀ (by positivity)]
      linarith
    have hn_le : n ≤ 1 := by
      have : n < 2 := by exact_mod_cast hn_lt
      omega
    have h1 : (Complex.unitCircleWindingNumber f w).re = (n : ℝ) := by rw [hn]; simp
    rw [h1]
    exact_mod_cast hn_le
  have hγ_eq : ∀ t : ℝ, (γ t).re = extBoundaryRe N t - w.re ∧ (γ t).im = extBoundaryIm N t - w.im :=
    fun t ↦ by
      dsimp [γ, f]
      rw [extPolynomial_eval_exp_eq]
      simp
  have hγ_neg_pi : γ (-Real.pi) = γ Real.pi := by
    dsimp [γ]
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hsplit_main : Complex.pathAngleVar γ (-Real.pi) Real.pi =
      Complex.pathAngleVar γ (-Real.pi) 0 + Complex.pathAngleVar γ 0 (Real.pi / 2) +
        Complex.pathAngleVar γ (Real.pi / 2) Real.pi := by
    have h1 := Complex.pathAngleVar_add_of_mem_Icc (c := 0) hγ_full
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ (fun t _ ↦ hγ_avoid t)
    have hγ_0_pi : TauCeti.IsPiecewiseC1On γ 0 Real.pi :=
      hγ_mono (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl
    have h2 := Complex.pathAngleVar_add_of_mem_Icc (c := Real.pi / 2) hγ_0_pi
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (fun t _ ↦ hγ_avoid t)
    linarith
  have h_im_neg_on_neg : ∀ t ∈ Set.Icc (-Real.pi) 0, extBoundaryIm N t ≤ 0 := fun t ht ↦ by
    have hneg : -t ∈ Set.Icc 0 Real.pi := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hge : 0 ≤ extBoundaryIm N (-t) := by
      rcases le_or_gt (-t) (Real.pi / 2) with hle | hgt
      · exact extBoundaryIm_nonneg_of_mem_Icc hN1 ⟨hneg.1, hle⟩
      · rw [← extBoundaryIm_pi_sub hN1 (-t)]
        exact extBoundaryIm_nonneg_of_mem_Icc hN1 ⟨by linarith [hneg.2], by linarith⟩
    rw [← neg_neg t, extBoundaryIm_neg hN1 (-t)]
    linarith
  have h_re_nonneg_on_first : ∀ t ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ extBoundaryRe N t := fun t ht ↦ by
    have h := (isOddSemidiscRHPPoly_extPolynomial hN1).re_exp_mul_I_nonneg t ht
    simpa only [extBoundaryRe_def] using h
  have h_re_neg_on_second : ∀ t ∈ Set.Icc (Real.pi / 2) Real.pi, extBoundaryRe N t ≤ 0 :=
    fun t ht ↦ by
      have h := h_re_nonneg_on_first (Real.pi - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [extBoundaryRe_pi_sub hN1] at h
      linarith
  have h_neg_pi_to_0_le : Complex.pathAngleVar γ (-Real.pi) 0 ≤ Real.pi := by
    have hγ_sub : TauCeti.IsPiecewiseC1On γ (-Real.pi) 0 :=
      hγ_mono le_rfl (by linarith [Real.pi_pos]) Real.pi_pos.le
    exact (abs_le.mp (Complex.abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ_sub Complex.I_ne_zero
      (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
        refine ⟨hγ_avoid t, ?_⟩
        simp only [Complex.I_mul, (hγ_eq t).2]
        linarith [h_im_neg_on_neg t ht]))).2
  have h_pi2_to_pi_le : Complex.pathAngleVar γ (Real.pi / 2) Real.pi ≤ Real.pi := by
    have hγ_sub : TauCeti.IsPiecewiseC1On γ (Real.pi / 2) Real.pi :=
      hγ_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
    exact (abs_le.mp (Complex.abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ_sub (u := (-1 : ℂ))
      (by norm_num) (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
        refine ⟨hγ_avoid t, ?_⟩
        rw [neg_one_mul, Complex.neg_re, (hγ_eq t).1]
        linarith [h_re_neg_on_second t ht]))).2
  have hγ_neg_mono_re_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      (∀ t ∈ Set.Icc a b, 0 ≤ (γ t).re) → Complex.pathAngleVar γ a b ≤ Real.pi := by
    intro a b ha hab hb hre
    have hγ_sub : TauCeti.IsPiecewiseC1On γ a b :=
      hγ_mono (by linarith [Real.pi_pos]) hab (by linarith [Real.pi_pos])
    exact Complex.pathAngleVar_le_pi_of_re_nonneg hγ_sub
      (fun t ht ↦ ⟨hγ_avoid t, hre t (by rwa [Set.uIcc_of_le hab] at ht)⟩)
  have hγ_neg_mono_neg_re_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      (∀ t ∈ Set.Icc a b, (γ t).re ≤ 0) → Complex.pathAngleVar γ a b ≤ Real.pi := by
    intro a b ha hab hb hre
    have hγ_sub : TauCeti.IsPiecewiseC1On γ a b :=
      hγ_mono (by linarith [Real.pi_pos]) hab (by linarith [Real.pi_pos])
    exact (abs_le.mp (Complex.abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ_sub (u := (-1 : ℂ))
      (by norm_num) (fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht
        refine ⟨hγ_avoid t, ?_⟩
        rw [neg_one_mul, Complex.neg_re]
        linarith [hre t ht]))).2
  have hγ_im_nonneg_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      (∀ t ∈ Set.Icc a b, 0 ≤ (γ t).im) → Complex.pathAngleVar γ a b ≤ Real.pi := by
    intro a b ha hab hb him
    have hγ_sub : TauCeti.IsPiecewiseC1On γ a b :=
      hγ_mono (by linarith [Real.pi_pos]) hab (by linarith [Real.pi_pos])
    exact Complex.pathAngleVar_le_pi_of_im_nonneg hγ_sub
      (fun t ht ↦ ⟨hγ_avoid t, him t (by rwa [Set.uIcc_of_le hab] at ht)⟩)
  have hγ_neg_im_nonneg_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      (∀ t ∈ Set.Icc a b, (γ t).im ≤ 0) → Complex.pathAngleVar γ a b ≤ Real.pi := by
    intro a b ha hab hb him
    have hγ_sub : TauCeti.IsPiecewiseC1On γ a b :=
      hγ_mono (by linarith [Real.pi_pos]) hab (by linarith [Real.pi_pos])
    exact (abs_le.mp (Complex.abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ_sub Complex.I_ne_zero
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht
        refine ⟨hγ_avoid t, ?_⟩
        simp only [Complex.I_mul]
        linarith [him t ht]))).2
  rcases eq_or_lt_of_le hw_im with hw_im0 | hw_im_pos
  · -- Case A: w.im = 0
    have h0_ne : extBoundaryRe N 0 ≠ w.re := fun h ↦ by
      have hz : γ 0 = 0 := Complex.ext (by simp [(hγ_eq 0).1, h])
        (by simp [(hγ_eq 0).2, extBoundaryIm_zero hN1, ← hw_im0])
      exact hγ_avoid 0 hz
    rcases lt_or_gt_of_ne h0_ne with hu0_lt | hw_lt_u0
    · have hu_le : ∀ t ∈ Set.Icc 0 (Real.pi / 2), extBoundaryRe N t < w.re := fun t ht ↦ by
        rcases le_or_gt t (Real.pi / ((N : ℝ) + 1)) with hle | hgt
        · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · exact hu0_lt
          · exact (extBoundaryRe_strictAntiOn hN1
              ⟨le_rfl, div_nonneg Real.pi_pos.le (by positivity)⟩
              ⟨ht.1, hle⟩ ht_pos).trans hu0_lt
        · have h1 := extBoundaryRe_lt_of_mem_Ioc hN ⟨hgt, ht.2⟩
          have h2 := extBoundaryRe_strictAntiOn hN1
            ⟨le_rfl, div_nonneg Real.pi_pos.le (by positivity)⟩
            ⟨div_nonneg Real.pi_pos.le (by positivity), le_rfl⟩
            (div_pos Real.pi_pos (by positivity))
          linarith
      have hγ_sub : TauCeti.IsPiecewiseC1On γ 0 (Real.pi / 2) :=
        hγ_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hm : Complex.pathAngleVar γ 0 (Real.pi / 2) < Real.pi :=
        (abs_lt.mp (Complex.abs_pathAngleVar_lt_pi_of_re_mul_pos hγ_sub (u := (-1 : ℂ))
          (by norm_num) (fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
            rw [neg_one_mul, Complex.neg_re, (hγ_eq t).1]
            linarith [hu_le t ht]))).2
      linarith [Real.pi_pos]
    · have hγ_sub : TauCeti.IsPiecewiseC1On γ 0 (Real.pi / 2) :=
        hγ_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hhalf : Complex.pathAngleVar γ 0 (Real.pi / 2) < 3 * Real.pi / 2 :=
        Complex.pathAngleVar_lt_three_halves_pi_of_re_nonneg_or_im_pos hγ_sub
          (fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
            refine ⟨hγ_avoid t, ?_⟩
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · left; rw [(hγ_eq 0).1]; linarith
            · right; rw [(hγ_eq t).2, ← hw_im0, sub_zero]
              exact extBoundaryIm_pos_of_mem_Ioc hN1 ⟨ht_pos, ht.2⟩)
      linarith [Real.pi_pos]
  · -- Case B: 0 < w.im
    have h_sum_outer :
        Complex.pathAngleVar γ (-Real.pi) 0 + Complex.pathAngleVar γ (Real.pi / 2) Real.pi =
          Complex.arg (-γ 0) - Complex.arg (-γ (Real.pi / 2)) := by
      have hγ_sub1 : TauCeti.IsPiecewiseC1On γ (-Real.pi) 0 :=
        hγ_mono le_rfl (by linarith [Real.pi_pos]) Real.pi_pos.le
      have hγ_sub2 : TauCeti.IsPiecewiseC1On γ (Real.pi / 2) Real.pi :=
        hγ_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
      have h1 : Complex.pathAngleVar γ (-Real.pi) 0 =
          Complex.arg (-γ 0) - Complex.arg (-γ (-Real.pi)) := by
        have hv := Complex.pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ_sub1 (u := (-1 : ℂ))
          (by norm_num) (fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
            refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
            rw [neg_one_mul, Complex.neg_im, (hγ_eq t).2]
            linarith [h_im_neg_on_neg t ht])
        simpa only [neg_one_mul] using hv
      have h2 : Complex.pathAngleVar γ (Real.pi / 2) Real.pi =
          Complex.arg (-γ Real.pi) - Complex.arg (-γ (Real.pi / 2)) := by
        have hv := Complex.pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ_sub2 (u := (-1 : ℂ))
          (by norm_num) (fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
            have hre_nn : 0 ≤ ((-1 : ℂ) * γ t).re := by
              rw [neg_one_mul, Complex.neg_re, (hγ_eq t).1]
              linarith [h_re_neg_on_second t ht]
            refine Complex.mem_slitPlane_iff.mpr
              (hre_nn.eq_or_lt.elim (fun h0 ↦ Or.inr fun hi ↦ ?_) Or.inl)
            exact mul_ne_zero (by norm_num) (hγ_avoid t) (Complex.ext h0.symm hi))
        simpa only [neg_one_mul] using hv
      rw [h1, h2, hγ_neg_pi]
      ring
    have h_arg_0_lt_pi : Complex.arg (-γ 0) < Real.pi := by
      have him : 0 < (-γ 0).im := by
        rw [Complex.neg_im, (hγ_eq 0).2, extBoundaryIm_zero hN1]; linarith
      have hsp : -γ 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him.ne')
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun heq ↦ ?_
      have := Complex.arg_eq_pi_iff.mp heq
      rcases Complex.mem_slitPlane_iff.mp hsp with hpos | him0 <;> linarith
    have h_arg_pi2_ge : -(Real.pi / 2) ≤ Complex.arg (-γ (Real.pi / 2)) := by
      have hre : 0 ≤ (-γ (Real.pi / 2)).re := by
        rw [Complex.neg_re, (hγ_eq (Real.pi / 2)).1, extBoundaryRe_pi_div_two hN1]
        linarith
      exact (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)).1
    let t1 : ℝ := Real.pi / ((N : ℝ) + 1)
    have ht1_pos : 0 < t1 := div_pos Real.pi_pos (by positivity)
    have ht1_le : t1 ≤ Real.pi / 2 := by
      dsimp [t1]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [Real.pi_pos]
    have hγ_0_pi2 : TauCeti.IsPiecewiseC1On γ 0 (Real.pi / 2) :=
      hγ_mono (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have h0_pi2_split : Complex.pathAngleVar γ 0 (Real.pi / 2) =
        Complex.pathAngleVar γ 0 t1 + Complex.pathAngleVar γ t1 (Real.pi / 2) :=
      (Complex.pathAngleVar_add_of_mem_Icc (c := t1) hγ_0_pi2 ⟨ht1_pos.le, ht1_le⟩
        (fun t _ ↦ hγ_avoid t)).symm
    rcases le_or_gt w.re (extBoundaryRe N t1) with hre_le | hre_gt
    · have h0_t1_le : Complex.pathAngleVar γ 0 t1 ≤ Real.pi := by
        refine hγ_neg_mono_re_Icc le_rfl ht1_pos.le ht1_le fun t ht ↦ ?_
        rw [(hγ_eq t).1]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · linarith
        · have hgt := extBoundaryRe_strictAntiOn hN1 ht ⟨ht1_pos.le, le_rfl⟩ hlt
          linarith
      rcases lt_or_ge w.im (extBoundaryIm N (Real.pi / 2)) with him_lt | him_ge
      · have hγ_t1_pi2 : TauCeti.IsPiecewiseC1On γ t1 (Real.pi / 2) :=
          hγ_mono (by linarith [Real.pi_pos, ht1_pos]) ht1_le (by linarith [Real.pi_pos])
        have ht1_pi2_lt : Complex.pathAngleVar γ t1 (Real.pi / 2) < Real.pi := by
          refine Complex.pathAngleVar_lt_pi_of_im_pos hγ_t1_pi2 fun t ht ↦ ?_
          rw [Set.uIcc_of_le ht1_le] at ht
          rw [(hγ_eq t).2]
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · linarith
          · have hgt := extBoundaryIm_strictAntiOn hN ht ⟨ht1_le, le_rfl⟩ hlt
            linarith
        linarith
      · have h_arg_pi2_nn : 0 ≤ Complex.arg (-γ (Real.pi / 2)) := by
          refine Complex.arg_nonneg_iff.mpr ?_
          rw [Complex.neg_im, (hγ_eq (Real.pi / 2)).2]
          linarith
        have h_outer_lt : Complex.pathAngleVar γ (-Real.pi) 0 +
            Complex.pathAngleVar γ (Real.pi / 2) Real.pi < Real.pi := by linarith
        rcases le_or_gt (extBoundaryIm N t1) w.im with him_ge_t1 | him_lt_t1
        · have ht1_pi2_le : Complex.pathAngleVar γ t1 (Real.pi / 2) ≤ Real.pi := by
            refine hγ_neg_im_nonneg_Icc ht1_pos.le ht1_le le_rfl fun t ht ↦ ?_
            rw [(hγ_eq t).2]
            rcases eq_or_lt_of_le ht.1 with rfl | hlt
            · linarith
            · have hle := extBoundaryIm_strictAntiOn hN ⟨le_rfl, ht1_le⟩ ht hlt
              linarith
          linarith
        · obtain ⟨ts, hts_mem, hts_eq⟩ := intermediate_value_Icc' ht1_le
            (continuous_extBoundaryIm N).continuousOn ⟨him_ge, him_lt_t1.le⟩
          have hγ_t1_pi2 : TauCeti.IsPiecewiseC1On γ t1 (Real.pi / 2) :=
            hγ_mono (by linarith [Real.pi_pos, ht1_pos]) ht1_le (by linarith [Real.pi_pos])
          have hts_split : Complex.pathAngleVar γ t1 (Real.pi / 2) =
              Complex.pathAngleVar γ t1 ts + Complex.pathAngleVar γ ts (Real.pi / 2) :=
            (Complex.pathAngleVar_add_of_mem_Icc (c := ts) hγ_t1_pi2 hts_mem
              (fun t _ ↦ hγ_avoid t)).symm
          have ht1_ts_le : Complex.pathAngleVar γ t1 ts ≤ Real.pi := by
            refine hγ_im_nonneg_Icc ht1_pos.le hts_mem.1 hts_mem.2 fun t ht ↦ ?_
            rw [(hγ_eq t).2]
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · linarith
            · have hgt := extBoundaryIm_strictAntiOn hN ⟨ht.1, ht.2.trans hts_mem.2⟩ hts_mem hlt
              linarith
          have ht1_pi2_le : Complex.pathAngleVar γ t1 (Real.pi / 2) ≤ 3 * Real.pi / 2 := by
            have hts_re_ne : (γ ts).re ≠ 0 := fun h0 ↦ hγ_avoid ts <|
              Complex.ext (by simp [h0]) (by simp [(hγ_eq ts).2, hts_eq])
            rcases lt_or_gt_of_ne hts_re_ne with hre_neg | hre_pos
            · have hγ_ts_pi2 : TauCeti.IsPiecewiseC1On γ ts (Real.pi / 2) :=
                hγ_mono (by linarith [Real.pi_pos, ht1_pos, hts_mem.1]) hts_mem.2
                  (by linarith [Real.pi_pos])
              have hneg : Complex.pathAngleVar γ ts (Real.pi / 2) =
                  Complex.arg (-γ (Real.pi / 2)) - Complex.arg (-γ ts) := by
                have hv := Complex.pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ_ts_pi2
                  (u := (-1 : ℂ)) (by norm_num) (fun t ht ↦ by
                    rw [Set.uIcc_of_le hts_mem.2] at ht
                    refine Complex.mem_slitPlane_iff.mpr ?_
                    rcases eq_or_lt_of_le ht.1 with rfl | hgt
                    · left; rw [neg_one_mul, Complex.neg_re]; linarith
                    · right
                      have him_gt : 0 < ((-1 : ℂ) * γ t).im := by
                        rw [neg_one_mul, Complex.neg_im, (hγ_eq t).2]
                        have hlt := extBoundaryIm_strictAntiOn hN hts_mem
                          ⟨hts_mem.1.trans hgt.le, ht.2⟩ hgt
                        linarith
                      exact him_gt.ne')
                simpa only [neg_one_mul] using hv
              have harg_ts : Complex.arg (-γ ts) = 0 := Complex.arg_eq_zero_iff.mpr
                ⟨by rw [Complex.neg_re]; linarith,
                  by rw [Complex.neg_im, (hγ_eq ts).2, hts_eq, sub_self, neg_zero]⟩
              have harg_pi2 : Complex.arg (-γ (Real.pi / 2)) ≤ Real.pi / 2 := by
                have hre0 : 0 ≤ (-γ (Real.pi / 2)).re := by
                  rw [Complex.neg_re, (hγ_eq (Real.pi / 2)).1, extBoundaryRe_pi_div_two hN1]
                  linarith
                exact (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre0)).2
              linarith
            · have hm := hγ_neg_im_nonneg_Icc (ht1_pos.le.trans hts_mem.1) hts_mem.2 le_rfl
                  fun t ht ↦ by
                rw [(hγ_eq t).2]
                rcases eq_or_lt_of_le ht.1 with rfl | hgt
                · linarith
                · have hlt := extBoundaryIm_strictAntiOn hN hts_mem
                    ⟨hts_mem.1.trans hgt.le, ht.2⟩ hgt
                  linarith
              have hγ_t1_ts : TauCeti.IsPiecewiseC1On γ t1 ts :=
                hγ_mono (by linarith [Real.pi_pos, ht1_pos]) hts_mem.1
                  (hts_mem.2.trans (by linarith [Real.pi_pos]))
              have ht1_ts_nonpos : Complex.pathAngleVar γ t1 ts ≤ 0 := by
                have hev := Complex.pathAngleVar_eq_arg_sub_arg_of_re_nonneg_or_im_pos hγ_t1_ts
                  (fun t ht ↦ by
                    rw [Set.uIcc_of_le hts_mem.1] at ht
                    refine ⟨hγ_avoid t, ?_⟩
                    rcases eq_or_lt_of_le ht.2 with rfl | hlt
                    · left; exact hre_pos.le
                    · right; rw [(hγ_eq t).2]
                      have hgt := extBoundaryIm_strictAntiOn hN
                        ⟨ht.1, ht.2.trans hts_mem.2⟩ hts_mem hlt
                      linarith)
                have harg_ts0 : Complex.arg (γ ts) = 0 := Complex.arg_eq_zero_iff.mpr
                  ⟨hre_pos.le, by rw [(hγ_eq ts).2, hts_eq, sub_self]⟩
                have harg_t1_nn : 0 ≤ Complex.arg (γ t1) := Complex.arg_nonneg_iff.mpr
                  (by rw [(hγ_eq t1).2]; linarith)
                linarith
              linarith [Real.pi_pos]
          linarith
    · -- w.re > u(t1): u(t) < w.re on [t1, π/2]
      have h_outer_lt : Complex.pathAngleVar γ (-Real.pi) 0 +
          Complex.pathAngleVar γ (Real.pi / 2) Real.pi < 3 * Real.pi / 2 := by linarith
      rcases le_or_gt (extBoundaryRe N 0) w.re with hu0_le | hw_lt_u0
      · have h0_pi2_le : Complex.pathAngleVar γ 0 (Real.pi / 2) ≤ Real.pi := by
          refine hγ_neg_mono_neg_re_Icc le_rfl (by linarith [Real.pi_pos]) le_rfl fun t ht ↦ ?_
          rw [(hγ_eq t).1]
          rcases le_or_gt t t1 with hle | hgt
          · rcases eq_or_lt_of_le ht.1 with rfl | h0t
            · linarith
            · have hlt := extBoundaryRe_strictAntiOn hN1
                ⟨le_rfl, div_nonneg Real.pi_pos.le (by positivity)⟩ ⟨ht.1, hle⟩ h0t
              linarith
          · have hlt := extBoundaryRe_lt_of_mem_Ioc hN ⟨hgt, ht.2⟩
            linarith
        linarith
      · obtain ⟨t2, ht2_mem, ht2_eq⟩ := intermediate_value_Icc' ht1_pos.le
          (continuous_extBoundaryRe N).continuousOn ⟨hre_gt.le, hw_lt_u0.le⟩
        have h0_t2_le : Complex.pathAngleVar γ 0 t2 ≤ Real.pi := by
          refine hγ_neg_mono_re_Icc le_rfl ht2_mem.1 (ht2_mem.2.trans ht1_le) fun t ht ↦ ?_
          rw [(hγ_eq t).1]
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · linarith
          · have hgt := extBoundaryRe_strictAntiOn hN1
              ⟨ht.1, ht.2.trans ht2_mem.2⟩ ht2_mem hlt
            linarith
        have ht2_pi2_le : Complex.pathAngleVar γ t2 (Real.pi / 2) ≤ Real.pi := by
          refine hγ_neg_mono_neg_re_Icc ht2_mem.1 (ht2_mem.2.trans ht1_le) le_rfl fun t ht ↦ ?_
          rw [(hγ_eq t).1]
          rcases le_or_gt t t1 with hle | hgt
          · rcases eq_or_lt_of_le ht.1 with rfl | hlt
            · linarith
            · have hlt2 := extBoundaryRe_strictAntiOn hN1 ht2_mem ⟨ht2_mem.1.trans hlt.le, hle⟩ hlt
              linarith
          · have hlt2 := extBoundaryRe_lt_of_mem_Ioc hN ⟨hgt, ht.2⟩
            linarith
        have h0_pi2_split' : Complex.pathAngleVar γ 0 (Real.pi / 2) =
            Complex.pathAngleVar γ 0 t2 + Complex.pathAngleVar γ t2 (Real.pi / 2) :=
          (Complex.pathAngleVar_add_of_mem_Icc (c := t2) hγ_0_pi2
            ⟨ht2_mem.1, ht2_mem.2.trans ht1_le⟩ (fun t _ ↦ hγ_avoid t)).symm
        linarith

/-- The extremal odd polynomial `extPolynomial N` is univalent (*schlicht*) on
`Metric.ball (0 : ℂ) 1` for every `1 ≤ N`. -/
theorem isOddSchlichtPoly_extPolynomial {N : ℕ} (hN : 1 ≤ N) :
    IsOddSchlichtPoly N (extPolynomial N) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [extPolynomial_one]
    exact isOddSchlichtPoly_X le_rfl
  · have hnorm := isNormalizedOddRealPoly_extPolynomial hN
    rw [isOddSchlichtPoly_iff]
    refine ⟨hnorm, ?_⟩
    let f : ℂ → ℂ := fun z ↦ ((extPolynomial N).map (algebraMap ℝ ℂ)).eval z
    have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1) := extPolynomial_analyticOnNhd N
    refine Complex.isSchlicht_of_re_unitCircleWindingNumber_le_one hf_an hnorm.eval_zero
      (hnorm.deriv_zero hN) ?_
    intro w hw
    have hγ := Complex.isPiecewiseC1On_comp_exp_mul_I
      ((extPolynomial_analyticOnNhd N).mono Metric.sphere_subset_closedBall) (-Real.pi) Real.pi
    have hconj : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) :=
      fun z _ ↦ hnorm.eval_conj z
    have h_conj_sym : ∀ u : ℂ, u ∉ f '' Metric.sphere 0 1 →
        (Complex.unitCircleWindingNumber f (starRingEnd ℂ u)).re =
          (Complex.unitCircleWindingNumber f u).re :=
      fun u hu ↦ Complex.re_unitCircleWindingNumber_conj hγ hconj hu
    have h_neg_sym : ∀ u : ℂ, u ∉ f '' Metric.sphere 0 1 →
        (Complex.unitCircleWindingNumber f (-u)).re = (Complex.unitCircleWindingNumber f u).re :=
      fun u hu ↦ re_unitCircleWindingNumber_neg hN u hu
    rcases le_or_gt 0 w.re with hre_nn | hre_neg
    · rcases le_or_gt 0 w.im with him_nn | him_neg
      · exact re_unitCircleWindingNumber_extPolynomial_le_one_first_quadrant hN2 hw hre_nn him_nn
      · rw [← h_conj_sym w hw]
        have hcw : starRingEnd ℂ w ∉ f '' Metric.sphere 0 1 := fun ⟨z, hz, hfz⟩ ↦
          hw ⟨starRingEnd ℂ z, by simpa [Metric.mem_sphere, dist_zero_right] using hz,
            by change f (starRingEnd ℂ z) = w; rw [hconj z hz, hfz, Complex.conj_conj]⟩
        exact re_unitCircleWindingNumber_extPolynomial_le_one_first_quadrant hN2 hcw
          (by simpa using hre_nn) (by simp; linarith)
    · have hnw : -w ∉ f '' Metric.sphere 0 1 := fun ⟨z, hz, hfz⟩ ↦
        hw ⟨-z, by simpa [Metric.mem_sphere, dist_zero_right] using hz,
          by dsimp [f] at hfz ⊢; rw [hnorm.eval_neg, hfz, neg_neg]⟩
      rw [← h_neg_sym w hw]
      rcases le_or_gt 0 (-w).im with him_nn | him_neg
      · exact re_unitCircleWindingNumber_extPolynomial_le_one_first_quadrant hN2 hnw
          (by simp; linarith) him_nn
      · rw [← h_conj_sym (-w) hnw]
        have hcnw : starRingEnd ℂ (-w) ∉ f '' Metric.sphere 0 1 := fun ⟨z, hz, hfz⟩ ↦
          hnw ⟨starRingEnd ℂ z, by simpa [Metric.mem_sphere, dist_zero_right] using hz,
            by rw [hconj z hz, hfz, Complex.conj_conj]⟩
        exact re_unitCircleWindingNumber_extPolynomial_le_one_first_quadrant hN2 hcnw
          (by simp; linarith) (by simp at him_neg ⊢; linarith)

/-! ### 3. Section 1 optimality -/

/-- `extremalValue N` is the minimum value of `imagEvalAtI` on `IsOddSchlichtPoly N` when
`1 ≤ N`. -/
theorem isLeast_imagEvalAtI_schlicht {N : ℕ} (hN : 1 ≤ N) :
    IsLeast (imagEvalAtI '' {F : ℝ[X] | IsOddSchlichtPoly N F}) (extremalValue N) := by
  refine ⟨⟨extPolynomial N, isOddSchlichtPoly_extPolynomial hN, imagEvalAtI_extPolynomial hN⟩, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact extremalValue_le_imagEvalAtI_of_isOddSchlichtPoly hF

/-- For `1 ≤ N`, the infimum `schlichtMinValue N` equals `extremalValue N`. -/
theorem schlichtMinValue_eq {N : ℕ} (hN : 1 ≤ N) :
    schlichtMinValue N = extremalValue N := by
  rw [schlichtMinValue_def]
  exact (isLeast_imagEvalAtI_schlicht hN).csInf_eq

/-- Characterization of the extremizer among `Papers.arxiv_2208_02054.IsOddSchlichtPoly N`
(`1 ≤ N`): `F = extPolynomial N` if and only if `imagEvalAtI F = extremalValue N`. -/
theorem isOddSchlichtPoly_eq_iff {N : ℕ} {F : ℝ[X]} (hN : 1 ≤ N)
    (hF : IsOddSchlichtPoly N F) :
    F = extPolynomial N ↔ imagEvalAtI F = extremalValue N :=
  ⟨fun h ↦ by rw [h, imagEvalAtI_extPolynomial hN],
    fun h ↦ eq_extPolynomial_of_isOddSchlichtPoly_of_imagEvalAtI_eq hF h⟩

end Papers.arxiv_2208_02054
