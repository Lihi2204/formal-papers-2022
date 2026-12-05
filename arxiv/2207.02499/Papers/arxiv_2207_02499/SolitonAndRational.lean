module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2207_02499.Defs
public import Papers.arxiv_2207_02499.TravellingWaveODE
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Soliton and Rational Travelling-Wave Solutions of the YON Model

Formalizes Sections 2.4 (`:686-753`) and 2.5 (`:756-845`) of `arXiv:2207.02499v1`:
`sech` solitons (`b ≠ 0`, `b = 0`, `\eqref{bright}`, Fig. 3), repaired `|V b / (4 α²)|`
background, `m → 1⁻` limits of `cn`/repaired `dn`, repaired `\eqref{eq:sprime2_2}`, first rational
solution `\eqref{eq:rationalsol}` (smooth extension, `\eqref{eq:rationalsolN}`, Fig. 4), and
second rational solution `\eqref{eq15}` (`ω = -V² / 4`).
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology

/-! ### Hyperbolic, `arctan`, and rational calculus helpers -/
private lemma hasDerivAt_arctan_tanh_affine (a z₀ z : ℝ) :
    HasDerivAt (fun ζ ↦ Real.arctan (Real.tanh (a / 2 * (ζ - z₀))))
      (a / 2 * (Real.cosh (a * (z - z₀)))⁻¹) z := by
  set u := a / 2 * (z - z₀); have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hid : Real.cosh u ^ 2 + Real.sinh u ^ 2 ≠ 0 := by positivity
  refine (((Real.hasDerivAt_tanh u).comp z ((((hasDerivAt_id z).sub_const z₀).const_mul
    (a / 2)).congr_deriv (mul_one _))).arctan).congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [show a / 2 * (z - z₀) = u from rfl, Real.tanh_eq_sinh_div_cosh,
    show a * (z - z₀) = 2 * u by dsimp [u]; ring, Real.cosh_two_mul]; field_simp [hc, hid]
private lemma hasDerivAt_sech_u (a z₀ z : ℝ) :
    HasDerivAt (fun ζ ↦ a * (Real.cosh (a * (ζ - z₀)))⁻¹)
      (-(a ^ 2 * Real.tanh (a * (z - z₀)) * (Real.cosh (a * (z - z₀)))⁻¹)) z :=
  (((Real.hasDerivAt_inv_cosh _).comp z
    (by simpa using ((hasDerivAt_id z).sub_const z₀).const_mul a)).const_mul a).congr_deriv
    (by ring)
private lemma hasDerivAt_sech_u' (a z₀ z : ℝ) :
    HasDerivAt (fun ζ ↦ -(a ^ 2 * Real.tanh (a * (ζ - z₀)) * (Real.cosh (a * (ζ - z₀)))⁻¹))
      (-2 * (a * (Real.cosh (a * (z - z₀)))⁻¹) ^ 3 +
        a ^ 2 * (a * (Real.cosh (a * (z - z₀)))⁻¹)) z := by
  have hlin : HasDerivAt (fun ζ ↦ a * (ζ - z₀)) a z := by
    simpa using ((hasDerivAt_id z).sub_const z₀).const_mul a
  refine (((((Real.hasDerivAt_tanh _).comp z hlin).mul ((Real.hasDerivAt_inv_cosh _).comp z
    hlin)).const_mul (-(a ^ 2))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply, Function.comp_apply]; ring)).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have htsq : Real.tanh (a * (z - z₀)) ^ 2 = 1 - 1 / Real.cosh (a * (z - z₀)) ^ 2 := by
    linarith [Real.one_sub_tanh_sq (a * (z - z₀))]
  field_simp [(Real.cosh_pos _).ne']; rw [htsq]; field_simp [(Real.cosh_pos _).ne']; ring
private lemma sech_ode1 (a w : ℝ) : (-(a ^ 2 * Real.tanh w * (Real.cosh w)⁻¹)) ^ 2 =
    -(a * (Real.cosh w)⁻¹) ^ 4 + a ^ 2 * (a * (Real.cosh w)⁻¹) ^ 2 := by
  have htsq : Real.tanh w ^ 2 = 1 - 1 / Real.cosh w ^ 2 := by linarith [Real.one_sub_tanh_sq w]
  rw [neg_sq, mul_pow, mul_pow, htsq]; field_simp [(Real.cosh_pos w).ne']; ring
private lemma sign_mul_self_eq_abs (b : ℝ) : Real.sign b * b = |b| := by
  rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]
private lemma tendsto_inv_cosh_atTop_or_atBot {a z₀ : ℝ} (ha : a ≠ 0) :
    Tendsto (fun z ↦ (Real.cosh (a * (z - z₀)))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun z ↦ (Real.cosh (a * (z - z₀)))⁻¹) atBot (𝓝 0) := by
  have hT : Tendsto (· - z₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + z₀, fun _ ↦ le_sub_iff_add_le.mpr⟩
  have hB : Tendsto (· - z₀) atBot atBot :=
    tendsto_atBot_atBot.mpr fun b ↦ ⟨b + z₀, fun _ ↦ sub_le_iff_le_add.mpr⟩
  rcases lt_or_gt_of_ne ha with h | h <;> exact ⟨tendsto_inv_atTop_zero.comp (by first
    | exact Real.tendsto_cosh_atBot.comp (tendsto_const_nhds.neg_mul_atTop h hT)
    | exact Real.tendsto_cosh_atTop.comp (tendsto_const_nhds.pos_mul_atTop h hT)),
    tendsto_inv_atTop_zero.comp (by first
    | exact Real.tendsto_cosh_atTop.comp (tendsto_const_nhds.neg_mul_atBot h hB)
    | exact Real.tendsto_cosh_atBot.comp (tendsto_const_nhds.pos_mul_atBot h hB))⟩
private lemma hasDerivAt_quad_denom (d c z : ℝ) :
    HasDerivAt (fun ζ ↦ d + c * ζ ^ 2) (2 * c * z) z := by
  simpa using ((((hasDerivAt_id z).pow 2).const_mul c).const_add d).congr_deriv (by simp; ring)
private lemma hasDerivAt_inv_quad {d c z : ℝ} (hd : d + c * z ^ 2 ≠ 0) :
    HasDerivAt (fun ζ ↦ (d + c * ζ ^ 2)⁻¹) (-(2 * c * z) / (d + c * z ^ 2) ^ 2) z :=
  ((hasDerivAt_quad_denom d c z).inv hd).congr_deriv (by ring)
private lemma hasDerivAt_sqrt_div_quad {A d c : ℝ} (hA : 0 < A) (hd : 0 < d) (hc : 0 ≤ c)
    (z : ℝ) : HasDerivAt (fun ζ ↦ √(A / (d + c * ζ ^ 2)))
      (-(c * z / (d + c * z ^ 2)) * √(A / (d + c * z ^ 2))) z := by
  have hD : 0 < d + c * z ^ 2 := by positivity
  have hQ : 0 < A / (d + c * z ^ 2) := div_pos hA hD
  refine ((((hasDerivAt_inv_quad hD.ne').const_mul A).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [div_eq_mul_inv])).sqrt hQ.ne').congr_deriv ?_
  field_simp [hD.ne', (Real.sqrt_pos.mpr hQ).ne']; rw [Real.sq_sqrt hQ.le]; field_simp [hD.ne']
private lemma hasDerivAt_arctan_lin_div {c d : ℝ} (hd : d ≠ 0) (z : ℝ) :
    HasDerivAt (fun ζ ↦ Real.arctan (c * ζ / d)) (c * d / (d ^ 2 + c ^ 2 * z ^ 2)) z := by
  refine (by simpa using ((hasDerivAt_id z).const_mul c).div_const d :
    HasDerivAt (fun ζ ↦ c * ζ / d) (c / d) z).arctan.congr_deriv ?_
  field_simp [hd, (by positivity : 1 + (c * z / d) ^ 2 ≠ 0),
    (by positivity : d ^ 2 + c ^ 2 * z ^ 2 ≠ 0)]
private lemma hasDerivAt_const_add_div_quad {C A d c z : ℝ} (hd : d + c * z ^ 2 ≠ 0) :
    HasDerivAt (fun ζ ↦ C + A / (d + c * ζ ^ 2)) (-(2 * A * c * z) / (d + c * z ^ 2) ^ 2) z :=
  ((((hasDerivAt_inv_quad hd).const_mul A).const_add C).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [div_eq_mul_inv])).congr_deriv (by ring)
private lemma tendsto_sq_atBot : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
  simpa [Function.comp_def, sq_abs] using
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp (tendsto_abs_atBot_atTop (G := ℝ))

/-! ### Section 2.4: Soliton solutions (`b ≠ 0`, `b = 0`, and bright case) -/
/-- Frequency `ω` for the `sech` soliton solution of the YON model. -/
noncomputable def solitonOmega (σ α β V a b : ℝ) : ℝ :=
  (2 * β ^ 2 - 2 * α ^ 2 * (2 * V ^ 2 + a ^ 2) + 4 * V * α * b + b ^ 2 +
    σ * √(b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2)) / (8 * α ^ 2)
/-- Pointwise evaluation of `solitonOmega`. -/
@[simp, grind =] theorem solitonOmega_apply (σ α β V a b : ℝ) : solitonOmega σ α β V a b =
    (2 * β ^ 2 - 2 * α ^ 2 * (2 * V ^ 2 + a ^ 2) + 4 * V * α * b + b ^ 2 +
      σ * √(b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2)) / (8 * α ^ 2) := by rfl
/-- Phase profile `φ(z)` for the generic `sech` soliton solution. -/
noncomputable def solitonPhi (σ α V a b z₀ φ₀ z : ℝ) : ℝ :=
  (z - z₀) / (4 * α) * (2 * α * V + b + σ * Real.sign b * √(b ^ 2 - 4 * α ^ 2 * a ^ 2)) +
    Real.arctan (Real.tanh (a / 2 * (z - z₀))) - σ * Real.sign b * Real.arctan
      ((b - 2 * α * a) * Real.tanh (a / 2 * (z - z₀)) / √(b ^ 2 - 4 * α ^ 2 * a ^ 2)) + φ₀
/-- Pointwise evaluation of `solitonPhi`. -/
@[simp, grind =] theorem solitonPhi_apply (σ α V a b z₀ φ₀ z : ℝ) :
    solitonPhi σ α V a b z₀ φ₀ z = (z - z₀) / (4 * α) * (2 * α * V + b + σ * Real.sign b *
      √(b ^ 2 - 4 * α ^ 2 * a ^ 2)) + Real.arctan (Real.tanh (a / 2 * (z - z₀))) - σ *
        Real.sign b * Real.arctan ((b - 2 * α * a) * Real.tanh (a / 2 * (z - z₀)) /
          √(b ^ 2 - 4 * α ^ 2 * a ^ 2)) + φ₀ := by rfl
/-- Short-wave amplitude profile `s(z)` for the `sech` soliton solution. -/
noncomputable def solitonS (α V a b z₀ z : ℝ) : ℝ :=
  (1 / 2) * √(V * (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) / α ^ 2)
/-- Pointwise evaluation of `solitonS`. -/
@[simp, grind =] theorem solitonS_apply (α V a b z₀ z : ℝ) : solitonS α V a b z₀ z =
    (1 / 2) * √(V * (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) / α ^ 2) := by rfl
/-- Long-wave profile `ℓ(z)` for the `sech` soliton solution. -/
noncomputable def solitonLProfile (α β V a z₀ z : ℝ) : ℝ :=
  (β - α * V - 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) / (2 * α ^ 2)
/-- Pointwise evaluation of `solitonLProfile`. -/
@[simp, grind =] theorem solitonLProfile_apply (α β V a z₀ z : ℝ) : solitonLProfile α β V a z₀ z =
    (β - α * V - 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) / (2 * α ^ 2) := by rfl
/-- Long-wave field `L(x, t)` for the `sech` soliton solution. -/
noncomputable def solitonL (α β V a z₀ x t : ℝ) : ℝ :=
  travellingL (solitonLProfile α β V a z₀) V x t
/-- Unfolding identity for `solitonL`. -/
theorem solitonL_def (α β V a z₀ : ℝ) :
    solitonL α β V a z₀ = travellingL (solitonLProfile α β V a z₀) V := by rfl
/-- Pointwise evaluation of `solitonL`. -/
@[simp, grind =] theorem solitonL_apply (α β V a z₀ x t : ℝ) : solitonL α β V a z₀ x t =
    (β - α * V - 2 * α * a * (Real.cosh (a * (x - V * t - z₀)))⁻¹) / (2 * α ^ 2) := by
  rw [solitonL, travellingL_apply, solitonLProfile_apply]
/-- Complex short-wave field `S(x, t)` for the `sech` soliton solution. -/
noncomputable def solitonSField (σ α β V a b z₀ φ₀ x t : ℝ) : ℂ :=
  travellingS (solitonS α V a b z₀) (solitonPhi σ α V a b z₀ φ₀) (solitonOmega σ α β V a b) V x t
/-- Unfolding identity for `solitonSField`. -/
theorem solitonSField_def (σ α β V a b z₀ φ₀ : ℝ) : solitonSField σ α β V a b z₀ φ₀ =
    travellingS (solitonS α V a b z₀) (solitonPhi σ α V a b z₀ φ₀)
      (solitonOmega σ α β V a b) V := by rfl
/-- Pointwise evaluation of `solitonSField`. -/
@[simp, grind =] theorem solitonSField_apply (σ α β V a b z₀ φ₀ x t : ℝ) :
    solitonSField σ α β V a b z₀ φ₀ x t = travellingS (solitonS α V a b z₀)
      (solitonPhi σ α V a b z₀ φ₀) (solitonOmega σ α β V a b) V x t := by rfl
/-- Vanishing of `yonMu0` at `ω = solitonOmega`, `c = b - α V`, `μ₂ = a²`. -/
theorem yonMu0_solitonOmega {σ α β V a b : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hdisc : 0 ≤ b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2) :
    yonMu0 α β V (solitonOmega σ α β V a b) (b - α * V) 0 (a ^ 2) = 0 := by
  rw [yonMu0_apply, solitonOmega_apply]; set R := √(b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2)
  field_simp [hα]; ring_nf; rw [hσ, Real.sq_sqrt hdisc]; ring
private lemma strict_param_of_abs_div_gt_two {α a b : ℝ} (h : 2 < |b / (α * a)|) :
    α ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ 4 * α ^ 2 * a ^ 2 < b ^ 2 ∧ 2 * |α * a| < |b| := by
  have hnz : α * a ≠ 0 := fun h0 ↦ by rw [h0, div_zero, abs_zero] at h; linarith
  have hlt : 2 * |α * a| < |b| := by rwa [abs_div, lt_div_iff₀ (abs_pos.mpr hnz)] at h
  have hb : b ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlt; linarith [abs_nonneg (α * a)]
  have hsq : (2 * |α * a|) ^ 2 < |b| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (α * a)]) hlt
  rw [mul_pow, sq_abs, mul_pow, sq_abs] at hsq
  exact ⟨left_ne_zero_of_mul hnz, right_ne_zero_of_mul hnz, hb, by linarith, hlt⟩
private lemma sech_denom_ne_and_pos {α a b : ℝ} (w : ℝ) (h : 2 < |b / (α * a)|) :
    b + 2 * α * a * (Real.cosh w)⁻¹ ≠ 0 ∧
      ∀ V : ℝ, 0 < V * b → 0 < V * (b + 2 * α * a * (Real.cosh w)⁻¹) := by
  have hlt : |2 * α * a * (Real.cosh w)⁻¹| < |b| := by
    rw [show 2 * α * a * (Real.cosh w)⁻¹ = 2 * (α * a) * (Real.cosh w)⁻¹ by ring, abs_mul,
      abs_mul, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr (Real.cosh_pos w))]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (Real.one_le_cosh w))).trans_lt (strict_param_of_abs_div_gt_two h).2.2.2.2
  refine ⟨fun heq ↦ lt_irrefl _ (by
    rwa [show b = -(2 * α * a * (Real.cosh w)⁻¹) by linarith, abs_neg] at hlt), fun V hVb ↦ ?_⟩
  rcases mul_pos_iff.mp hVb with ⟨hV, hb⟩ | ⟨hV, hb⟩
  · exact mul_pos hV (by rw [abs_of_pos hb] at hlt; linarith [(abs_lt.mp hlt).1])
  · exact mul_pos_of_neg_of_neg hV (by rw [abs_of_neg hb] at hlt; linarith [(abs_lt.mp hlt).2])
private lemma yonPhaseU_soliton_eq {σ α β V a b w : ℝ} (hα : α ≠ 0)
    (hdisc : 0 ≤ b ^ 2 - 4 * α ^ 2 * a ^ 2) (hden : b + 2 * α * a * (Real.cosh w)⁻¹ ≠ 0) :
    yonPhaseU α β V (solitonOmega σ α β V a b) (b - α * V) (a ^ 2) (a * (Real.cosh w)⁻¹) =
      1 / (4 * α) * (2 * α * V + b + σ * Real.sign b * √(b ^ 2 - 4 * α ^ 2 * a ^ 2)) +
        a / 2 * (Real.cosh w)⁻¹ - σ * Real.sign b * (a / 2 * √(b ^ 2 - 4 * α ^ 2 * a ^ 2) *
          (Real.cosh w)⁻¹ / (b + 2 * α * a * (Real.cosh w)⁻¹)) := by
  rw [yonPhaseU_apply, solitonOmega_apply, sub_add_cancel, ← mul_assoc,
    show b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2 = (b ^ 2 - 4 * α ^ 2 * a ^ 2) * b ^ 2 by ring,
    Real.sqrt_mul hdisc, Real.sqrt_sq_eq_abs, mul_comm _ |b|, ← sign_mul_self_eq_abs b]
  generalize hD : b + 2 * α * a * (Real.cosh w)⁻¹ = D
  have hD0 : D ≠ 0 := hD ▸ hden; have hc : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
  field_simp [hα, hc, hD0]; rw [← hD]; field_simp [hc]; ring
private lemma hasDerivAt_soliton_second_arctan {α a b z₀ z : ℝ} (h : 2 < |b / (α * a)|) :
    HasDerivAt (fun ζ ↦ Real.arctan ((b - 2 * α * a) * Real.tanh (a / 2 * (ζ - z₀)) /
        √(b ^ 2 - 4 * α ^ 2 * a ^ 2)))
      (a / 2 * √(b ^ 2 - 4 * α ^ 2 * a ^ 2) * (Real.cosh (a * (z - z₀)))⁻¹ /
        (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹)) z := by
  obtain ⟨_, _, _, hsq, _⟩ := strict_param_of_abs_div_gt_two h
  set R := √(b ^ 2 - 4 * α ^ 2 * a ^ 2); set u := a / 2 * (z - z₀)
  have h2u : 2 * u = a * (z - z₀) := by dsimp [u]; ring
  have hd2 : b + 2 * α * a * (Real.cosh (2 * u))⁻¹ ≠ 0 := h2u ▸ (sech_denom_ne_and_pos _ h).1
  refine ((((Real.hasDerivAt_tanh u).comp z ((((hasDerivAt_id z).sub_const z₀).const_mul
    (a / 2)).congr_deriv (mul_one _))).const_mul (b - 2 * α * a)).div_const
    R).arctan.congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [← h2u, show a / 2 * (z - z₀) = u from rfl, Real.tanh_eq_sinh_div_cosh]
  generalize hD : b + 2 * α * a * (Real.cosh (2 * u))⁻¹ = D
  field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hsq)).ne', (Real.cosh_pos u).ne',
    (by positivity : 1 + ((b - 2 * α * a) * (Real.sinh u / Real.cosh u) / R) ^ 2 ≠ 0),
    (hD ▸ hd2 : D ≠ 0)]
  rw [← hD, Real.cosh_two_mul]
  field_simp [(by positivity : Real.cosh u ^ 2 + Real.sinh u ^ 2 ≠ 0)]
  rw [Real.sq_sqrt (sub_pos.mpr hsq).le,
    show Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 by linarith [Real.cosh_sq_sub_sinh_sq u]]
  have hR0 : R ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hsq)).ne'
  field_simp [hR0, (by linarith : b ^ 2 - α ^ 2 * a ^ 2 * 4 ≠ 0)]
  ring_nf; rw [Real.sq_sqrt (sub_pos.mpr hsq).le]; ring
/-- Exact phase-derivative identity for `solitonPhi` on `2 < |b / (α * a)|`. -/
theorem hasDerivAt_solitonPhi {σ α β V a b z₀ φ₀ z : ℝ} (h : 2 < |b / (α * a)|) :
    HasDerivAt (solitonPhi σ α V a b z₀ φ₀) (yonPhaseU α β V (solitonOmega σ α β V a b)
      (b - α * V) (a ^ 2) (a * (Real.cosh (a * (z - z₀)))⁻¹)) z := by
  obtain ⟨hα, _, _, hsq, _⟩ := strict_param_of_abs_div_gt_two h
  refine ((((((hasDerivAt_id z).sub_const z₀).div_const (4 * α)).mul_const
    (2 * α * V + b + σ * Real.sign b * √(b ^ 2 - 4 * α ^ 2 * a ^ 2))).add
    (hasDerivAt_arctan_tanh_affine a z₀ z)).sub ((hasDerivAt_soliton_second_arctan
    (z₀ := z₀) (z := z) h).const_mul (σ * Real.sign b)) |>.add_const φ₀
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [solitonPhi_apply]))
    |>.congr_deriv
      (yonPhaseU_soliton_eq hα (sub_pos.mpr hsq).le (sech_denom_ne_and_pos _ h).1).symm
/-- Exact phase-derivative identity for `solitonPhi` at the positive boundary `b = 2 α a`. -/
theorem hasDerivAt_solitonPhi_boundary_pos {σ α β V a b z₀ φ₀ z : ℝ}
    (hα : α ≠ 0) (hb0 : b ≠ 0) (hb : b = 2 * α * a) :
    HasDerivAt (solitonPhi σ α V a b z₀ φ₀) (yonPhaseU α β V (solitonOmega σ α β V a b)
      (b - α * V) (a ^ 2) (a * (Real.cosh (a * (z - z₀)))⁻¹)) z := by
  have hrad : b ^ 2 - 4 * α ^ 2 * a ^ 2 = 0 := by rw [hb]; ring
  have hsub0 : b - 2 * α * a = 0 := by rw [hb]; ring
  have hden : b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ ≠ 0 := by
    rw [show b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ =
      b * (1 + (Real.cosh (a * (z - z₀)))⁻¹) by rw [hb]; ring]
    exact mul_ne_zero hb0 (add_pos one_pos (inv_pos.mpr (Real.cosh_pos _))).ne'
  refine ((((((hasDerivAt_id z).sub_const z₀).div_const (4 * α)).mul_const (2 * α * V + b)).add
    (hasDerivAt_arctan_tanh_affine a z₀ z)).add_const φ₀ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [solitonPhi_apply, hrad, hsub0])).congr_deriv
    (by rw [yonPhaseU_soliton_eq hα hrad.ge hden, hrad, Real.sqrt_zero]; ring)
private lemma isYONSolve_sech_of_params {σ α β V a b z₀ : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hV : V ≠ 0) (hdisc4 : 0 ≤ b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2)
    (hpos : ∀ z : ℝ, 0 < V * (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹))
    (φ : ℝ → ℝ) (ω : ℝ) (hω : ω = solitonOmega σ α β V a b)
    (hφ : ∀ z : ℝ, HasDerivAt φ
      (yonPhaseU α β V ω (b - α * V) (a ^ 2) (a * (Real.cosh (a * (z - z₀)))⁻¹)) z) :
    IsYONSolve α β (travellingS (solitonS α V a b z₀) φ ω V)
      (travellingL (solitonLProfile α β V a z₀) V) := by
  refine isYONSolve_travelling_of_u_ode hα hV (hasDerivAt_sech_u a z₀) (hasDerivAt_sech_u' a z₀)
    (fun z ↦ by simpa [sub_add_cancel, mul_assoc] using hpos z)
    (fun _ ↦ by rw [hω, yonMu0_solitonOmega hσ hα hdisc4, add_zero]; exact sech_ode1 a _)
    (fun _ ↦ rfl) hφ (fun z ↦ ?_) fun z ↦ by
      rw [solitonLProfile_apply, solitonS_apply, mul_pow,
        Real.sq_sqrt (div_nonneg (hpos z).le (sq_nonneg α)), yonC1_apply]
      field_simp [hα, hV]; ring
  rw [solitonS_apply, show V * (b - α * V + α * V + 2 * α * (a * (Real.cosh (a * (z - z₀)))⁻¹)) /
    (4 * α ^ 2) = (1 / 2) ^ 2 * (V * (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) / α ^ 2)
      by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
/-- Global YON classical solution theorem for the generic `sech` soliton (`2 < |b / (α * a)|`). -/
theorem isYONSolve_soliton {σ α β V a b z₀ φ₀ : ℝ}
    (hσ : σ ^ 2 = 1) (hV : V ≠ 0) (h : 2 < |b / (α * a)|) (hVb : 0 < V * b) :
    IsYONSolve α β (solitonSField σ α β V a b z₀ φ₀) (solitonL α β V a z₀) := by
  obtain ⟨hα, _, _, hsq, _⟩ := strict_param_of_abs_div_gt_two h
  rw [solitonSField_def, solitonL_def]; exact isYONSolve_sech_of_params hσ hα hV
    (mul_nonneg (sub_pos.mpr hsq).le (sq_nonneg b) |>.trans_eq (by ring))
    (fun z ↦ (sech_denom_ne_and_pos (a * (z - z₀)) h).2 V hVb) _ _ rfl
    (fun _ ↦ hasDerivAt_solitonPhi h)
/-- Global YON classical solution theorem at the positive boundary `b = 2 * α * a`. -/
theorem isYONSolve_soliton_boundary_pos {σ α β V a b z₀ φ₀ : ℝ}
    (hσ : σ ^ 2 = 1) (hα : α ≠ 0) (hV : V ≠ 0) (hb : b = 2 * α * a) (hVb : 0 < V * b) :
    IsYONSolve α β (solitonSField σ α β V a b z₀ φ₀) (solitonL α β V a z₀) := by
  rw [solitonSField_def, solitonL_def]; exact isYONSolve_sech_of_params hσ hα hV
    (by rw [hb]; ring_nf; rfl) (fun z ↦ by
      rw [show V * (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) =
        (V * b) * (1 + (Real.cosh (a * (z - z₀)))⁻¹) by rw [hb]; ring]
      exact mul_pos hVb (add_pos one_pos (inv_pos.mpr (Real.cosh_pos _)))) _ _ rfl
    (fun _ ↦ hasDerivAt_solitonPhi_boundary_pos hα (right_ne_zero_of_mul hVb.ne') hb)
/-- Exact squared modulus of `solitonSField` when the radical argument is nonnegative. -/
theorem norm_solitonSField_sq_eq {σ α β V a b z₀ φ₀ x t : ℝ} (hα : α ≠ 0)
    (hnonneg : 0 ≤ V * (b + 2 * α * a * (Real.cosh (a * (x - V * t - z₀)))⁻¹)) :
    ‖solitonSField σ α β V a b z₀ φ₀ x t‖ ^ 2 =
      V * b / (4 * α ^ 2) + V * a / (2 * α) * (Real.cosh (a * (x - V * t - z₀)))⁻¹ := by
  rw [solitonSField_apply, norm_travellingS_sq, solitonS_apply, mul_pow,
    Real.sq_sqrt (div_nonneg hnonneg (sq_nonneg α))]; field_simp [hα]; ring
/-- Asymptotic background `|V b / (4 α²)|` of `|S|²` (repairing paper's `|V b / (4 α)|`) and
asymptotic background `(β - α V) / (2 α²)` of `L` as `z → ±∞`. -/
theorem soliton_asymptotics_and_amplitudes {σ α β V a b z₀ φ₀ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hnonneg : ∀ z : ℝ, 0 ≤ V * (b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹))
    (hVb : 0 ≤ V * b) :
    Tendsto (fun z ↦ ‖solitonSField σ α β V a b z₀ φ₀ z 0‖ ^ 2) atTop (𝓝 |V * b / (4 * α ^ 2)|) ∧
      Tendsto (fun z ↦ ‖solitonSField σ α β V a b z₀ φ₀ z 0‖ ^ 2) atBot
        (𝓝 |V * b / (4 * α ^ 2)|) ∧
      Tendsto (solitonLProfile α β V a z₀) atTop (𝓝 ((β - α * V) / (2 * α ^ 2))) ∧
      Tendsto (solitonLProfile α β V a z₀) atBot (𝓝 ((β - α * V) / (2 * α ^ 2))) ∧
      ‖solitonSField σ α β V a b z₀ φ₀ z₀ 0‖ ^ 2 - V * b / (4 * α ^ 2) = V * a / (2 * α) ∧
      solitonLProfile α β V a z₀ z₀ - (β - α * V) / (2 * α ^ 2) = -(a / α) := by
  obtain ⟨htop, hbot⟩ := tendsto_inv_cosh_atTop_or_atBot (z₀ := z₀) ha
  have hbg : |V * b / (4 * α ^ 2)| = V * b / (4 * α ^ 2) :=
    abs_of_nonneg (div_nonneg hVb (by positivity))
  have hs : (fun z ↦ ‖solitonSField σ α β V a b z₀ φ₀ z 0‖ ^ 2) = fun z ↦
      V * b / (4 * α ^ 2) + V * a / (2 * α) * (Real.cosh (a * (z - z₀)))⁻¹ := funext fun z ↦ by
    simpa only [mul_zero, sub_zero] using norm_solitonSField_sq_eq (σ := σ) (β := β) (φ₀ := φ₀)
      hα (x := z) (t := 0) (by rw [mul_zero, sub_zero]; exact hnonneg z)
  have hl : solitonLProfile α β V a z₀ = fun z ↦
      (β - α * V) / (2 * α ^ 2) - a / α * (Real.cosh (a * (z - z₀)))⁻¹ := funext fun z ↦ by
    rw [solitonLProfile_apply]; field_simp [hα]
  exact ⟨by rw [hs, hbg]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul htop),
    by rw [hs, hbg]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hbot),
    by rw [hl]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul htop),
    by rw [hl]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hbot),
    by rw [congrFun hs z₀]; simp, by rw [congrFun hl z₀]; simp⟩

/-! #### Special `b = 0` soliton and bright soliton (`\eqref{bright}`) -/
/-- Frequency `ω` for the `b = 0` soliton solution. -/
noncomputable def solitonBZeroOmega (α β V a : ℝ) : ℝ :=
  (2 * β ^ 2 - 2 * α ^ 2 * (2 * V ^ 2 + a ^ 2)) / (8 * α ^ 2)
/-- Pointwise evaluation of `solitonBZeroOmega`. -/
@[simp, grind =] theorem solitonBZeroOmega_apply (α β V a : ℝ) : solitonBZeroOmega α β V a =
    (2 * β ^ 2 - 2 * α ^ 2 * (2 * V ^ 2 + a ^ 2)) / (8 * α ^ 2) := by rfl
/-- Phase profile `φ(z)` for the `b = 0` soliton solution. -/
noncomputable def solitonBZeroPhi (V a z₀ φ₀ z : ℝ) : ℝ :=
  V * (z - z₀) / 2 + Real.arctan (Real.tanh (a / 2 * (z - z₀))) + φ₀
/-- Pointwise evaluation of `solitonBZeroPhi`. -/
@[simp, grind =] theorem solitonBZeroPhi_apply (V a z₀ φ₀ z : ℝ) : solitonBZeroPhi V a z₀ φ₀ z =
    V * (z - z₀) / 2 + Real.arctan (Real.tanh (a / 2 * (z - z₀))) + φ₀ := by rfl
/-- Short-wave field `S(x, t)` for the `b = 0` soliton solution. -/
noncomputable def solitonBZeroSField (α β V a z₀ φ₀ x t : ℝ) : ℂ :=
  travellingS (solitonS α V a 0 z₀) (solitonBZeroPhi V a z₀ φ₀) (solitonBZeroOmega α β V a) V x t
/-- Unfolding identity for `solitonBZeroSField`. -/
theorem solitonBZeroSField_def (α β V a z₀ φ₀ : ℝ) : solitonBZeroSField α β V a z₀ φ₀ =
    travellingS (solitonS α V a 0 z₀) (solitonBZeroPhi V a z₀ φ₀)
      (solitonBZeroOmega α β V a) V := by rfl
/-- Pointwise evaluation of `solitonBZeroSField`. -/
@[simp, grind =] theorem solitonBZeroSField_apply (α β V a z₀ φ₀ x t : ℝ) :
    solitonBZeroSField α β V a z₀ φ₀ x t = travellingS (solitonS α V a 0 z₀)
      (solitonBZeroPhi V a z₀ φ₀) (solitonBZeroOmega α β V a) V x t := by rfl
/-- Long-wave field `L(x, t)` for the `b = 0` soliton solution. -/
noncomputable def solitonBZeroL (α β V a z₀ x t : ℝ) : ℝ := solitonL α β V a z₀ x t
/-- Unfolding identity for `solitonBZeroL`. -/
theorem solitonBZeroL_def (α β V a z₀ : ℝ) :
    solitonBZeroL α β V a z₀ = solitonL α β V a z₀ := by rfl
/-- Pointwise evaluation of `solitonBZeroL`. -/
@[simp, grind =] theorem solitonBZeroL_apply (α β V a z₀ x t : ℝ) :
    solitonBZeroL α β V a z₀ x t = solitonL α β V a z₀ x t := by rfl
/-- Global YON classical solution theorem for the `b = 0` soliton under `α * V * a > 0`. -/
theorem isYONSolve_soliton_b_zero {α β V a z₀ φ₀ : ℝ} (hpos : 0 < α * V * a) :
    IsYONSolve α β (solitonBZeroSField α β V a z₀ φ₀) (solitonBZeroL α β V a z₀) := by
  obtain ⟨⟨hα, hV⟩, ha⟩ : (α ≠ 0 ∧ V ≠ 0) ∧ a ≠ 0 := by simpa [mul_ne_zero_iff] using hpos.ne'
  rw [solitonBZeroSField_def, solitonBZeroL_def, solitonL_def]
  refine isYONSolve_sech_of_params (σ := 1) (by norm_num) hα hV (by norm_num) (fun z ↦ by
      rw [show V * (0 + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) =
        2 * (α * V * a) * (Real.cosh (a * (z - z₀)))⁻¹ by ring]
      exact mul_pos (mul_pos two_pos hpos) (inv_pos.mpr (Real.cosh_pos _))) _ _
    (by simp only [solitonBZeroOmega_apply, solitonOmega_apply]; ring_nf; simp) fun z ↦ ?_
  refine ((((((hasDerivAt_id z).sub_const z₀).const_mul V).div_const 2).add
    (hasDerivAt_arctan_tanh_affine a z₀ z)).add_const φ₀ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [solitonBZeroPhi_apply])).congr_deriv ?_
  have hden : 0 - α * V + α * V + 2 * α * (a * (Real.cosh (a * (z - z₀)))⁻¹) ≠ 0 := by
    rw [sub_add_cancel, zero_add]; exact mul_ne_zero (mul_ne_zero two_ne_zero hα)
      (mul_ne_zero ha (inv_ne_zero (Real.cosh_pos _).ne'))
  rw [yonPhaseU_apply, solitonBZeroOmega_apply]; field_simp [hα, hden]; ring
/-- Frequency `ω` for the bright soliton `\eqref{bright}`. -/
noncomputable def brightSolitonOmega (α β a : ℝ) : ℝ := -(β ^ 2 + α ^ 2 * a ^ 2) / (4 * α ^ 2)
/-- Pointwise evaluation of `brightSolitonOmega`. -/
@[simp, grind =] theorem brightSolitonOmega_apply (α β a : ℝ) :
    brightSolitonOmega α β a = -(β ^ 2 + α ^ 2 * a ^ 2) / (4 * α ^ 2) := by rfl
/-- Phase profile `φ(z)` for the bright soliton `\eqref{bright}`. -/
noncomputable def brightSolitonPhi (α β a z₀ φ₀ z : ℝ) : ℝ :=
  β * (z - z₀) / (2 * α) + Real.arctan (Real.tanh (a / 2 * (z - z₀))) + φ₀
/-- Pointwise evaluation of `brightSolitonPhi`. -/
@[simp, grind =] theorem brightSolitonPhi_apply (α β a z₀ φ₀ z : ℝ) :
    brightSolitonPhi α β a z₀ φ₀ z =
      β * (z - z₀) / (2 * α) + Real.arctan (Real.tanh (a / 2 * (z - z₀))) + φ₀ := by rfl
/-- Amplitude profile `s(z)` for the bright soliton `\eqref{bright}`. -/
noncomputable def brightSolitonS (α β a z₀ z : ℝ) : ℝ :=
  (√2 / 2) * √(β * a * (Real.cosh (a * (z - z₀)))⁻¹ / α ^ 2)
/-- Pointwise evaluation of `brightSolitonS`. -/
@[simp, grind =] theorem brightSolitonS_apply (α β a z₀ z : ℝ) : brightSolitonS α β a z₀ z =
    (√2 / 2) * √(β * a * (Real.cosh (a * (z - z₀)))⁻¹ / α ^ 2) := by rfl
/-- Complex short-wave field `S(x, t)` for the bright soliton `\eqref{bright}`. -/
noncomputable def brightSolitonSField (α β a z₀ φ₀ x t : ℝ) : ℂ :=
  travellingS (brightSolitonS α β a z₀) (brightSolitonPhi α β a z₀ φ₀)
    (brightSolitonOmega α β a) (β / α) x t
/-- Pointwise evaluation of `brightSolitonSField`. -/
@[simp, grind =] theorem brightSolitonSField_apply (α β a z₀ φ₀ x t : ℝ) :
    brightSolitonSField α β a z₀ φ₀ x t = travellingS (brightSolitonS α β a z₀)
      (brightSolitonPhi α β a z₀ φ₀) (brightSolitonOmega α β a) (β / α) x t := by rfl
/-- Long-wave field `L(x, t)` for the bright soliton `\eqref{bright}`. -/
noncomputable def brightSolitonL (α β a z₀ x t : ℝ) : ℝ :=
  -(a * (Real.cosh (a * (x - β / α * t - z₀)))⁻¹) / α
/-- Pointwise evaluation of `brightSolitonL`. -/
@[simp, grind =] theorem brightSolitonL_apply (α β a z₀ x t : ℝ) :
    brightSolitonL α β a z₀ x t = -(a * (Real.cosh (a * (x - β / α * t - z₀)))⁻¹) / α := by rfl
/-- Global YON classical solution theorem for the bright soliton `\eqref{bright}`. -/
theorem isYONSolve_brightSoliton {α β a z₀ φ₀ : ℝ} (hα : α ≠ 0) (hβa : 0 < β * a) :
    IsYONSolve α β (brightSolitonSField α β a z₀ φ₀) (brightSolitonL α β a z₀) := by
  have hS : brightSolitonSField α β a z₀ φ₀ = solitonBZeroSField α β (β / α) a z₀ φ₀ := by
    funext x t; simp only [brightSolitonSField_apply, solitonBZeroSField_apply, travellingS_apply]
    congr 1
    · simp only [brightSolitonS_apply, solitonS_apply]
      rw [show (β / α) * (0 + 2 * α * a * (Real.cosh (a * (x - β / α * t - z₀)))⁻¹) / α ^ 2 =
          2 * (β * a * (Real.cosh (a * (x - β / α * t - z₀)))⁻¹ / α ^ 2) by
        field_simp [hα]; ring, Real.sqrt_mul two_pos.le]; congr 1; ring
    · simp only [brightSolitonPhi_apply, solitonBZeroPhi_apply, brightSolitonOmega_apply,
        solitonBZeroOmega_apply]
      rw [show β / α * (x - β / α * t - z₀) / 2 = β * (x - β / α * t - z₀) / (2 * α) by ring,
        show -(β ^ 2 + α ^ 2 * a ^ 2) / (4 * α ^ 2) = (2 * β ^ 2 - 2 * α ^ 2 *
          (2 * (β / α) ^ 2 + a ^ 2)) / (8 * α ^ 2) by field_simp [hα]; ring]
  have hL : brightSolitonL α β a z₀ = solitonBZeroL α β (β / α) a z₀ := by
    funext x t; simp; field_simp [hα]; ring
  rw [hS, hL]; exact isYONSolve_soliton_b_zero (by rwa [mul_div_cancel₀ _ hα])
/-- Figure 3 bright soliton witness (`α = 1/2`, `β = 2`, `a = 1/4`, `V = 4`, `z₀ = -20`). -/
theorem isYONSolve_brightSoliton_fig3 (φ₀ : ℝ) :
    IsYONSolve (1 / 2) 2 (brightSolitonSField (1 / 2) 2 (1 / 4) (-20) φ₀)
      (brightSolitonL (1 / 2) 2 (1 / 4) (-20)) :=
  isYONSolve_brightSoliton (by norm_num) (by norm_num)

/-! #### `m → 1⁻` limits of the `cn` and repaired `dn` elliptic solutions -/
private lemma tendsto_nhdsLT_one_id : Tendsto (fun m : ℝ ↦ m) (𝓝[<] 1) (𝓝 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds
/-- Convergence of `jacobiDn m (u m)` to `(cosh u₀)⁻¹` as `m → 1⁻` whenever `u m → u₀`. -/
theorem tendsto_jacobiDn_comp_nhdsLT_one {u : ℝ → ℝ} {u₀ : ℝ}
    (hu : Tendsto u (𝓝[<] 1) (𝓝 u₀)) :
    Tendsto (fun m ↦ TauCeti.Real.jacobiDn m (u m)) (𝓝[<] 1) (𝓝 ((Real.cosh u₀)⁻¹)) := by
  have hsn : Tendsto (fun m ↦ TauCeti.Real.jacobiSn m (u m)) (𝓝[<] 1) (𝓝 (Real.tanh u₀)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ dist_triangle _ (TauCeti.Real.jacobiSn m u₀) _) (by
        simpa using (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦
          (show dist (TauCeti.Real.jacobiSn m (u m)) (TauCeti.Real.jacobiSn m u₀) ≤
              |TauCeti.Real.jacobiAm m (u m) - TauCeti.Real.jacobiAm m u₀| by
            simpa [Real.dist_eq, TauCeti.Real.jacobiSn_def] using
              Real.abs_sin_sub_sin_le _ _).trans
            (by simpa [Real.dist_eq] using
              (TauCeti.Real.lipschitzWith_jacobiAm m).dist_le_mul (u m) u₀))
          (tendsto_iff_dist_tendsto_zero.mp hu)).add
          (tendsto_iff_dist_tendsto_zero.mp (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one u₀))))
  simpa only [← TauCeti.Real.jacobiDn_def, one_pow, one_mul, Real.sqrt_one_sub_tanh_sq] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_nhdsLT_one_id.pow 2).mul (hsn.pow 2))).sqrt
private lemma tendsto_prod_cn (w : ℝ) :
    Tendsto (fun m ↦ (m, TauCeti.Real.jacobiCn m w)) (𝓝[<] 1) (𝓝 (1, (Real.cosh w)⁻¹)) :=
  tendsto_nhdsLT_one_id.prodMk_nhds
    (by simpa [one_div] using TauCeti.Real.tendsto_jacobiCn_nhdsLT_one w)
private lemma tendsto_prod_dn (a w : ℝ) :
    Tendsto (fun m ↦ (m, TauCeti.Real.jacobiDn m (a / m * w)))
      (𝓝[<] 1) (𝓝 (1, (Real.cosh (a * w))⁻¹)) :=
  tendsto_nhdsLT_one_id.prodMk_nhds (tendsto_jacobiDn_comp_nhdsLT_one (by
    simpa using ((by fun_prop (disch := exact one_ne_zero) :
      ContinuousAt (fun m ↦ a / m * w) 1).tendsto.mono_left nhdsWithin_le_nhds)))
private lemma soliton_phiDeriv_lim {σ α β V a b z₀ φ₀ z D : ℝ} (h : 2 < |b / (α * a)|)
    (hD : D = b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹) :
    1 / (4 * α) * (2 * α * V + b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ +
      σ * √((b - 2 * a * α) * (b + 2 * a * α) * b ^ 2) / D) =
        deriv (solitonPhi σ α V a b z₀ φ₀) z := by
  obtain ⟨hα, _, _, hsq, _⟩ := strict_param_of_abs_div_gt_two h
  have hden := (sech_denom_ne_and_pos (a * (z - z₀)) h).1
  rw [show (b - 2 * a * α) * (b + 2 * a * α) * b ^ 2 = (b ^ 2 - 4 * α ^ 2 * a ^ 2) * b ^ 2
      by ring, Real.sqrt_mul (sub_pos.mpr hsq).le, Real.sqrt_sq_eq_abs, mul_comm _ |b|,
    (hasDerivAt_solitonPhi (β := β) (σ := σ) (V := V) (φ₀ := φ₀) h).deriv,
    yonPhaseU_soliton_eq hα (sub_pos.mpr hsq).le hden, ← sign_mul_self_eq_abs b, hD]
  generalize hE : b + 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ = E
  field_simp [hα, (hE ▸ hden : E ≠ 0)]; rw [← hE]; field_simp [(Real.cosh_pos _).ne']; ring
/-- As `m → 1⁻`, the `cn` frequency `\eqref{omegacn}` converges to `solitonOmega`. -/
theorem tendsto_cn_omega_nhdsLT_one (σ α β V a b : ℝ) :
    Tendsto (fun m : ℝ ↦ (2 * β ^ 2 + 2 * α ^ 2 * (a ^ 2 * (1 - 2 * m ^ 2) - 2 * V ^ 2) +
        4 * α * V * b + b ^ 2 + σ * √((b - 2 * a * m * α) * (b + 2 * a * m * α) *
          (b ^ 2 + 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2))) / (8 * α ^ 2))
      (𝓝[<] 1) (𝓝 (solitonOmega σ α β V a b)) :=
  ((ContinuousAt.tendsto (x := (1 : ℝ)) (by fun_prop)).mono_left nhdsWithin_le_nhds).trans_eq
    (congrArg 𝓝 (by rw [show (b - 2 * a * 1 * α) * (b + 2 * a * 1 * α) *
      (b ^ 2 + 4 * a ^ 2 * (1 - 1 ^ 2) * α ^ 2) = b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2 by ring,
      solitonOmega_apply]; ring))
/-- As `m → 1⁻`, the `cn` short-wave amplitude profile converges to `solitonS`. -/
theorem tendsto_cn_s_nhdsLT_one (α V a b z₀ z : ℝ) :
    Tendsto (fun m : ℝ ↦
        (1 / 2) * √(V * (b + 2 * m * α * a * TauCeti.Real.jacobiCn m (a * (z - z₀))) / α ^ 2))
      (𝓝[<] 1) (𝓝 (solitonS α V a b z₀ z)) :=
  ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 / 2) * √(V * (b + 2 * p.1 * α * a * p.2) /
    α ^ 2)).continuousAt.tendsto.comp (tendsto_prod_cn _)).trans_eq (congrArg 𝓝 (by simp))
/-- As `m → 1⁻`, the `cn` long-wave field converges to `solitonL`. -/
theorem tendsto_cn_L_nhdsLT_one (α β V a z₀ x t : ℝ) :
    Tendsto (fun m : ℝ ↦ (β - α * V - 2 * m * α * a *
        TauCeti.Real.jacobiCn m (a * (x - V * t - z₀))) / (2 * α ^ 2))
      (𝓝[<] 1) (𝓝 (solitonL α β V a z₀ x t)) :=
  ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (β - α * V - 2 * p.1 * α * a * p.2) /
    (2 * α ^ 2)).continuousAt.tendsto.comp (tendsto_prod_cn _)).trans_eq (congrArg 𝓝 (by simp))
/-- As `m → 1⁻`, the `cn` phase derivative `\eqref{eq:Jecphi}` converges to `deriv solitonPhi`. -/
theorem tendsto_cn_phiDeriv_nhdsLT_one {σ α β V a b z₀ φ₀ z : ℝ} (h : 2 < |b / (α * a)|) :
    Tendsto (fun m : ℝ ↦ 1 / (4 * α) *
        (b + 2 * α * (V + m * a * TauCeti.Real.jacobiCn m (a * (z - z₀))) +
          σ * √((b - 2 * a * m * α) * (b + 2 * a * m * α) *
            (b ^ 2 + 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2)) /
            (2 * m * α * a * TauCeti.Real.jacobiCn m (a * (z - z₀)) + b)))
      (𝓝[<] 1) (𝓝 (deriv (solitonPhi σ α V a b z₀ φ₀) z)) := by
  have hd0 : 2 * 1 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ + b ≠ 0 := by
    simpa [add_comm, mul_assoc] using (sech_denom_ne_and_pos (a * (z - z₀)) h).1
  refine ((by fun_prop (disch := exact hd0) : ContinuousAt (fun p : ℝ × ℝ ↦ 1 / (4 * α) *
    (b + 2 * α * (V + p.1 * a * p.2) + σ * √((b - 2 * a * p.1 * α) * (b + 2 * a * p.1 * α) *
      (b ^ 2 + 4 * a ^ 2 * (1 - p.1 ^ 2) * α ^ 2)) / (2 * p.1 * α * a * p.2 + b)))
    (1, _)).tendsto.comp (tendsto_prod_cn _)).trans_eq (congrArg 𝓝 ?_)
  rw [← soliton_phiDeriv_lim (β := β) (φ₀ := φ₀)
    (D := 2 * 1 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ + b) h (by ring)]; ring_nf
/-- As `m → 1⁻`, the repaired `dn` frequency converges to `solitonOmega`. -/
theorem tendsto_dn_omega_nhdsLT_one {α : ℝ} (hα : α ≠ 0) (σ β V a b : ℝ) :
    Tendsto (fun m : ℝ ↦ (2 * α ^ 2 * (-2 * V ^ 2 * m ^ 2 + (m ^ 2 - 2) * a ^ 2) +
        4 * V * m ^ 2 * α * b + m ^ 2 * (2 * β ^ 2 + b ^ 2) +
        σ * √((m * b - 2 * a * α) * (m * b + 2 * a * α) *
          (m ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2))) / (8 * m ^ 2 * α ^ 2))
      (𝓝[<] 1) (𝓝 (solitonOmega σ α β V a b)) := by
  refine ((ContinuousAt.tendsto (x := (1 : ℝ)) (by fun_prop (disch := positivity))).mono_left
      nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
  rw [show (1 * b - 2 * a * α) * (1 * b + 2 * a * α) * (1 ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - 1 ^ 2) *
    α ^ 2) = b ^ 4 - 4 * α ^ 2 * a ^ 2 * b ^ 2 by ring, solitonOmega_apply]; ring
/-- As `m → 1⁻`, the repaired `dn` short-wave amplitude converges to `solitonS`. -/
theorem tendsto_dn_s_nhdsLT_one {α : ℝ} (hα : α ≠ 0) (V a b z₀ z : ℝ) :
    Tendsto (fun m : ℝ ↦ (1 / 2) * √(V * (m * b + 2 * α * a *
        TauCeti.Real.jacobiDn m (a / m * (z - z₀))) / (m * α ^ 2)))
      (𝓝[<] 1) (𝓝 (solitonS α V a b z₀ z)) :=
  ((by fun_prop (disch := exact (by positivity : (1 : ℝ) * α ^ 2 ≠ 0)) : ContinuousAt
    (fun p : ℝ × ℝ ↦ (1 / 2) * √(V * (p.1 * b + 2 * α * a * p.2) / (p.1 * α ^ 2)))
    (1, _)).tendsto.comp (tendsto_prod_dn a _)).trans_eq (congrArg 𝓝 (by simp))
/-- As `m → 1⁻`, the repaired `dn` long-wave field converges to `solitonL`. -/
theorem tendsto_dn_L_nhdsLT_one {α : ℝ} (hα : α ≠ 0) (β V a z₀ x t : ℝ) :
    Tendsto (fun m : ℝ ↦ (m * (β - α * V) - 2 * α * a *
        TauCeti.Real.jacobiDn m (a / m * (x - V * t - z₀))) / (2 * m * α ^ 2))
      (𝓝[<] 1) (𝓝 (solitonL α β V a z₀ x t)) :=
  ((by fun_prop (disch := exact (by positivity : 2 * (1 : ℝ) * α ^ 2 ≠ 0)) : ContinuousAt
    (fun p : ℝ × ℝ ↦ (p.1 * (β - α * V) - 2 * α * a * p.2) / (2 * p.1 * α ^ 2))
    (1, _)).tendsto.comp (tendsto_prod_dn a _)).trans_eq (congrArg 𝓝 (by simp))
/-- As `m → 1⁻`, the repaired `dn` phase derivative converges to `deriv (solitonPhi)`. -/
theorem tendsto_dn_phiDeriv_nhdsLT_one {σ α β V a b z₀ φ₀ z : ℝ} (h : 2 < |b / (α * a)|) :
    Tendsto (fun m : ℝ ↦ 1 / (4 * m * α) *
        (2 * V * m * α + m * b + 2 * α * a * TauCeti.Real.jacobiDn m (a / m * (z - z₀)) +
          σ * √((m * b - 2 * a * α) * (m * b + 2 * a * α) *
            (m ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2)) /
            (2 * α * a * TauCeti.Real.jacobiDn m (a / m * (z - z₀)) + m * b)))
      (𝓝[<] 1) (𝓝 (deriv (solitonPhi σ α V a b z₀ φ₀) z)) := by
  obtain ⟨hα, _, _, _, _⟩ := strict_param_of_abs_div_gt_two h
  have hd0 : 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ + 1 * b ≠ 0 := by
    simpa [add_comm, mul_assoc] using (sech_denom_ne_and_pos (a * (z - z₀)) h).1
  refine ((by fun_prop (disch := first | exact (by simp [hα] : 4 * (1 : ℝ) * α ≠ 0) | exact hd0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ 1 / (4 * p.1 * α) * (2 * V * p.1 * α + p.1 * b +
      2 * α * a * p.2 + σ * √((p.1 * b - 2 * a * α) * (p.1 * b + 2 * a * α) *
        (p.1 ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - p.1 ^ 2) * α ^ 2)) / (2 * α * a * p.2 + p.1 * b)))
    (1, _)).tendsto.comp (tendsto_prod_dn a _)).trans_eq (congrArg 𝓝 ?_)
  rw [← soliton_phiDeriv_lim (β := β) (φ₀ := φ₀)
    (D := 2 * α * a * (Real.cosh (a * (z - z₀)))⁻¹ + 1 * b) h (by ring)]; ring_nf

/-! ### Section 2.5: First rational solution (`\eqref{eq:rationalsol}`) -/
/-- Frequency `ω` for the first rational solution `\eqref{eq:rationalsol}`. -/
noncomputable def rational1Omega (α β V : ℝ) : ℝ :=
  (α ^ 2 * V ^ 2 - 8 * α * β * V + 4 * β ^ 2) / (12 * α ^ 2)
/-- Pointwise evaluation of `rational1Omega`. -/
@[simp, grind =] theorem rational1Omega_apply (α β V : ℝ) :
    rational1Omega α β V = (α ^ 2 * V ^ 2 - 8 * α * β * V + 4 * β ^ 2) / (12 * α ^ 2) := by rfl
/-- Repaired quadrature `\eqref{eq:sprime2_2}` (restoring the missing `s²` factor). -/
theorem yonQuad11_rational1Omega {α β V : ℝ} (hα : α ≠ 0) (hV : V ≠ 0) (s : ℝ) :
    yonQuad11 α β V (rational1Omega α β V) 0 0 0 s = -(α ^ 2 / V ^ 2) * s ^ 2 *
      (s ^ 4 - V / α ^ 2 * (α * V - β) * s ^ 2 + V ^ 2 / (3 * α ^ 4) * (α * V - β) ^ 2) := by
  rw [yonQuad11_apply, rational1Omega_apply]; field_simp [hα, hV]; ring
/-- Short-wave amplitude profile `s(z)` for `\eqref{eq:rationalsol}`. -/
noncomputable def rational1SProfile (α β V z : ℝ) : ℝ :=
  z / (√3 * α) * √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
/-- Pointwise evaluation of `rational1SProfile`. -/
@[simp, grind =] theorem rational1SProfile_apply (α β V z : ℝ) : rational1SProfile α β V z =
    z / (√3 * α) * √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2)) := by rfl
/-- Long-wave profile `ℓ(z)` for `\eqref{eq:rationalsol}`. -/
noncomputable def rational1LProfile (α β V z : ℝ) : ℝ :=
  -(2 * (α * V - β) ^ 3 * z ^ 2) / (3 * α ^ 2 * (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
/-- Pointwise evaluation of `rational1LProfile`. -/
@[simp, grind =] theorem rational1LProfile_apply (α β V z : ℝ) : rational1LProfile α β V z =
    -(2 * (α * V - β) ^ 3 * z ^ 2) / (3 * α ^ 2 * (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2)) := by rfl
/-- Literal phase profile `φ(z)` from `\eqref{eq:rationalsol}` (singular at `z = 0`). -/
noncomputable def rational1Phi (α β V φ₀ z : ℝ) : ℝ :=
  Real.arctan (3 * α / ((α * V - β) * z)) + (V / 2 + (α * V - β) / (3 * α)) * z + φ₀
/-- Pointwise evaluation of `rational1Phi`. -/
@[simp, grind =] theorem rational1Phi_apply (α β V φ₀ z : ℝ) : rational1Phi α β V φ₀ z =
    Real.arctan (3 * α / ((α * V - β) * z)) + (V / 2 + (α * V - β) / (3 * α)) * z + φ₀ := by rfl
/-- Globally smooth phase profile extending `rational1Phi` across `z = 0`. -/
noncomputable def rational1PhiSmooth (α β V φ₀ z : ℝ) : ℝ :=
  -Real.arctan ((α * V - β) * z / (3 * α)) + (V / 2 + (α * V - β) / (3 * α)) * z + φ₀
/-- Pointwise evaluation of `rational1PhiSmooth`. -/
@[simp, grind =] theorem rational1PhiSmooth_apply (α β V φ₀ z : ℝ) :
    rational1PhiSmooth α β V φ₀ z = -Real.arctan ((α * V - β) * z / (3 * α)) +
      (V / 2 + (α * V - β) / (3 * α)) * z + φ₀ := by rfl
/-- Complex short-wave field `S(x, t)` for literal `\eqref{eq:rationalsol}`. -/
noncomputable def rational1SField (α β V φ₀ x t : ℝ) : ℂ :=
  travellingS (rational1SProfile α β V) (rational1Phi α β V φ₀) (rational1Omega α β V) V x t
/-- Unfolding identity for `rational1SField`. -/
theorem rational1SField_def (α β V φ₀ : ℝ) : rational1SField α β V φ₀ =
    travellingS (rational1SProfile α β V)
      (rational1Phi α β V φ₀) (rational1Omega α β V) V := by rfl
/-- Pointwise evaluation of `rational1SField`. -/
@[simp, grind =] theorem rational1SField_apply (α β V φ₀ x t : ℝ) :
    rational1SField α β V φ₀ x t = travellingS (rational1SProfile α β V)
      (rational1Phi α β V φ₀) (rational1Omega α β V) V x t := by rfl
/-- Globally smooth complex short-wave field `S(x, t)` for the first rational solution. -/
noncomputable def rational1SFieldSmooth (α β V φ₀ x t : ℝ) : ℂ :=
  travellingS (rational1SProfile α β V) (rational1PhiSmooth α β V φ₀)
    (rational1Omega α β V) V x t
/-- Unfolding identity for `rational1SFieldSmooth`. -/
theorem rational1SFieldSmooth_def (α β V φ₀ : ℝ) : rational1SFieldSmooth α β V φ₀ =
    travellingS (rational1SProfile α β V) (rational1PhiSmooth α β V φ₀)
      (rational1Omega α β V) V := by rfl
/-- Pointwise evaluation of `rational1SFieldSmooth`. -/
@[simp, grind =] theorem rational1SFieldSmooth_apply (α β V φ₀ x t : ℝ) :
    rational1SFieldSmooth α β V φ₀ x t = travellingS (rational1SProfile α β V)
      (rational1PhiSmooth α β V φ₀) (rational1Omega α β V) V x t := by rfl
/-- Long-wave field `L(x, t)` for `\eqref{eq:rationalsol}`. -/
noncomputable def rational1L (α β V x t : ℝ) : ℝ := travellingL (rational1LProfile α β V) V x t
/-- Unfolding identity for `rational1L`. -/
theorem rational1L_def (α β V : ℝ) :
    rational1L α β V = travellingL (rational1LProfile α β V) V := by rfl
/-- Pointwise evaluation of `rational1L`. -/
@[simp, grind =] theorem rational1L_apply (α β V x t : ℝ) : rational1L α β V x t =
    -(2 * (α * V - β) ^ 3 * (x - V * t) ^ 2) /
      (3 * α ^ 2 * (9 * α ^ 2 + (α * V - β) ^ 2 * (x - V * t) ^ 2)) := by
  rw [rational1L, travellingL_apply, rational1LProfile_apply]
private lemma rational1_num_pos {α β V : ℝ} (hpos : 0 < V * (α * V - β)) :
    0 < V * (α * V - β) ^ 3 :=
  (mul_pos hpos (sq_pos_of_ne_zero (right_ne_zero_of_mul hpos.ne'))).trans_eq (by ring)
private noncomputable def rational1SDeriv (α β V z : ℝ) : ℝ := 3 * √3 * α /
  (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2) *
  √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
private noncomputable def rational1PhiDeriv (α β V z : ℝ) : ℝ := V / 2 + (α * V - β) / (3 * α) -
  3 * α * (α * V - β) / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2)
private lemma hasDerivAt_rational1SProfile {α β V : ℝ} (hα : α ≠ 0) (hpos : 0 < V * (α * V - β))
    (z : ℝ) : HasDerivAt (rational1SProfile α β V) (rational1SDeriv α β V z) z := by
  have hS3 : (√(3 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hD : 9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_id z).div_const (√3 * α)).mul (hasDerivAt_sqrt_div_quad
    (rational1_num_pos hpos) (by positivity : 0 < 9 * α ^ 2) (sq_nonneg (α * V - β)) z)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [rational1SProfile_apply])).congr_deriv ?_
  dsimp only [id_eq]; rw [rational1SDeriv]
  set R := √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
  field_simp [hα, hS3, hD]
  linear_combination (-(α ^ 2 * R) * 3) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
private lemma hasDerivAt_rational1SDeriv {α β V : ℝ} (hα : α ≠ 0) (hpos : 0 < V * (α * V - β))
    (z : ℝ) : HasDerivAt (rational1SDeriv α β V)
      (-(9 * √3 * α * (α * V - β) ^ 2 * z / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2) ^ 2) *
        √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))) z := by
  have hD : 9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0 := by positivity
  exact ((((hasDerivAt_inv_quad hD).const_mul (3 * √3 * α)).mul (hasDerivAt_sqrt_div_quad
    (rational1_num_pos hpos) (by positivity : 0 < 9 * α ^ 2) (sq_nonneg (α * V - β)) z))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply, rational1SDeriv]; rw [div_eq_mul_inv])).congr_deriv
    (by field_simp [hD]; ring)
private lemma hasDerivAt_rational1PhiSmooth {α β V φ₀ : ℝ} (hα : α ≠ 0) (z : ℝ) :
    HasDerivAt (rational1PhiSmooth α β V φ₀) (rational1PhiDeriv α β V z) z :=
  ((((hasDerivAt_arctan_lin_div (c := α * V - β) (mul_ne_zero three_ne_zero hα) z).neg.add
    ((hasDerivAt_id z).const_mul (V / 2 + (α * V - β) / (3 * α)))).add_const φ₀
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [rational1PhiSmooth_apply]))
    |>.congr_deriv (by rw [rational1PhiDeriv]; ring_nf))
private lemma hasDerivAt_rational1PhiDeriv {α β V : ℝ} (hα : α ≠ 0) (z : ℝ) :
    HasDerivAt (rational1PhiDeriv α β V)
      (6 * α * (α * V - β) ^ 3 * z / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2) ^ 2) z :=
  ((hasDerivAt_const_add_div_quad (C := V / 2 + (α * V - β) / (3 * α))
    (A := -(3 * α * (α * V - β))) (by positivity : 9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [rational1PhiDeriv, sub_eq_add_neg, neg_div])).congr_deriv (by ring)
/-- Direct derivative of `rational1Phi` on `z ≠ 0` using `HasDerivAt.arctan` and `.inv`. -/
theorem hasDerivAt_rational1Phi {α β V φ₀ z : ℝ} (hα : α ≠ 0) (hδ : α * V - β ≠ 0) (hz : z ≠ 0) :
    HasDerivAt (rational1Phi α β V φ₀) (V / 2 + (α * V - β) / (3 * α) -
      3 * α * (α * V - β) / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2)) z := by
  have hz' := hasDerivAt_id z
  refine (((hz'.const_mul (α * V - β)).inv (mul_ne_zero hδ hz) |>.const_mul (3 * α)).arctan.add
    (hz'.const_mul (V / 2 + (α * V - β) / (3 * α))) |>.add_const φ₀ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [rational1Phi_apply, div_eq_mul_inv])).congr_deriv ?_
  dsimp only [Pi.inv_apply, id_eq]
  field_simp [hα, hδ, hz, (by positivity : 1 + (3 * α * ((α * V - β) * z)⁻¹) ^ 2 ≠ 0),
    (by positivity : 9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0)]; ring
private lemma isYONSolveAt_rational1_of_phi {α β V : ℝ} {φ : ℝ → ℝ} {x t : ℝ}
    (hα : α ≠ 0) (hV : V ≠ 0) (hpos : 0 < V * (α * V - β))
    (hφ : ∀ᶠ ζ in 𝓝 (x - V * t), HasDerivAt φ (rational1PhiDeriv α β V ζ) ζ) :
    IsYONSolveAt α β (travellingS (rational1SProfile α β V) φ (rational1Omega α β V) V)
      (travellingL (rational1LProfile α β V) V) x t := by
  set z := x - V * t; have hS3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hS3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hD : 9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hR : ∀ ζ, √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * ζ ^ 2)) ^ 2 =
      V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * ζ ^ 2) := fun _ ↦
    Real.sq_sqrt (div_pos (rational1_num_pos hpos) (by positivity)).le
  rw [isYONSolveAt_travelling_iff (c₁ := 0) hV
    (Eventually.of_forall (hasDerivAt_rational1SProfile hα hpos))
    (hasDerivAt_rational1SDeriv hα hpos z) hφ (hasDerivAt_rational1PhiDeriv hα z)
    (Eventually.of_forall fun ζ ↦ by
      rw [rational1LProfile_apply, rational1SProfile_apply, mul_pow, div_pow, mul_pow, hS3_sq, hR]
      field_simp [hα, hV]; ring)]
  simp only [yonTravelEq1_apply, yonTravelEq2_apply, rational1Omega_apply,
    rational1SProfile_apply, rational1SDeriv, rational1PhiDeriv]
  set R := √(V * (α * V - β) ^ 3 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
  have hR2 : (z / (√3 * α) * R) ^ 2 = z ^ 2 / (√3 ^ 2 * α ^ 2) * R ^ 2 := by ring
  exact ⟨by rw [hR2, hR]; field_simp [hα, hV, hS3, hD]; rw [hS3_sq]; ring,
    by rw [show (z / (√3 * α) * R) ^ 3 = (z / (√3 * α) * R) * (z / (√3 * α) * R) ^ 2 by ring,
        show (z / (√3 * α) * R) ^ 5 = (z / (√3 * α) * R) * ((z / (√3 * α) * R) ^ 2) ^ 2 by ring,
        hR2, hR]; field_simp [hα, hV, hS3, hD]; simp only [hS3_sq]
       field_simp [hα, hV, hD]; ring⟩
/-- Global YON classical solution theorem for `rational1SFieldSmooth` (including `z = 0`). -/
theorem isYONSolve_rational1_smooth {α β V φ₀ : ℝ}
    (hα : α ≠ 0) (hV : V ≠ 0) (hpos : 0 < V * (α * V - β)) :
    IsYONSolve α β (rational1SFieldSmooth α β V φ₀) (rational1L α β V) :=
  isYONSolve_iff.mpr fun _ _ ↦ by
    rw [rational1SFieldSmooth_def, rational1L_def]; exact isYONSolveAt_rational1_of_phi hα hV hpos
      (Eventually.of_forall (hasDerivAt_rational1PhiSmooth hα))
/-- Literal `\eqref{eq:rationalsol}` satisfies `IsYONSolveOn` on `{p | p.1 - V * p.2 ≠ 0}`. -/
theorem isYONSolveOn_rational1 {α β V φ₀ : ℝ}
    (hα : α ≠ 0) (hV : V ≠ 0) (hpos : 0 < V * (α * V - β)) :
    IsYONSolveOn α β (rational1SField α β V φ₀) (rational1L α β V)
      {p : ℝ × ℝ | p.1 - V * p.2 ≠ 0} :=
  isYONSolveOn_iff.mpr fun _ hp ↦ by
    rw [rational1SField_def, rational1L_def]; exact isYONSolveAt_rational1_of_phi hα hV hpos
      ((continuousAt_id.eventually_ne hp).mono fun _ hζ ↦
        hasDerivAt_rational1Phi hα (right_ne_zero_of_mul hpos.ne') hζ)
/-- Complex short-wave field `S(x, t)` for literal `\eqref{eq:rationalsolN}`. -/
noncomputable def rational1NewellSField (α V φ₀ x t : ℝ) : ℂ :=
  travellingS (fun z ↦ z / (√3 * α) * √(α * V ^ 4 / (9 + V ^ 2 * z ^ 2)))
    (fun z ↦ Real.arctan (3 / (V * z)) + (V / 2 + V / 3) * z + φ₀) (V ^ 2 / 12) V x t
/-- Pointwise evaluation of `rational1NewellSField`. -/
@[simp, grind =] theorem rational1NewellSField_apply (α V φ₀ x t : ℝ) :
    rational1NewellSField α V φ₀ x t = travellingS (fun z ↦ z / (√3 * α) *
      √(α * V ^ 4 / (9 + V ^ 2 * z ^ 2))) (fun z ↦ Real.arctan (3 / (V * z)) +
        (V / 2 + V / 3) * z + φ₀) (V ^ 2 / 12) V x t := by rfl
/-- Smooth complex short-wave field `S(x, t)` for `\eqref{eq:rationalsolN}`. -/
noncomputable def rational1NewellSFieldSmooth (α V φ₀ x t : ℝ) : ℂ :=
  travellingS (fun z ↦ z / (√3 * α) * √(α * V ^ 4 / (9 + V ^ 2 * z ^ 2)))
    (fun z ↦ -Real.arctan (V * z / 3) + (V / 2 + V / 3) * z + φ₀) (V ^ 2 / 12) V x t
/-- Pointwise evaluation of `rational1NewellSFieldSmooth`. -/
@[simp, grind =] theorem rational1NewellSFieldSmooth_apply (α V φ₀ x t : ℝ) :
    rational1NewellSFieldSmooth α V φ₀ x t = travellingS (fun z ↦ z / (√3 * α) *
      √(α * V ^ 4 / (9 + V ^ 2 * z ^ 2))) (fun z ↦ -Real.arctan (V * z / 3) +
        (V / 2 + V / 3) * z + φ₀) (V ^ 2 / 12) V x t := by rfl
/-- Long-wave field `L(x, t)` for `\eqref{eq:rationalsolN}`. -/
noncomputable def rational1NewellL (α V x t : ℝ) : ℝ :=
  travellingL (fun z ↦ -(2 * V ^ 3 * z ^ 2) / (3 * α * (9 + V ^ 2 * z ^ 2))) V x t
/-- Pointwise evaluation of `rational1NewellL`. -/
@[simp, grind =] theorem rational1NewellL_apply (α V x t : ℝ) : rational1NewellL α V x t =
    -(2 * V ^ 3 * (x - V * t) ^ 2) / (3 * α * (9 + V ^ 2 * (x - V * t) ^ 2)) := by
  rw [rational1NewellL, travellingL_apply]
private lemma rational1Newell_eq_beta_zero {α V φ₀ : ℝ} (hα : α ≠ 0) :
    rational1NewellSField α V φ₀ = rational1SField α 0 V φ₀ ∧
      rational1NewellSFieldSmooth α V φ₀ = rational1SFieldSmooth α 0 V φ₀ ∧
      rational1NewellL α V = rational1L α 0 V := by
  have hrad : ∀ z, α * V ^ 4 / (9 + V ^ 2 * z ^ 2) = V * (α * V - 0) ^ 3 /
      (9 * α ^ 2 + (α * V - 0) ^ 2 * z ^ 2) := fun _ ↦ by field_simp [hα]; ring
  have hO : V ^ 2 / 12 = rational1Omega α 0 V := by
    rw [rational1Omega_apply]; field_simp [hα]; ring
  refine ⟨?_, ?_, ?_⟩ <;> funext x t <;> simp only [rational1NewellSField_apply,
    rational1SField_apply, rational1NewellSFieldSmooth_apply, rational1SFieldSmooth_apply,
    rational1NewellL_apply, rational1L_apply, travellingS_apply, rational1SProfile_apply,
    rational1Phi_apply, rational1PhiSmooth_apply, sub_zero, hrad, hO] <;>
    first | (congr 3; field_simp [hα]; done) | field_simp [hα]
/-- Global YON (`β = 0`) solution for the smooth `\eqref{eq:rationalsolN}` when `α > 0`. -/
theorem isYONSolve_rational1Newell_smooth {α V φ₀ : ℝ} (hα : 0 < α) (hV : V ≠ 0) :
    IsYONSolve α 0 (rational1NewellSFieldSmooth α V φ₀) (rational1NewellL α V) := by
  obtain ⟨_, hS, hL⟩ := rational1Newell_eq_beta_zero (V := V) (φ₀ := φ₀) hα.ne'
  rw [hS, hL]; exact isYONSolve_rational1_smooth hα.ne' hV (by
    simpa [sub_zero, ← pow_two, mul_left_comm] using mul_pos hα (sq_pos_of_ne_zero hV))
/-- Literal `\eqref{eq:rationalsolN}` solves `YON(α, 0)` on `x - V t ≠ 0` (`α > 0`). -/
theorem isYONSolveOn_rational1Newell {α V φ₀ : ℝ} (hα : 0 < α) (hV : V ≠ 0) :
    IsYONSolveOn α 0 (rational1NewellSField α V φ₀) (rational1NewellL α V)
      {p : ℝ × ℝ | p.1 - V * p.2 ≠ 0} := by
  obtain ⟨hS, _, hL⟩ := rational1Newell_eq_beta_zero (V := V) (φ₀ := φ₀) hα.ne'
  rw [hS, hL]; exact isYONSolveOn_rational1 hα.ne' hV (by
    simpa [sub_zero, ← pow_two, mul_left_comm] using mul_pos hα (sq_pos_of_ne_zero hV))
private lemma isNewellSolveAt_one_iff_isYONSolveAt {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsNewellSolveAt 1 S L x t ↔ IsYONSolveAt 1 0 S L x t := by
  rw [isNewellSolveAt_iff, isYONSolveAt_iff,
    show newellEq1 1 S L x t = yonEq1 1 0 S L x t by simp [newellEq1_apply, yonEq1_apply],
    show newellEq2 1 S L x t = yonEq2 S L x t by simp [newellEq2_apply, yonEq2_apply]]
/-- Global Newell (`σ = 1`) solution for smooth `\eqref{eq:rationalsolN}` at `α = 1`. -/
theorem isNewellSolve_rational1Newell_smooth {V φ₀ : ℝ} (hV : V ≠ 0) :
    IsNewellSolve 1 (rational1NewellSFieldSmooth 1 V φ₀) (rational1NewellL 1 V) :=
  isNewellSolve_iff.mpr fun x t ↦ isNewellSolveAt_one_iff_isYONSolveAt.mpr
    (isYONSolve_iff.mp (isYONSolve_rational1Newell_smooth one_pos hV) x t)
/-- Literal `\eqref{eq:rationalsolN}` at `α = 1` solves `(N)` (`σ = 1`) away from `x = V t`. -/
theorem isNewellSolveOn_rational1Newell {V φ₀ : ℝ} (hV : V ≠ 0) :
    IsNewellSolveOn 1 (rational1NewellSField 1 V φ₀) (rational1NewellL 1 V)
      {p : ℝ × ℝ | p.1 - V * p.2 ≠ 0} :=
  isNewellSolveOn_iff.mpr fun p hp ↦ isNewellSolveAt_one_iff_isYONSolveAt.mpr
    (isYONSolveOn_iff.mp (isYONSolveOn_rational1Newell one_pos hV) p hp)
/-- Figure 4 first rational witness (`α = 2`, `β = 1`, `V = 1`). -/
theorem isYONSolve_rational1_smooth_fig4 (φ₀ : ℝ) :
    IsYONSolve 2 1 (rational1SFieldSmooth 2 1 1 φ₀) (rational1L 2 1 1) :=
  isYONSolve_rational1_smooth (by norm_num) (by norm_num) (by norm_num)
/-- Figure 4 literal first rational witness (`α = 2`, `β = 1`, `V = 1`) away from `x = t`. -/
theorem isYONSolveOn_rational1_fig4 (φ₀ : ℝ) :
    IsYONSolveOn 2 1 (rational1SField 2 1 1 φ₀) (rational1L 2 1 1)
      {p : ℝ × ℝ | p.1 - 1 * p.2 ≠ 0} :=
  isYONSolveOn_rational1 (by norm_num) (by norm_num) (by norm_num)
private lemma tendsto_sq_div_linear_sq {c d : ℝ} (hc : c ≠ 0) (hd : 0 < d) :
    Tendsto (fun z : ℝ ↦ z ^ 2 / (d + c ^ 2 * z ^ 2)) atTop (𝓝 (1 / c ^ 2)) ∧
      Tendsto (fun z : ℝ ↦ z ^ 2 / (d + c ^ 2 * z ^ 2)) atBot (𝓝 (1 / c ^ 2)) := by
  have go {F} (hF : Tendsto (fun z : ℝ ↦ z ^ 2) F atTop) (hne : ∀ᶠ z in F, z ≠ (0 : ℝ)) :
      Tendsto (fun z : ℝ ↦ z ^ 2 / (d + c ^ 2 * z ^ 2)) F (𝓝 (1 / c ^ 2)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := d).div_atTop hF).add
      (tendsto_const_nhds (x := c ^ 2))) (by positivity : 0 + c ^ 2 ≠ 0)).congr'
      (hne.mono fun z hz ↦ by dsimp only [Pi.div_apply]; field_simp [hz,
        (by positivity : d + c ^ 2 * z ^ 2 ≠ 0)])).trans_eq (by rw [zero_add])
  exact ⟨go (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)) (eventually_ne_atTop 0),
    go tendsto_sq_atBot (eventually_ne_atBot 0)⟩
/-- Background and depression properties of `rational1` (`YON_fluids_arXiv.tex:793`). -/
theorem rational1_asymptotics_and_depression {α β V φ₀ : ℝ}
    (hα : α ≠ 0) (hpos : 0 < V * (α * V - β)) :
    Tendsto (fun z ↦ ‖rational1SField α β V φ₀ z 0‖) atTop (𝓝 √(V * (α * V - β) / (3 * α ^ 2))) ∧
      Tendsto (fun z ↦ ‖rational1SField α β V φ₀ z 0‖) atBot
        (𝓝 √(V * (α * V - β) / (3 * α ^ 2))) ∧
      Tendsto (rational1LProfile α β V) atTop (𝓝 (-(2 * (α * V - β)) / (3 * α ^ 2))) ∧
      Tendsto (rational1LProfile α β V) atBot (𝓝 (-(2 * (α * V - β)) / (3 * α ^ 2))) ∧
      rational1SProfile α β V 0 = 0 ∧ rational1LProfile α β V 0 = 0 := by
  have hδ : α * V - β ≠ 0 := right_ne_zero_of_mul hpos.ne'
  obtain ⟨htop, hbot⟩ := tendsto_sq_div_linear_sq (d := 9 * α ^ 2) hδ (by positivity)
  have hnorm : (fun z ↦ ‖rational1SField α β V φ₀ z 0‖) = fun z ↦
      √((V * (α * V - β) ^ 3 / (3 * α ^ 2)) *
        (z ^ 2 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2))) := funext fun z ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), rational1SField_apply, norm_travellingS_sq, mul_zero,
      sub_zero, rational1SProfile_apply, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_pos (rational1_num_pos hpos) (by positivity)).le]; ring_nf
  have hl_eq : rational1LProfile α β V = fun z ↦ -(2 * (α * V - β) ^ 3 / (3 * α ^ 2)) *
      (z ^ 2 / (9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2)) := funext fun z ↦ by
    rw [rational1LProfile_apply]
    field_simp [hα, (by positivity : 9 * α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0)]
  have h1 : (V * (α * V - β) ^ 3 / (3 * α ^ 2)) * (1 / (α * V - β) ^ 2) =
      V * (α * V - β) / (3 * α ^ 2) := by field_simp [hα, hδ]
  have h2 : -(2 * (α * V - β) ^ 3 / (3 * α ^ 2)) * (1 / (α * V - β) ^ 2) =
      -(2 * (α * V - β)) / (3 * α ^ 2) := by field_simp [hα, hδ]
  exact ⟨by rw [hnorm, ← h1]; exact (tendsto_const_nhds.mul htop).sqrt,
    by rw [hnorm, ← h1]; exact (tendsto_const_nhds.mul hbot).sqrt,
    by rw [hl_eq, ← h2]; exact tendsto_const_nhds.mul htop,
    by rw [hl_eq, ← h2]; exact tendsto_const_nhds.mul hbot, by simp, by simp⟩

/-! ### Section 2.5: Second bright rational solution (repaired `\eqref{eq15}`) -/
/-- Repaired frequency `ω = -V² / 4` for `\eqref{eq15}` (repairing `ω = -c² / 4`). -/
noncomputable def rational2Omega (V : ℝ) : ℝ := -(V ^ 2) / 4
/-- Pointwise evaluation of `rational2Omega`. -/
@[simp, grind =] theorem rational2Omega_apply (V : ℝ) : rational2Omega V = -(V ^ 2) / 4 := by rfl
/-- Quadrature identity for the second rational solution (`c₁ = c₂ = c₃ = 0`, `ω = -V² / 4`). -/
theorem yonQuad11_rational2Omega {α β V : ℝ} (hα : α ≠ 0) (hV : V ≠ 0) (s : ℝ) :
    yonQuad11 α β V (rational2Omega V) 0 0 0 s =
      -(α ^ 2 / V ^ 2) * s ^ 4 * (s ^ 2 - V / α ^ 2 * (α * V - β)) := by
  rw [yonQuad11_apply, rational2Omega_apply]; field_simp [hα, hV]; ring
/-- Short-wave amplitude profile `s(z)` for `\eqref{eq15}`. -/
noncomputable def rational2SProfile (α β V z : ℝ) : ℝ :=
  √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
/-- Pointwise evaluation of `rational2SProfile`. -/
@[simp, grind =] theorem rational2SProfile_apply (α β V z : ℝ) :
    rational2SProfile α β V z = √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2)) := by rfl
/-- Long-wave profile `ℓ(z)` for `\eqref{eq15}`. -/
noncomputable def rational2LProfile (α β V z : ℝ) : ℝ :=
  -(2 * (α * V - β)) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2)
/-- Pointwise evaluation of `rational2LProfile`. -/
@[simp, grind =] theorem rational2LProfile_apply (α β V z : ℝ) :
    rational2LProfile α β V z = -(2 * (α * V - β)) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2) := by rfl
/-- Phase profile `φ(z)` for `\eqref{eq15}`. -/
noncomputable def rational2Phi (α β V φ₀ z : ℝ) : ℝ :=
  V / 2 * z + Real.arctan ((α * V - β) * z / α) + φ₀
/-- Pointwise evaluation of `rational2Phi`. -/
@[simp, grind =] theorem rational2Phi_apply (α β V φ₀ z : ℝ) :
    rational2Phi α β V φ₀ z = V / 2 * z + Real.arctan ((α * V - β) * z / α) + φ₀ := by rfl
/-- Complex short-wave field `S(x, t)` for `\eqref{eq15}`. -/
noncomputable def rational2SField (α β V φ₀ x t : ℝ) : ℂ :=
  travellingS (rational2SProfile α β V) (rational2Phi α β V φ₀) (rational2Omega V) V x t
/-- Unfolding identity for `rational2SField`. -/
theorem rational2SField_def (α β V φ₀ : ℝ) : rational2SField α β V φ₀ =
    travellingS (rational2SProfile α β V) (rational2Phi α β V φ₀) (rational2Omega V) V := by rfl
/-- Pointwise evaluation of `rational2SField`. -/
@[simp, grind =] theorem rational2SField_apply (α β V φ₀ x t : ℝ) :
    rational2SField α β V φ₀ x t = travellingS (rational2SProfile α β V)
      (rational2Phi α β V φ₀) (rational2Omega V) V x t := by rfl
/-- Long-wave field `L(x, t)` for `\eqref{eq15}`. -/
noncomputable def rational2L (α β V x t : ℝ) : ℝ := travellingL (rational2LProfile α β V) V x t
/-- Unfolding identity for `rational2L`. -/
theorem rational2L_def (α β V : ℝ) :
    rational2L α β V = travellingL (rational2LProfile α β V) V := by rfl
/-- Pointwise evaluation of `rational2L`. -/
@[simp, grind =] theorem rational2L_apply (α β V x t : ℝ) : rational2L α β V x t =
    -(2 * (α * V - β)) / (α ^ 2 + (α * V - β) ^ 2 * (x - V * t) ^ 2) := by
  rw [rational2L, travellingL_apply, rational2LProfile_apply]
private noncomputable def rational2SDeriv (α β V z : ℝ) : ℝ :=
  -((α * V - β) ^ 2 * z / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2)) *
    √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
private noncomputable def rational2PhiDeriv (α β V z : ℝ) : ℝ :=
  V / 2 + α * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2)
private lemma hasDerivAt_rational2SProfile {α β V : ℝ} (hα : α ≠ 0) (hpos : 0 < V * (α * V - β))
    (z : ℝ) : HasDerivAt (rational2SProfile α β V) (rational2SDeriv α β V z) z :=
  ((hasDerivAt_sqrt_div_quad hpos (sq_pos_of_ne_zero hα) (sq_nonneg _) z).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [rational2SProfile_apply])).congr_deriv rfl
private lemma hasDerivAt_rational2SDeriv {α β V : ℝ} (hα : α ≠ 0) (hpos : 0 < V * (α * V - β))
    (z : ℝ) : HasDerivAt (rational2SDeriv α β V)
      (-((α * V - β) ^ 2 * (α ^ 2 - 2 * (α * V - β) ^ 2 * z ^ 2) /
          (α ^ 2 + (α * V - β) ^ 2 * z ^ 2) ^ 2) *
        √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2))) z := by
  have hD : α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0 := by positivity
  refine ((((by simpa using (hasDerivAt_id z).const_mul (-((α * V - β) ^ 2)) :
    HasDerivAt (fun ζ ↦ -((α * V - β) ^ 2 * ζ)) (-((α * V - β) ^ 2)) z).div
      (hasDerivAt_quad_denom (α ^ 2) ((α * V - β) ^ 2) z) hD).mul
    (hasDerivAt_rational2SProfile hα hpos z)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.mul_apply, Pi.div_apply, rational2SDeriv]
      rw [rational2SProfile_apply]; ring)).congr_deriv ?_
  dsimp only [Pi.div_apply, rational2SDeriv]; rw [rational2SProfile_apply]; field_simp [hD]; ring
private lemma hasDerivAt_rational2Phi {α β V φ₀ : ℝ} (hα : α ≠ 0) (z : ℝ) :
    HasDerivAt (rational2Phi α β V φ₀) (rational2PhiDeriv α β V z) z :=
  ((((hasDerivAt_id z).const_mul (V / 2)).add
    (hasDerivAt_arctan_lin_div (c := α * V - β) hα z)).add_const φ₀ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [rational2Phi_apply]))
    |>.congr_deriv (by rw [rational2PhiDeriv]; ring_nf)
private lemma hasDerivAt_rational2PhiDeriv {α β V : ℝ} (hα : α ≠ 0) (z : ℝ) :
    HasDerivAt (rational2PhiDeriv α β V)
      (-(2 * α * (α * V - β) ^ 3 * z / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2) ^ 2)) z :=
  ((hasDerivAt_const_add_div_quad (C := V / 2) (A := α * (α * V - β))
    (by positivity : α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [rational2PhiDeriv])).congr_deriv (by ring)
/-- Global YON classical solution theorem for `\eqref{eq15}` with repaired `ω = -V² / 4`. -/
theorem isYONSolve_rational2 {α β V φ₀ : ℝ}
    (hα : α ≠ 0) (hV : V ≠ 0) (hpos : 0 < V * (α * V - β)) :
    IsYONSolve α β (rational2SField α β V φ₀) (rational2L α β V) := by
  rw [isYONSolve_iff]; intro x t; set z := x - V * t
  have hD : α ^ 2 + (α * V - β) ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hR : ∀ ζ, √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * ζ ^ 2)) ^ 2 =
      V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * ζ ^ 2) := fun _ ↦
    Real.sq_sqrt (div_pos hpos (by positivity)).le
  rw [rational2SField_def, rational2L_def, isYONSolveAt_travelling_iff (c₁ := 0) hV
    (Eventually.of_forall (hasDerivAt_rational2SProfile hα hpos))
    (hasDerivAt_rational2SDeriv hα hpos z) (Eventually.of_forall (hasDerivAt_rational2Phi hα))
    (hasDerivAt_rational2PhiDeriv hα z) (Eventually.of_forall fun ζ ↦ by
      rw [rational2LProfile_apply, rational2SProfile_apply, hR]; field_simp [hα, hV]; ring)]
  simp only [yonTravelEq1_apply, yonTravelEq2_apply, rational2Omega_apply,
    rational2SProfile_apply, rational2SDeriv, rational2PhiDeriv]
  set R := √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * z ^ 2))
  exact ⟨by rw [hR]; field_simp [hV, hD]; ring,
    by rw [show R ^ 3 = R * R ^ 2 by ring, show R ^ 5 = R * (R ^ 2) ^ 2 by ring, hR]
       field_simp [hV, hD]; ring⟩
/-- Global Newell (`σ = 1`) solution for `\eqref{eq15}` at `α = 1`, `β = 0`. -/
theorem isNewellSolve_rational2 {V φ₀ : ℝ} (hV : V ≠ 0) :
    IsNewellSolve 1 (rational2SField 1 0 V φ₀) (rational2L 1 0 V) :=
  isNewellSolve_iff.mpr fun x t ↦ isNewellSolveAt_one_iff_isYONSolveAt.mpr
    (isYONSolve_iff.mp (isYONSolve_rational2 one_ne_zero hV
      (by simpa [sub_zero, ← pow_two] using sq_pos_of_ne_zero hV)) x t)
/-- Peak amplitudes at `z = 0` and zero-background decay as `z → ±∞` for `rational2`
(`YON_fluids_arXiv.tex:844`). -/
theorem rational2_peak_and_asymptotics {α β V φ₀ : ℝ} (hpos : 0 < V * (α * V - β)) :
    (∀ t : ℝ, ‖rational2SField α β V φ₀ (V * t) t‖ = √(V * (α * V - β) / α ^ 2)) ∧
      (∀ t : ℝ, rational2L α β V (V * t) t = -(2 * (α * V - β)) / α ^ 2) ∧
      Tendsto (fun z ↦ ‖rational2SField α β V φ₀ z 0‖) atTop (𝓝 0) ∧
      Tendsto (fun z ↦ ‖rational2SField α β V φ₀ z 0‖) atBot (𝓝 0) ∧
      Tendsto (rational2LProfile α β V) atTop (𝓝 0) ∧
      Tendsto (rational2LProfile α β V) atBot (𝓝 0) := by
  have hQ : ∀ {F}, Tendsto (fun z : ℝ ↦ z ^ 2) F atTop →
      Tendsto (fun z ↦ α ^ 2 + (α * V - β) ^ 2 * z ^ 2) F atTop := fun hF ↦
    tendsto_atTop_add_const_left _ (α ^ 2)
      (hF.const_mul_atTop (sq_pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')))
  have hdT := hQ (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)); have hdB := hQ tendsto_sq_atBot
  have hn : ∀ x t : ℝ, ‖rational2SField α β V φ₀ x t‖ =
      √(V * (α * V - β) / (α ^ 2 + (α * V - β) ^ 2 * (x - V * t) ^ 2)) := fun x t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), rational2SField_apply, norm_travellingS_sq,
      rational2SProfile_apply, Real.sq_sqrt (div_nonneg hpos.le (by positivity))]
  have hS : ∀ {F}, Tendsto (fun z ↦ α ^ 2 + (α * V - β) ^ 2 * z ^ 2) F atTop →
      Tendsto (fun z ↦ ‖rational2SField α β V φ₀ z 0‖) F (𝓝 0) := fun hF ↦ by
    simp_rw [hn _ 0, mul_zero, sub_zero]
    simpa [Real.sqrt_zero] using (tendsto_const_nhds.div_atTop hF).sqrt
  exact ⟨fun t ↦ by rw [hn, sub_self]; simp, fun t ↦ by rw [rational2L_apply, sub_self]; simp,
    hS hdT, hS hdB, tendsto_const_nhds.div_atTop hdT, tendsto_const_nhds.div_atTop hdB⟩

end Papers.arxiv_2207_02499
