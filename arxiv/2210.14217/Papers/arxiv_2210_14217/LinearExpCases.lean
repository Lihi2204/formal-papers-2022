module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217 (v1),
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear and Exponential Chemotaxis Cases

Formalization with standard Lean axioms of Sections 2.3.1 (`sec:linear_chemo`) and 2.3.3
(`arXiv:2210.14217v1`, `template_v1.2.tex`):
1. Linear & oscillatory chemotaxis (`α(t, x) = (a x + b) g(t)`): `calT`, `linCharF`/`G`/`Front`
   and bridge to `Characteristics.lean`, `linConstDensity`/`linConstOuterSol` (`O(u₀²)` and
   `IsOuterHyperbolicSol`), and `cos(ω t)` (`oscCharF`/`G`/`Front`, `eq:edo_osc_prev`).
2. Exponential chemotaxis (`α(t, x) = (a exp(-λ x) + b exp(λ x)) g(t)`): `expCharF`/`G`/`Front`,
   arctangent integral, open-domain ODE & inverses, and `b = 0` specialization (`expPartF`/`G`/
   `Front`, `expPartSmallU0Profile`, small-`u₀` asymptotics, denominator positivity for `x ≥ x*`).

Erratum (Sec. 2.3.3, preceding `eq:FG_exp`): the rightmost expression writes
`\sqrt{ab}\mathcal{T}(\tau)` where `\sqrt{ab}\lambda\mathcal{T}(\tau)` is needed to match
`\sqrt{ab}\lambda ∫₀^τ g(η) dη` and `eq:FG_exp`/`eq:xstar_exp`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

/-! ### 1. Linear chemotaxis (Section 2.3.1, `sec:linear_chemo`) -/

section LinearChemotaxis

/-- Temporal integral `T(t) = ∫₀ᵗ g(η) dη` used throughout Sections 2.3.1–2.3.3. -/
noncomputable def calT (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ η in (0 : ℝ)..t, g η
theorem calT_def (g : ℝ → ℝ) : calT g = fun t ↦ ∫ η in (0 : ℝ)..t, g η := by rfl
@[simp, grind =] theorem calT_apply (g : ℝ → ℝ) (t : ℝ) :
    calT g t = ∫ η in (0 : ℝ)..t, g η := by rfl

theorem calT_zero (g : ℝ → ℝ) : calT g 0 = 0 := by simp
theorem calT_const_one (t : ℝ) : calT (fun _ ↦ 1) t = t := by simp
theorem calT_neg (g : ℝ → ℝ) (t : ℝ) : calT (fun η ↦ -g η) t = -calT g t := by
  simp [calT_apply, intervalIntegral.integral_neg]

theorem calT_eq_neg_of_even {g : ℝ → ℝ} (hg : Function.Even g) (t : ℝ) :
    calT g (-t) = -calT g t := by
  have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := t)
  rw [neg_zero, intervalIntegral.integral_congr fun η _ ↦ hg η] at hcomp
  rw [calT_apply, calT_apply, intervalIntegral.integral_symm (-t) 0]; linarith

theorem hasDerivAt_calT_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (calT g) (g t) t := by
  simpa only [calT_def] using (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Characteristic map `F(t; s)` (`eq:FG_lin`) for `α(t, x) = (a x + b) g(t)`. -/
noncomputable def linCharF (a b : ℝ) (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  ((a * s + b) * Real.exp (a * calT g t) - b) / a
theorem linCharF_def (a b : ℝ) (g : ℝ → ℝ) :
    linCharF a b g = fun t s ↦ ((a * s + b) * Real.exp (a * calT g t) - b) / a := by rfl
@[simp, grind =] theorem linCharF_apply (a b : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    linCharF a b g t s = ((a * s + b) * Real.exp (a * calT g t) - b) / a := by rfl

/-- Characteristic inverse `G(t; x)` (`eq:FG_lin`) for `α(t, x) = (a x + b) g(t)`. -/
noncomputable def linCharG (a b : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ((a * x + b) * Real.exp (-a * calT g t) - b) / a
theorem linCharG_def (a b : ℝ) (g : ℝ → ℝ) :
    linCharG a b g = fun t x ↦ ((a * x + b) * Real.exp (-a * calT g t) - b) / a := by rfl
@[simp, grind =] theorem linCharG_apply (a b : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    linCharG a b g t x = ((a * x + b) * Real.exp (-a * calT g t) - b) / a := by rfl

/-- Transition wavefront `x*(t)` (`eq:xstar_lin`) for `α(t, x) = (a x + b) g(t)`. -/
noncomputable def linCharFront (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  b / a * (Real.exp (a * calT g t) - 1)
theorem linCharFront_def (a b : ℝ) (g : ℝ → ℝ) :
    linCharFront a b g = fun t ↦ b / a * (Real.exp (a * calT g t) - 1) := by rfl
@[simp, grind =] theorem linCharFront_apply (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    linCharFront a b g t = b / a * (Real.exp (a * calT g t) - 1) := by rfl

theorem linCharFront_eq_linCharF_zero (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    linCharFront a b g t = linCharF a b g t 0 := by
  simp only [linCharFront_apply, linCharF_apply, mul_zero, zero_add]; ring

private lemma hasDerivAt_aff (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
  simpa using ((hasDerivAt_id' x).const_mul a).add_const b

private lemma linear_pos_on_uIcc {a b s x : ℝ} (hs : 0 < a * s + b) (hx : 0 < a * x + b) :
    ∀ z ∈ uIcc s x, 0 < a * z + b := fun z ⟨hmin, hmax⟩ ↦ by
  rcases le_total s x with h | h <;> rcases le_or_gt 0 a with ha | ha <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] at hmin hmax <;> nlinarith

private lemma integral_inv_linear_of_pos {a b s x : ℝ} (ha : a ≠ 0) (hs : 0 < a * s + b)
    (hx : 0 < a * x + b) :
    ∫ z in s..x, (a * z + b)⁻¹ = (1 / a) * Real.log ((a * x + b) / (a * s + b)) := by
  have hu := linear_pos_on_uIcc hs hx
  have hcont : ContinuousOn (fun z ↦ (a * z + b)⁻¹) (uIcc s x) :=
    (continuous_const.mul continuous_id |>.add continuous_const).continuousOn.inv₀
      fun z hz ↦ (hu z hz).ne'
  have hder : ∀ z ∈ uIcc s x,
      HasDerivAt (fun w ↦ (1 / a) * Real.log (a * w + b)) (a * z + b)⁻¹ z := fun z hz ↦
    (((hasDerivAt_aff a b z).log (hu z hz).ne').const_mul (1 / a)).congr_deriv
      (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable,
    ← mul_sub, ← Real.log_div hx.ne' hs.ne']

/-- Separable characteristic integral for `f(z) = a z + b` when `a * s + b` and `a * x + b`
have the same nonzero sign. -/
theorem integral_inv_linear_eq {a b s x : ℝ} (ha : a ≠ 0)
    (hsign : 0 < (a * s + b) / (a * x + b)) :
    ∫ z in s..x, (a * z + b)⁻¹ = (1 / a) * Real.log ((a * x + b) / (a * s + b)) := by
  rcases div_pos_iff.mp hsign with ⟨hs, hx⟩ | ⟨hs, hx⟩
  · exact integral_inv_linear_of_pos ha hs hx
  · have h := integral_inv_linear_of_pos (neg_ne_zero.mpr ha) (by linarith : 0 < (-a) * s + (-b))
      (by linarith : 0 < (-a) * x + (-b))
    have hneg (z : ℝ) : (-a) * z + (-b) = -(a * z + b) := by ring
    have hcongr : (fun z ↦ ((-a) * z + (-b))⁻¹) = fun z ↦ -(a * z + b)⁻¹ := by
      ext z; rw [hneg z, inv_neg]
    rw [hcongr, intervalIntegral.integral_neg, hneg x, hneg s, neg_div_neg_eq] at h
    linarith [show -(1 / (-a)) = 1 / a by rw [div_neg, neg_neg]]

private lemma integral_mul_exp_tail_eq {a b : ℝ} (ha : a ≠ 0) {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (uIcc 0 t)) :
    ∫ η in (0 : ℝ)..t, (b * g η) * Real.exp (∫ ξ in η..t, a * g ξ) =
      b / a * (Real.exp (a * calT g t) - 1) := by
  let g' : ℝ → ℝ := fun η ↦ g (projIcc (min 0 t) (max 0 t) min_le_max η)
  have hg' : Continuous g' :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hg'_eq : ∀ η ∈ uIcc 0 t, g' η = g η := fun η hη ↦ by
    dsimp only [g']; simp [projIcc_of_mem min_le_max hη]
  have hT_cont : Continuous (calT g') :=
    intervalIntegral.continuous_primitive (fun x y ↦ hg'.intervalIntegrable x y) 0
  have hT_eq : ∀ η ∈ uIcc 0 t, ∫ ξ in η..t, a * g ξ = a * (calT g' t - calT g' η) :=
    fun η hη ↦ by
      have hsub := (convex_uIcc 0 t).ordConnected.uIcc_subset hη right_mem_uIcc
      have hcongr1 : ∫ ξ in η..t, a * g ξ = ∫ ξ in η..t, a * g' ξ :=
        intervalIntegral.integral_congr fun ξ hξ ↦ by rw [hg'_eq ξ (hsub hξ)]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg'.intervalIntegrable (μ := volume) 0 η) (hg'.intervalIntegrable (μ := volume) η t)
      rw [hcongr1, intervalIntegral.integral_const_mul,
        show ∫ ξ in η..t, g' ξ = calT g' t - calT g' η by simp only [calT_apply]; linarith]
  have hder : ∀ η ∈ uIcc 0 t,
      HasDerivAt (fun τ ↦ -(b / a) * Real.exp (a * (calT g' t - calT g' τ)))
        ((b * g' η) * Real.exp (a * (calT g' t - calT g' η))) η := fun η _ ↦ by
    have hT' : HasDerivAt (fun τ ↦ a * (calT g' t - calT g' τ)) (-a * g' η) η :=
      (((hasDerivAt_calT_of_continuous hg' η).const_sub (calT g' t)).const_mul a).congr_deriv
        (by ring)
    exact ((hT'.exp).const_mul (-(b / a))).congr_deriv (by field_simp [ha])
  have hint : IntervalIntegrable
      (fun η ↦ (b * g' η) * Real.exp (a * (calT g' t - calT g' η))) volume 0 t :=
    ((continuous_const.mul hg').mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub hT_cont)))).intervalIntegrable 0 t
  have hcongr : ∫ η in (0 : ℝ)..t, (b * g η) * Real.exp (∫ ξ in η..t, a * g ξ) =
      ∫ η in (0 : ℝ)..t, (b * g' η) * Real.exp (a * (calT g' t - calT g' η)) :=
    intervalIntegral.integral_congr fun η hη ↦ by rw [hg'_eq η hη, hT_eq η hη]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint,
    show calT g' t = calT g t from intervalIntegral.integral_congr fun ξ hξ ↦ hg'_eq ξ hξ]
  simp only [calT_zero, sub_zero, sub_self, mul_zero, Real.exp_zero, mul_one]; ring

/-- Bridge from `linCharF` to `linearCharMap` when `a ≠ 0` and `g` is continuous on `[0, t]`. -/
theorem linCharF_eq_linearCharMap {a : ℝ} (ha : a ≠ 0) (b : ℝ) {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (uIcc 0 t)) (s : ℝ) :
    linCharF a b g t s = linearCharMap (fun η ↦ a * g η) (fun η ↦ b * g η) t s := by
  rw [linearCharMap_apply, intervalIntegral.integral_const_mul,
    integral_mul_exp_tail_eq ha hg, linCharF_apply]
  simp only [calT_apply]; field_simp [ha]; ring

/-- Exact left inverse identity `G(t; F(t; s)) = s` for `linCharF` and `linCharG`. -/
theorem linCharG_linCharF {a : ℝ} (ha : a ≠ 0) (b : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    linCharG a b g t (linCharF a b g t s) = s := by
  simp only [linCharG_apply, linCharF_apply]
  rw [mul_div_cancel₀ _ ha, sub_add_cancel, mul_assoc, ← Real.exp_add,
    show a * calT g t + -a * calT g t = 0 by ring, Real.exp_zero, mul_one,
    add_sub_cancel_right, mul_div_cancel_left₀ _ ha]

/-- Exact right inverse identity `F(t; G(t; x)) = x` for `linCharF` and `linCharG`. -/
theorem linCharF_linCharG {a : ℝ} (ha : a ≠ 0) (b : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    linCharF a b g t (linCharG a b g t x) = x := by
  simp only [linCharF_apply, linCharG_apply]
  rw [mul_div_cancel₀ _ ha, sub_add_cancel, mul_assoc, ← Real.exp_add,
    show -a * calT g t + a * calT g t = 0 by ring, Real.exp_zero, mul_one,
    add_sub_cancel_right, mul_div_cancel_left₀ _ ha]

/-- Bridge from `linCharG` to `linearCharInv` when `a ≠ 0` and `g` is continuous on `[0, t]`. -/
theorem linCharG_eq_linearCharInv {a : ℝ} (ha : a ≠ 0) (b : ℝ) {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (uIcc 0 t)) (x : ℝ) :
    linCharG a b g t x = linearCharInv (fun η ↦ a * g η) (fun η ↦ b * g η) t x := by
  conv_rhs => rw [← linCharF_linCharG ha b g t x, linCharF_eq_linearCharMap ha b hg]
  exact (linearCharInv_linearCharMap _ _ _ _).symm

/-- Bridge from `linCharFront` to `linearCharFront` (`a ≠ 0`, `g` continuous on `[0, t]`). -/
theorem linCharFront_eq_linearCharFront {a : ℝ} (ha : a ≠ 0) (b : ℝ) {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (uIcc 0 t)) :
    linCharFront a b g t = linearCharFront (fun η ↦ a * g η) (fun η ↦ b * g η) t := by
  rw [linCharFront_eq_linCharF_zero, linCharF_eq_linearCharMap ha b hg, linearCharFront_apply]

private lemma mul_add_linCharF {a : ℝ} (ha : a ≠ 0) (b : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    a * linCharF a b g t s + b = (a * s + b) * Real.exp (a * calT g t) := by
  simp only [linCharF_apply]; rw [mul_div_cancel₀ _ ha, sub_add_cancel]

/-- `linCharF` solves the separable characteristic implicit relation `separableCharCond`. -/
theorem separableCharCond_linCharF {a b : ℝ} (ha : a ≠ 0) {s : ℝ} (hs : a * s + b ≠ 0)
    (g : ℝ → ℝ) (t : ℝ) :
    separableCharCond (fun z ↦ a * z + b) g s (linCharF a b g t s) t := by
  rw [separableCharCond_iff]
  have hFx := mul_add_linCharF ha b g t s
  have hsign : 0 < (a * s + b) / (a * linCharF a b g t s + b) := by
    rw [hFx, div_mul_eq_div_div, div_self hs, one_div]; exact inv_pos.mpr (Real.exp_pos _)
  rw [integral_inv_linear_eq ha hsign, hFx, mul_div_cancel_left₀ _ hs, Real.log_exp]
  simp only [calT_apply]; field_simp [ha]

/-- Time derivative of `linCharF`: `d/dt F(t; s) = (a F(t; s) + b) g(t)`. -/
theorem hasDerivAt_linCharF {a : ℝ} (ha : a ≠ 0) (b : ℝ) {g : ℝ → ℝ} {t : ℝ}
    (hT : HasDerivAt (calT g) (g t) t) (s : ℝ) :
    HasDerivAt (fun τ ↦ linCharF a b g τ s) ((a * linCharF a b g t s + b) * g t) t := by
  refine (((((hT.const_mul a).exp).const_mul (a * s + b)).sub_const b).div_const a).congr_deriv ?_
  rw [mul_add_linCharF ha b g t s]; field_simp [ha]

theorem linCharG_pos_iff_linCharFront_lt {a : ℝ} (ha : a ≠ 0) (b : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    0 < linCharG a b g t x ↔ linCharFront a b g t < x := by
  have hG_eq : linCharG a b g t x = (x - linCharFront a b g t) * Real.exp (-a * calT g t) := by
    have hE : Real.exp (-a * calT g t) * Real.exp (a * calT g t) = 1 := by
      rw [← Real.exp_add, show -a * calT g t + a * calT g t = 0 by ring, Real.exp_zero]
    simp only [linCharG_apply, linCharFront_apply]; rw [neg_mul] at hE ⊢
    field_simp [ha]; linear_combination b * hE
  rw [hG_eq, mul_pos_iff_of_pos_right (Real.exp_pos _), sub_pos]

theorem linCharG_eq_linCharF_neg_of_even (a b : ℝ) {g : ℝ → ℝ} (hg : Function.Even g)
    (t x : ℝ) : linCharG a b g t x = linCharF a b g (-t) x := by
  simp only [linCharG_apply, linCharF_apply, calT_eq_neg_of_even hg t, mul_neg, neg_mul]

/-- Exact constant-gradient (`g ≡ 1`, `β ≡ 1`) outer cell density profile (L385). -/
noncomputable def linConstDensity (a u₀ t : ℝ) : ℝ :=
  u₀ * (a - 1) * Real.exp (-(a - 1) * t) / (a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t)))
theorem linConstDensity_def (a u₀ : ℝ) :
    linConstDensity a u₀ = fun t ↦ u₀ * (a - 1) * Real.exp (-(a - 1) * t) /
      (a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t))) := by rfl
@[simp, grind =] theorem linConstDensity_apply (a u₀ t : ℝ) :
    linConstDensity a u₀ t = u₀ * (a - 1) * Real.exp (-(a - 1) * t) /
      (a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t))) := by rfl

/-- Full piecewise outer density profile for `α(t, x) = a x + b`, `β ≡ 1`, `u₀(s) ≡ u₀`:
`linConstDensity a u₀ t` ahead of the wavefront `x > x*(t)` and `0` behind it (L385). -/
noncomputable def linConstOuterSol (a b u₀ t x : ℝ) : ℝ :=
  if linCharFront a b (fun _ ↦ 1) t < x then linConstDensity a u₀ t else 0
theorem linConstOuterSol_def (a b u₀ : ℝ) :
    linConstOuterSol a b u₀ = fun t x ↦
      if linCharFront a b (fun _ ↦ 1) t < x then linConstDensity a u₀ t else 0 := by rfl
@[simp, grind =] theorem linConstOuterSol_apply (a b u₀ t x : ℝ) :
    linConstOuterSol a b u₀ t x =
      if linCharFront a b (fun _ ↦ 1) t < x then linConstDensity a u₀ t else 0 := by rfl

private lemma integral_exp_neg_const {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ∫ η in (0 : ℝ)..t, Real.exp (-c * η) = (1 - Real.exp (-c * t)) / c := by
  have hder : ∀ η ∈ uIcc 0 t,
      HasDerivAt (fun τ ↦ -Real.exp (-c * τ) / c) (Real.exp (-c * η)) η := fun η _ ↦
    ((((hasDerivAt_id' η).const_mul (-c)).exp.neg).div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma integral_const_one_sub (a η : ℝ) :
    ∫ _ in (0 : ℝ)..η, (1 - a : ℝ) = -(a - 1) * η := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- When `a ≠ 1`, `linConstDensity a u₀ t` equals
`charDensitySol u₀ (fun _ ↦ 1 - a) (fun _ ↦ 1) t`. -/
theorem linConstDensity_eq_charDensitySol {a : ℝ} (ha : a ≠ 1) (u₀ t : ℝ) :
    linConstDensity a u₀ t = charDensitySol u₀ (fun _ ↦ 1 - a) (fun _ ↦ 1) t := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  simp_rw [charDensitySol_apply, one_mul, integral_const_one_sub a]
  rw [integral_exp_neg_const ha1 t, linConstDensity_apply]; field_simp [ha1]

/-- Small-`u₀` asymptotic expansion `u = u₀ exp(-(a - 1) t) + O(u₀²)` (L385). -/
theorem linConstDensity_small_u0_isBigO {a : ℝ} (ha : a ≠ 1) (t : ℝ) :
    (fun u₀ : ℝ ↦ linConstDensity a u₀ t - u₀ * Real.exp (-(a - 1) * t))
      =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦ linConstDensity a u₀ t - u₀ * Real.exp (-(a - 1) * t))
      =O[𝓝[>] (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  let E : ℝ := Real.exp (-(a - 1) * t); let K : ℝ := 1 - E; let C : ℝ := (2 / |a - 1|) * |E * K|
  have hlim : Tendsto (fun u₀ : ℝ ↦ |u₀ * K|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul
      (tendsto_const_nhds (x := K))).abs
  have hO : (fun u₀ : ℝ ↦ linConstDensity a u₀ t - u₀ * E)
      =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hlim (Iic_mem_nhds (half_pos (abs_pos.mpr ha1)))] with u₀ hu₀
    have hu₀' : |u₀ * K| ≤ |a - 1| / 2 := hu₀
    have hden_lb : |a - 1| / 2 ≤ |a - 1 + u₀ * K| := by
      have htri := abs_sub_abs_le_abs_sub (a - 1) (-(u₀ * K))
      rw [sub_neg_eq_add, abs_neg] at htri; linarith
    have hden_ne : a - 1 + u₀ * K ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr ha1)) hden_lb)
    have hdiff : linConstDensity a u₀ t - u₀ * E = -(E * K * u₀ ^ 2) / (a - 1 + u₀ * K) := by
      rw [linConstDensity_apply]
      change u₀ * (a - 1) * E / (a - 1 + u₀ * K) - u₀ * E = -(E * K * u₀ ^ 2) / (a - 1 + u₀ * K)
      field_simp [hden_ne]; dsimp only [K]; ring
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_mul, abs_pow, sq_abs,
      Real.norm_eq_abs, abs_pow, sq_abs]
    calc |E * K| * u₀ ^ 2 / |a - 1 + u₀ * K| ≤ |E * K| * u₀ ^ 2 / (|a - 1| / 2) := by gcongr
      _ = C * u₀ ^ 2 := by simp only [C]; ring
  exact ⟨hO, hO.mono nhdsWithin_le_nhds⟩

theorem hasDerivAt_linConstDensity {a : ℝ} (ha : a ≠ 1) {u₀ t : ℝ}
    (hden : a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t)) ≠ 0) :
    HasDerivAt (linConstDensity a u₀)
      (linConstDensity a u₀ t * ((1 - a) - linConstDensity a u₀ t)) t := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hcd : 1 + u₀ * ∫ η in (0 : ℝ)..t, (1 : ℝ) * Real.exp (∫ ξ in (0 : ℝ)..η, (1 - a : ℝ)) ≠
      0 := by
    simp_rw [one_mul, integral_const_one_sub a]
    rw [integral_exp_neg_const ha1 t]
    intro h0; apply hden
    calc a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t))
        = (a - 1) * (1 + u₀ * ((1 - Real.exp (-(a - 1) * t)) / (a - 1))) := by
          field_simp [ha1]
      _ = 0 := by rw [h0, mul_zero]
  have hd := hasDerivAt_charDensitySol isOpen_univ (convex_univ).ordConnected (mem_univ 0)
    continuousOn_const continuousOn_const (mem_univ t) hcd
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    linConstDensity_eq_charDensitySol ha u₀ τ)).congr_deriv ?_
  rw [linConstDensity_eq_charDensitySol ha u₀ t]; ring

private lemma continuous_linCharFront_const_one (a b : ℝ) :
    Continuous fun τ ↦ linCharFront a b (fun _ ↦ 1) τ := by
  simp only [linCharFront_def, calT_const_one]
  exact continuous_const.mul ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).sub continuous_const)

private lemma isOuterHyperbolicSol_aff_of_eventuallyEq {a b : ℝ} {I Ω : Set ℝ} {f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hdt : ∀ t ∈ I, HasDerivAt f (f t * ((1 - a) - f t)) t)
    (heq : ∀ t ∈ I, ∀ x ∈ Ω, (∀ᶠ τ in 𝓝 t, u τ x = f τ) ∧ (∀ᶠ y in 𝓝 x, u t y = f t) ∧
      u t x = f t) :
    IsOuterHyperbolicSol (fun _ x ↦ a * x + b) (fun _ _ ↦ 1) I Ω u := by
  rw [isOuterHyperbolicSol_iff_expanded (fun _ _ x _ ↦ (hasDerivAt_aff a b x).differentiableAt)]
  intro t ht x hx
  rcases heq t ht x hx with ⟨h_t, h_x, h_tx⟩
  have dt := (hdt t ht).congr_of_eventuallyEq h_t
  have dx := (hasDerivAt_const x (f t)).congr_of_eventuallyEq h_x
  refine ⟨dt.differentiableAt, dx.differentiableAt, ?_⟩
  rw [dt.deriv, dx.deriv, (hasDerivAt_aff a b x).deriv, h_tx]; ring

/-- `linConstDensity` solves `IsOuterHyperbolicSol` for `α(t, x) = a x + b`, `β ≡ 1`. -/
theorem isOuterHyperbolicSol_linConstDensity {a : ℝ} (ha : a ≠ 1) (b u₀ : ℝ) {I Ω : Set ℝ}
    (hden : ∀ t ∈ I, a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t)) ≠ 0) :
    IsOuterHyperbolicSol (fun _ x ↦ a * x + b) (fun _ _ ↦ 1) I Ω
      (fun t _ ↦ linConstDensity a u₀ t) :=
  isOuterHyperbolicSol_aff_of_eventuallyEq
    (fun t ht ↦ hasDerivAt_linConstDensity ha (hden t ht))
    fun _ _ _ _ ↦ ⟨Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ rfl, rfl⟩

/-- Ahead of the wavefront `x > x*(t)`, the piecewise profile `linConstOuterSol` solves
`IsOuterHyperbolicSol` for `α(t, x) = a x + b`, `β ≡ 1` (L385). -/
theorem isOuterHyperbolicSol_linConstOuterSol_right {a : ℝ} (ha : a ≠ 1) (b u₀ : ℝ)
    {I Ω : Set ℝ} (hfront : ∀ t ∈ I, ∀ x ∈ Ω, linCharFront a b (fun _ ↦ 1) t < x)
    (hden : ∀ t ∈ I, a - 1 + u₀ * (1 - Real.exp (-(a - 1) * t)) ≠ 0) :
    IsOuterHyperbolicSol (fun _ x ↦ a * x + b) (fun _ _ ↦ 1) I Ω
      (linConstOuterSol a b u₀) := by
  refine isOuterHyperbolicSol_aff_of_eventuallyEq
    (fun t ht ↦ hasDerivAt_linConstDensity ha (hden t ht)) fun t ht x hx ↦ ?_
  have hlt := hfront t ht x hx
  refine ⟨Filter.Eventually.mono
      ((continuous_linCharFront_const_one a b).continuousAt.eventually_lt
        tendsto_const_nhds hlt) fun _ hτ ↦
          (linConstOuterSol_apply ..).trans (ite_eq_left_iff.mpr fun h ↦ absurd hτ h),
    Filter.Eventually.mono (Ioi_mem_nhds hlt) fun _ hy ↦
      (linConstOuterSol_apply ..).trans (ite_eq_left_iff.mpr fun h ↦ absurd hy h),
    (linConstOuterSol_apply ..).trans (ite_eq_left_iff.mpr fun h ↦ absurd hlt h)⟩

/-- Behind the wavefront `x < x*(t)`, `linConstOuterSol` vanishes and trivially solves
`IsOuterHyperbolicSol` for `α(t, x) = a x + b`, `β ≡ 1` (L385). -/
theorem isOuterHyperbolicSol_linConstOuterSol_left (a b u₀ : ℝ) {I Ω : Set ℝ}
    (hfront : ∀ t ∈ I, ∀ x ∈ Ω, x < linCharFront a b (fun _ ↦ 1) t) :
    IsOuterHyperbolicSol (fun _ x ↦ a * x + b) (fun _ _ ↦ 1) I Ω
      (linConstOuterSol a b u₀) := by
  refine isOuterHyperbolicSol_aff_of_eventuallyEq (f := fun _ ↦ 0)
    (fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ)) fun t ht x hx ↦ ?_
  have hlt := hfront t ht x hx
  refine ⟨Filter.Eventually.mono (tendsto_const_nhds.eventually_lt
      (continuous_linCharFront_const_one a b).continuousAt hlt) fun _ hτ ↦
        (linConstOuterSol_apply ..).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hτ.asymm),
    Filter.Eventually.mono (Iio_mem_nhds hlt) fun _ hy ↦
      (linConstOuterSol_apply ..).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hy.asymm),
    (linConstOuterSol_apply ..).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hlt.asymm)⟩

/-- Exact integral `calT (fun η ↦ Real.cos (ω * η)) t = Real.sin (ω * t) / ω` (`ω ≠ 0`). -/
theorem calT_cos {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    calT (fun η ↦ Real.cos (ω * η)) t = Real.sin (ω * t) / ω := by
  have hder : ∀ η ∈ uIcc 0 t,
      HasDerivAt (fun τ ↦ Real.sin (ω * τ) / ω) (Real.cos (ω * η)) η := fun η _ ↦
    (((Real.hasDerivAt_sin (ω * η)).comp η
      (by simpa using (hasDerivAt_id' η).const_mul ω)).div_const ω).congr_deriv
      (by field_simp [hω])
  rw [calT_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]

/-- Oscillatory characteristic map `F(t; s)` (`eq:FG_osc`) for `g(t) = cos(ω t)`. -/
noncomputable def oscCharF (a b ω t s : ℝ) : ℝ :=
  ((a * s + b) * Real.exp (a / ω * Real.sin (ω * t)) - b) / a
theorem oscCharF_def (a b ω : ℝ) :
    oscCharF a b ω = fun t s ↦ ((a * s + b) * Real.exp (a / ω * Real.sin (ω * t)) - b) / a := by
  rfl
@[simp, grind =] theorem oscCharF_apply (a b ω t s : ℝ) :
    oscCharF a b ω t s = ((a * s + b) * Real.exp (a / ω * Real.sin (ω * t)) - b) / a := by rfl

/-- Oscillatory characteristic inverse `G(t; x)` (`eq:FG_osc`) for `g(t) = cos(ω t)`. -/
noncomputable def oscCharG (a b ω t x : ℝ) : ℝ :=
  ((a * x + b) * Real.exp (-a / ω * Real.sin (ω * t)) - b) / a
theorem oscCharG_def (a b ω : ℝ) :
    oscCharG a b ω = fun t x ↦
      ((a * x + b) * Real.exp (-a / ω * Real.sin (ω * t)) - b) / a := by rfl
@[simp, grind =] theorem oscCharG_apply (a b ω t x : ℝ) :
    oscCharG a b ω t x = ((a * x + b) * Real.exp (-a / ω * Real.sin (ω * t)) - b) / a := by rfl

/-- Oscillatory transition wavefront `x*(t)` (`eq:xstar_osc`) for `g(t) = cos(ω t)`. -/
noncomputable def oscCharFront (a b ω t : ℝ) : ℝ :=
  b / a * (Real.exp (a / ω * Real.sin (ω * t)) - 1)
theorem oscCharFront_def (a b ω : ℝ) :
    oscCharFront a b ω = fun t ↦ b / a * (Real.exp (a / ω * Real.sin (ω * t)) - 1) := by rfl
@[simp, grind =] theorem oscCharFront_apply (a b ω t : ℝ) :
    oscCharFront a b ω t = b / a * (Real.exp (a / ω * Real.sin (ω * t)) - 1) := by rfl

theorem oscCharF_eq_linCharF (a b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t s : ℝ) :
    oscCharF a b ω t s = linCharF a b (fun η ↦ Real.cos (ω * η)) t s := by
  simp only [oscCharF_apply, linCharF_apply, calT_cos hω]; ring_nf
theorem oscCharG_eq_linCharG (a b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t x : ℝ) :
    oscCharG a b ω t x = linCharG a b (fun η ↦ Real.cos (ω * η)) t x := by
  simp only [oscCharG_apply, linCharG_apply, calT_cos hω]; ring_nf
theorem oscCharFront_eq_linCharFront (a b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    oscCharFront a b ω t = linCharFront a b (fun η ↦ Real.cos (ω * η)) t := by
  simp only [oscCharFront_apply, linCharFront_apply, calT_cos hω]; ring_nf
theorem even_cos_mul (ω : ℝ) : Function.Even (fun η ↦ Real.cos (ω * η)) := fun η ↦ by
  simp only [mul_neg, Real.cos_neg]

/-- Time-reversal symmetry `G(t; x) = F(-t; x)` for the oscillatory gradient (L395). -/
theorem oscCharG_eq_oscCharF_neg (a b ω t x : ℝ) :
    oscCharG a b ω t x = oscCharF a b ω (-t) x := by
  simp only [oscCharG_apply, oscCharF_apply, mul_neg, Real.sin_neg, neg_div, neg_mul]

/-- Along any nonvanishing first-family characteristic for `α(t, x) = (a x + b) cos(ω t)`,
`β ≡ 1`, `u₀(s) ≡ u₀`, the reciprocal density `r = 1 / u` satisfies `eq:edo_osc_prev`. -/
theorem isReciprocalCharODE_osc_inv {a b ω u₀ s : ℝ} {I : Set ℝ} (hIc : Convex ℝ I)
    {t x u : ℝ → ℝ}
    (hsol : IsFirstFamilyCharSol (fun τ y ↦ (a * y + b) * Real.cos (ω * τ))
      (fun _ _ ↦ 1) (fun _ ↦ u₀) s I t x u) (hu_nz : ∀ τ ∈ I, u τ ≠ 0) :
    IsReciprocalCharODE (fun τ ↦ 1 - a * Real.cos (ω * τ)) (fun _ ↦ 1) u₀ I
      (fun τ ↦ (u τ)⁻¹) := by
  rcases (isReciprocalCharODE_iff _ _ _ _ _).mp
      (isReciprocalCharODE_inv_of_isFirstFamilyCharSol hsol hu_nz) with ⟨h0, hr0, hder⟩
  refine (isReciprocalCharODE_iff _ _ _ _ _).mpr ⟨h0, hr0, fun τ hτ ↦ ?_⟩
  have hαx : deriv (fun y ↦ (a * y + b) * Real.cos (ω * (t τ))) (x τ) =
      a * Real.cos (ω * τ) := by
    rw [time_eq_of_isFirstFamilyCharSol hIc hsol τ hτ]
    exact ((hasDerivAt_aff a b (x τ)).mul_const (Real.cos (ω * τ))).deriv
  simpa only [hαx] using hder τ hτ

/-- The explicit integrating-factor solution `reciprocalCharSol` solves `eq:edo_osc_prev`. -/
theorem isReciprocalCharODE_osc_reciprocalCharSol (a ω u₀ : ℝ) :
    IsReciprocalCharODE (fun τ ↦ 1 - a * Real.cos (ω * τ)) (fun _ ↦ 1) u₀ univ
      (reciprocalCharSol (fun τ ↦ 1 - a * Real.cos (ω * τ)) (fun _ ↦ 1) u₀) :=
  reciprocalCharSol_solves (convex_univ).ordConnected (mem_univ 0)
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).continuousOn
    continuousOn_const

end LinearChemotaxis

/-! ### 2. Exponential chemotaxis (Section 2.3.3) -/

section ExponentialChemotaxis

private lemma exp_lam_div_lam_log {lam y : ℝ} (hlam : lam ≠ 0) (hy : 0 < y) :
    Real.exp (lam * ((1 / lam) * Real.log y)) = y := by
  rw [show lam * ((1 / lam) * Real.log y) = Real.log y by field_simp [hlam]]
  exact Real.exp_log hy

private lemma continuousOn_expSum (a b lam : ℝ) :
    ContinuousOn (fun z ↦ a * Real.exp (-lam * z) + b * Real.exp (lam * z)) univ :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).continuousOn

private lemma expSum_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (lam z : ℝ) :
    a * Real.exp (-lam * z) + b * Real.exp (lam * z) ≠ 0 :=
  (add_pos (mul_pos ha (Real.exp_pos _)) (mul_pos hb (Real.exp_pos _))).ne'

/-- Characteristic map `F(t; s)` (`eq:FG_exp`) for `a exp(-λ x) + b exp(λ x)`. -/
noncomputable def expCharF (a b lam : ℝ) (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 / lam) * Real.log ((Real.sqrt (a * b) + a * Real.tan (Real.sqrt (a * b) * lam * calT g t) *
    Real.exp (-lam * s)) / (Real.sqrt (a * b) * Real.exp (-lam * s) -
      b * Real.tan (Real.sqrt (a * b) * lam * calT g t)))
theorem expCharF_def (a b lam : ℝ) (g : ℝ → ℝ) :
    expCharF a b lam g = fun t s ↦ (1 / lam) * Real.log ((Real.sqrt (a * b) +
      a * Real.tan (Real.sqrt (a * b) * lam * calT g t) * Real.exp (-lam * s)) /
        (Real.sqrt (a * b) * Real.exp (-lam * s) -
          b * Real.tan (Real.sqrt (a * b) * lam * calT g t))) := by rfl
@[simp, grind =] theorem expCharF_apply (a b lam : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    expCharF a b lam g t s = (1 / lam) * Real.log ((Real.sqrt (a * b) +
      a * Real.tan (Real.sqrt (a * b) * lam * calT g t) * Real.exp (-lam * s)) /
        (Real.sqrt (a * b) * Real.exp (-lam * s) -
          b * Real.tan (Real.sqrt (a * b) * lam * calT g t))) := by rfl

/-- Characteristic inverse `G(t; x)` (`eq:FG_exp`) for `a exp(-λ x) + b exp(λ x)`. -/
noncomputable def expCharG (a b lam : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / lam) * Real.log ((Real.sqrt (a * b) - a * Real.tan (Real.sqrt (a * b) * lam * calT g t) *
    Real.exp (-lam * x)) / (Real.sqrt (a * b) * Real.exp (-lam * x) +
      b * Real.tan (Real.sqrt (a * b) * lam * calT g t)))
theorem expCharG_def (a b lam : ℝ) (g : ℝ → ℝ) :
    expCharG a b lam g = fun t x ↦ (1 / lam) * Real.log ((Real.sqrt (a * b) -
      a * Real.tan (Real.sqrt (a * b) * lam * calT g t) * Real.exp (-lam * x)) /
        (Real.sqrt (a * b) * Real.exp (-lam * x) +
          b * Real.tan (Real.sqrt (a * b) * lam * calT g t))) := by rfl
@[simp, grind =] theorem expCharG_apply (a b lam : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    expCharG a b lam g t x = (1 / lam) * Real.log ((Real.sqrt (a * b) -
      a * Real.tan (Real.sqrt (a * b) * lam * calT g t) * Real.exp (-lam * x)) /
        (Real.sqrt (a * b) * Real.exp (-lam * x) +
          b * Real.tan (Real.sqrt (a * b) * lam * calT g t))) := by rfl

/-- Transition wavefront `x*(t)` (`eq:xstar_exp`) for `a exp(-λ x) + b exp(λ x)`. -/
noncomputable def expCharFront (a b lam : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / lam) * Real.log ((Real.sqrt (a * b) + a * Real.tan (Real.sqrt (a * b) * lam * calT g t)) /
    (Real.sqrt (a * b) - b * Real.tan (Real.sqrt (a * b) * lam * calT g t)))
theorem expCharFront_def (a b lam : ℝ) (g : ℝ → ℝ) :
    expCharFront a b lam g = fun t ↦ (1 / lam) * Real.log
      ((Real.sqrt (a * b) + a * Real.tan (Real.sqrt (a * b) * lam * calT g t)) /
        (Real.sqrt (a * b) - b * Real.tan (Real.sqrt (a * b) * lam * calT g t))) := by rfl
@[simp, grind =] theorem expCharFront_apply (a b lam : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    expCharFront a b lam g t = (1 / lam) * Real.log
      ((Real.sqrt (a * b) + a * Real.tan (Real.sqrt (a * b) * lam * calT g t)) /
        (Real.sqrt (a * b) - b * Real.tan (Real.sqrt (a * b) * lam * calT g t))) := by rfl

theorem expCharFront_eq_expCharF_zero (a b lam : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    expCharFront a b lam g t = expCharF a b lam g t 0 := by
  simp only [expCharFront_apply, expCharF_apply, mul_zero, Real.exp_zero, mul_one]
theorem expCharG_eq_expCharF_neg (a b lam : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    expCharG a b lam g t x = expCharF a b lam (fun η ↦ -g η) t x := by
  simp only [expCharG_apply, expCharF_apply, calT_neg, mul_neg, Real.tan_neg]; ring_nf
theorem expCharG_eq_expCharF_neg_of_even (a b lam : ℝ) {g : ℝ → ℝ} (hg : Function.Even g)
    (t x : ℝ) : expCharG a b lam g t x = expCharF a b lam g (-t) x := by
  simp only [expCharG_apply, expCharF_apply, calT_eq_neg_of_even hg t, mul_neg, Real.tan_neg]
  ring_nf

/-- Exact separable characteristic integral (L596) for
`f(z) = a exp(-λ z) + b exp(λ z)` (`a, b > 0`, `λ ≠ 0`). -/
theorem integral_inv_exp_sum_eq {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 0)
    (s x : ℝ) :
    ∫ z in s..x, (a * Real.exp (-lam * z) + b * Real.exp (lam * z))⁻¹ =
      (1 / (Real.sqrt (a * b) * lam)) *
        (Real.arctan (b * Real.exp (lam * x) / Real.sqrt (a * b)) -
          Real.arctan (b * Real.exp (lam * s) / Real.sqrt (a * b))) := by
  set c : ℝ := Real.sqrt (a * b)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hcont : ContinuousOn (fun z ↦ (a * Real.exp (-lam * z) + b * Real.exp (lam * z))⁻¹)
      (uIcc s x) :=
    ((continuousOn_expSum a b lam).mono (subset_univ _)).inv₀
      fun z _ ↦ expSum_ne_zero ha hb lam z
  have hder : ∀ z ∈ uIcc s x, HasDerivAt
      (fun w ↦ (1 / (c * lam)) * Real.arctan (b * Real.exp (lam * w) / c))
      (a * Real.exp (-lam * z) + b * Real.exp (lam * z))⁻¹ z := fun z _ ↦ by
    have hu : HasDerivAt (fun w ↦ b * Real.exp (lam * w) / c)
        (b * lam * Real.exp (lam * z) / c) z :=
      ((((hasDerivAt_id' z).const_mul lam).exp.const_mul b).div_const c).congr_deriv (by ring)
    refine (((Real.hasDerivAt_arctan _).comp z hu).const_mul (1 / (c * lam))).congr_deriv ?_
    have hnz := expSum_ne_zero ha hb lam z
    rw [show -lam * z = -(lam * z) by ring, Real.exp_neg] at hnz ⊢
    field_simp [hc_pos.ne', hlam, hnz, (by positivity : 1 + (b * Real.exp (lam * z) / c) ^ 2 ≠ 0)]
    calc b * (a + b * Real.exp (lam * z) ^ 2) = a * b + b ^ 2 * Real.exp (lam * z) ^ 2 := by ring
      _ = c ^ 2 + b ^ 2 * Real.exp (lam * z) ^ 2 := by rw [Real.sq_sqrt (mul_pos ha hb).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable, ← mul_sub]

private lemma expCharF_pos_and_arctan {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 0) {g : ℝ → ℝ} {t s : ℝ}
    (hdom : Real.arctan (b * Real.exp (lam * s) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT g t ∈ Ioo 0 (Real.pi / 2)) :
    let c := Real.sqrt (a * b); let δ := c * lam * calT g t
    δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < c + a * Real.tan δ * Real.exp (-lam * s) ∧
      0 < c * Real.exp (-lam * s) - b * Real.tan δ ∧
      Real.arctan (b * Real.exp (lam * expCharF a b lam g t s) / c) =
        Real.arctan (b * Real.exp (lam * s) / c) + δ := by
  let c := Real.sqrt (a * b); let θ := Real.arctan (b * Real.exp (lam * s) / c)
  let δ := c * lam * calT g t
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hc_sq : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hθ : θ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩
  have hδ : δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hdom.1, hθ.2], by linarith [hdom.2, hθ.1]⟩
  have hcos_θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_δ := Real.cos_pos_of_mem_Ioo hδ
  have hcos_sum := Real.cos_pos_of_mem_Ioo ⟨by linarith [hdom.1, Real.pi_pos], hdom.2⟩
  have hsin_sum := Real.sin_pos_of_mem_Ioo ⟨hdom.1, by linarith [hdom.2, Real.pi_pos]⟩
  have hsinθ : Real.sin θ = (b * Real.exp (lam * s) / c) * Real.cos θ := by
    rw [← Real.tan_arctan (b * Real.exp (lam * s) / c), Real.tan_eq_sin_div_cos,
      div_mul_cancel₀ _ hcos_θ.ne']
  let num := c + a * Real.tan δ * Real.exp (-lam * s)
  let den := c * Real.exp (-lam * s) - b * Real.tan δ
  let P := Real.exp (lam * s) * Real.cos θ * Real.cos δ
  have hden_eq : den * P = c * Real.cos (θ + δ) := by
    dsimp only [den, P]; rw [Real.tan_eq_sin_div_cos, Real.cos_add,
      show -lam * s = -(lam * s) by ring, Real.exp_neg, hsinθ]
    field_simp [hc_pos.ne', hcos_δ.ne']
  have hden_pos : 0 < den :=
    (mul_pos_iff_of_pos_right (by positivity : 0 < P)).mp (hden_eq ▸ mul_pos hc_pos hcos_sum)
  have hnum_eq : b * num * P = c ^ 2 * Real.sin (θ + δ) := by
    dsimp only [num, P]; rw [Real.tan_eq_sin_div_cos, Real.sin_add,
      show -lam * s = -(lam * s) by ring, Real.exp_neg, hsinθ]
    field_simp [hc_pos.ne', hcos_δ.ne']
    calc b * (c * Real.cos δ * Real.exp (lam * s) + a * Real.sin δ)
        = b * c * Real.cos δ * Real.exp (lam * s) + c ^ 2 * Real.sin δ := by rw [hc_sq]; ring
      _ = c * (b * Real.cos δ * Real.exp (lam * s) + c * Real.sin δ) := by ring
  have htan_sum_eq : (b / c) * (num / den) = Real.tan (θ + δ) := by
    have hp : P ≠ 0 := by positivity
    rw [Real.tan_eq_sin_div_cos, show (b / c) * (num / den) = (b * num * P) / (c * (den * P)) by
      field_simp [hc_pos.ne', hden_pos.ne', hp], hnum_eq, hden_eq]
    field_simp [hc_pos.ne', hcos_sum.ne']
  have hratio_pos : 0 < num / den := (mul_pos_iff_of_pos_left (div_pos hb hc_pos)).mp
    (htan_sum_eq ▸ (Real.tan_eq_sin_div_cos (θ + δ) ▸ div_pos hsin_sum hcos_sum))
  refine ⟨hδ, (div_pos_iff_of_pos_right hden_pos).mp hratio_pos, hden_pos, ?_⟩
  rw [expCharF_apply, exp_lam_div_lam_log hlam hratio_pos,
    show b * (num / den) / c = (b / c) * (num / den) by ring, htan_sum_eq,
    Real.arctan_tan (by linarith [hdom.1, Real.pi_pos]) hdom.2]

/-- `expCharF` solves `separableCharCond` on the open domain `θ(s) + √(ab) λ T(t) ∈ (0, π/2)`. -/
theorem separableCharCond_expCharF {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 0)
    (g : ℝ → ℝ) {t s : ℝ}
    (hdom : Real.arctan (b * Real.exp (lam * s) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT g t ∈ Ioo 0 (Real.pi / 2)) :
    separableCharCond (fun z ↦ a * Real.exp (-lam * z) + b * Real.exp (lam * z)) g s
      (expCharF a b lam g t s) t := by
  have hc_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  obtain ⟨_, _, _, harc⟩ := expCharF_pos_and_arctan ha hb hlam hdom
  rw [separableCharCond_iff, integral_inv_exp_sum_eq ha hb hlam, harc, add_sub_cancel_left]
  simp only [calT_apply]; field_simp [hc_pos.ne', hlam]

/-- Time derivative of `expCharF`:
`d/dt F(t; s) = (a exp(-λ F(t; s)) + b exp(λ F(t; s))) g(t)`. -/
theorem hasDerivAt_expCharF {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) {t s : ℝ}
    (hdom : Real.arctan (b * Real.exp (lam * s) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT g t ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun τ ↦ expCharF a b lam g τ s)
      ((a * Real.exp (-lam * expCharF a b lam g t s) +
        b * Real.exp (lam * expCharF a b lam g t s)) * g t) t := by
  let c : ℝ := Real.sqrt (a * b)
  obtain ⟨hδ, hnum_pos, hden_pos, _⟩ := expCharF_pos_and_arctan ha hb hlam hdom
  have hT_cont : Continuous fun τ ↦
      Real.arctan (b * Real.exp (lam * s) / c) + c * lam * calT g τ :=
    continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun x y ↦ hg.intervalIntegrable x y) 0))
  have hcond_ev := Filter.Eventually.mono
    (hT_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hdom))
    fun _ hτ ↦ separableCharCond_expCharF ha hb hlam g hτ
  have htan_diff : DifferentiableAt ℝ (fun τ ↦ Real.tan (c * lam * calT g τ)) t :=
    (HasDerivAt.comp (h₂ := Real.tan) t (Real.hasDerivAt_tan_of_mem_Ioo hδ)
      ((hasDerivAt_calT_of_continuous hg t).const_mul (c * lam))).differentiableAt
  have hF_diff : DifferentiableAt ℝ (fun τ ↦ expCharF a b lam g τ s) t :=
    ((((differentiableAt_const c).add ((htan_diff.const_mul a).mul_const _)).div
      ((differentiableAt_const _).sub (htan_diff.const_mul b)) hden_pos.ne').log
      (div_pos hnum_pos hden_pos).ne').const_mul (1 / lam)
  exact hasDerivAt_of_separableCharCond isOpen_univ (continuousOn_expSum a b lam)
    (fun z _ ↦ expSum_ne_zero ha hb lam z) isOpen_univ (mem_univ t) hg.continuousOn (mem_univ _)
    hF_diff hcond_ev (((continuousOn_expSum a b lam).inv₀
      (fun z _ ↦ expSum_ne_zero ha hb lam z)).mono (subset_univ _)).intervalIntegrable
    (hg.intervalIntegrable 0 t)

private lemma eq_of_arctan_exp_eq {b c lam x y : ℝ} (hb : 0 < b) (hc : 0 < c) (hlam : lam ≠ 0)
    (h : Real.arctan (b * Real.exp (lam * x) / c) =
      Real.arctan (b * Real.exp (lam * y) / c)) : x = y := by
  have h2 : Real.exp (lam * x) = Real.exp (lam * y) := by
    simpa [hb.ne', hc.ne'] using congrArg (fun z ↦ z * c / b) (Real.arctan_injective h)
  exact mul_left_cancel₀ hlam (Real.exp_injective h2)

/-- Left inverse `expCharG a b lam g t (expCharF a b lam g t s) = s` (`a, b > 0`, `λ ≠ 0`). -/
theorem expCharG_expCharF {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 0)
    (g : ℝ → ℝ) {t s : ℝ}
    (hdom : Real.arctan (b * Real.exp (lam * s) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT g t ∈ Ioo 0 (Real.pi / 2)) :
    expCharG a b lam g t (expCharF a b lam g t s) = s := by
  obtain ⟨_, _, _, harc1⟩ := expCharF_pos_and_arctan ha hb hlam hdom
  have hdom2 : Real.arctan (b * Real.exp (lam * expCharF a b lam g t s) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT (fun η ↦ -g η) t ∈ Ioo 0 (Real.pi / 2) := by
    rw [harc1, calT_neg]; simp only [mul_neg, add_neg_cancel_right]
    exact ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩
  obtain ⟨_, _, _, harc2⟩ := expCharF_pos_and_arctan ha hb hlam hdom2
  rw [← expCharG_eq_expCharF_neg, harc1, calT_neg] at harc2
  exact eq_of_arctan_exp_eq hb (Real.sqrt_pos.mpr (mul_pos ha hb)) hlam (by linarith [harc2])

/-- Right inverse `expCharF a b lam g t (expCharG a b lam g t x) = x` (`a, b > 0`, `λ ≠ 0`). -/
theorem expCharF_expCharG {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 0)
    (g : ℝ → ℝ) {t x : ℝ}
    (hdom : Real.arctan (b * Real.exp (lam * x) / Real.sqrt (a * b)) -
      Real.sqrt (a * b) * lam * calT g t ∈ Ioo 0 (Real.pi / 2)) :
    expCharF a b lam g t (expCharG a b lam g t x) = x := by
  have hdom_neg : Real.arctan (b * Real.exp (lam * x) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT (fun η ↦ -g η) t ∈ Ioo 0 (Real.pi / 2) := by
    simpa only [calT_neg, mul_neg, ← sub_eq_add_neg] using hdom
  obtain ⟨_, _, _, harc1⟩ := expCharF_pos_and_arctan ha hb hlam hdom_neg
  rw [← expCharG_eq_expCharF_neg, calT_neg] at harc1
  have hdom2 : Real.arctan (b * Real.exp (lam * expCharG a b lam g t x) / Real.sqrt (a * b)) +
      Real.sqrt (a * b) * lam * calT g t ∈ Ioo 0 (Real.pi / 2) := by
    rw [harc1, mul_neg, neg_add_cancel_right]
    exact ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩
  obtain ⟨_, _, _, harc2⟩ := expCharF_pos_and_arctan ha hb hlam hdom2
  rw [harc1] at harc2
  exact eq_of_arctan_exp_eq hb (Real.sqrt_pos.mpr (mul_pos ha hb)) hlam (by linarith [harc2])

/-- Characteristic map `F(t; s)` (`eq:FG_exp_part`, `b = 0`) for `f(x) = a exp(-λ x)`. -/
noncomputable def expPartF (a lam : ℝ) (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 / lam) * Real.log (a * lam * calT g t + Real.exp (lam * s))
theorem expPartF_def (a lam : ℝ) (g : ℝ → ℝ) :
    expPartF a lam g = fun t s ↦ (1 / lam) * Real.log (a * lam * calT g t + Real.exp (lam * s)) :=
  by rfl
@[simp, grind =] theorem expPartF_apply (a lam : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    expPartF a lam g t s =
      (1 / lam) * Real.log (a * lam * calT g t + Real.exp (lam * s)) := by rfl

/-- Characteristic inverse `G(t; x)` (`eq:FG_exp_part`, `b = 0`) for `f(x) = a exp(-λ x)`. -/
noncomputable def expPartG (a lam : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / lam) * Real.log (-a * lam * calT g t + Real.exp (lam * x))
theorem expPartG_def (a lam : ℝ) (g : ℝ → ℝ) :
    expPartG a lam g = fun t x ↦
      (1 / lam) * Real.log (-a * lam * calT g t + Real.exp (lam * x)) := by rfl
@[simp, grind =] theorem expPartG_apply (a lam : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    expPartG a lam g t x =
      (1 / lam) * Real.log (-a * lam * calT g t + Real.exp (lam * x)) := by rfl

/-- Transition wavefront `x*(t)` (`eq:xstar_exp_part`, `b = 0`) for `f(x) = a exp(-λ x)`. -/
noncomputable def expPartFront (a lam : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / lam) * Real.log (1 + lam * a * calT g t)
theorem expPartFront_def (a lam : ℝ) (g : ℝ → ℝ) :
    expPartFront a lam g = fun t ↦ (1 / lam) * Real.log (1 + lam * a * calT g t) := by rfl
@[simp, grind =] theorem expPartFront_apply (a lam : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    expPartFront a lam g t = (1 / lam) * Real.log (1 + lam * a * calT g t) := by rfl

theorem expPartFront_eq_expPartF_zero (a lam : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    expPartFront a lam g t = expPartF a lam g t 0 := by
  simp only [expPartFront_apply, expPartF_apply, mul_zero, Real.exp_zero]; ring_nf

/-- Leading-order small-`u₀` density profile (L625) for `f(x) = a exp(-λ x)`, `g ≡ 1`. -/
noncomputable def expPartSmallU0Profile (a lam u₀ t x : ℝ) : ℝ :=
  u₀ * Real.exp t / (1 - a * lam * t * Real.exp (-lam * x))
theorem expPartSmallU0Profile_def (a lam u₀ : ℝ) :
    expPartSmallU0Profile a lam u₀ = fun t x ↦
      u₀ * Real.exp t / (1 - a * lam * t * Real.exp (-lam * x)) := by rfl
@[simp, grind =] theorem expPartSmallU0Profile_apply (a lam u₀ t x : ℝ) :
    expPartSmallU0Profile a lam u₀ t x =
      u₀ * Real.exp t / (1 - a * lam * t * Real.exp (-lam * x)) := by rfl

theorem separableCharCond_expPartF {a lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0) (g : ℝ → ℝ)
    {t s : ℝ} (hpos : 0 < a * lam * calT g t + Real.exp (lam * s)) :
    separableCharCond (fun z ↦ a * Real.exp (-lam * z)) g s (expPartF a lam g t s) t := by
  rw [separableCharCond_iff]
  have hder : ∀ z ∈ uIcc s (expPartF a lam g t s),
      HasDerivAt (fun w ↦ (1 / (a * lam)) * Real.exp (lam * w))
        (a * Real.exp (-lam * z))⁻¹ z := fun z _ ↦ by
    refine ((((hasDerivAt_id' z).const_mul lam).exp).const_mul (1 / (a * lam))).congr_deriv ?_
    rw [neg_mul, Real.exp_neg, mul_inv, inv_inv]; field_simp [ha, hlam]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.inv₀
        fun z _ ↦ mul_ne_zero ha (Real.exp_ne_zero _)).intervalIntegrable),
    expPartF_apply, exp_lam_div_lam_log hlam hpos]
  simp only [calT_apply]; field_simp [ha, hlam]; ring

theorem hasDerivAt_expPartF {a lam : ℝ} (hlam : lam ≠ 0) {g : ℝ → ℝ} {t s : ℝ}
    (hT : HasDerivAt (calT g) (g t) t) (hpos : 0 < a * lam * calT g t + Real.exp (lam * s)) :
    HasDerivAt (fun τ ↦ expPartF a lam g τ s)
      (a * Real.exp (-lam * expPartF a lam g t s) * g t) t := by
  have harg : HasDerivAt (fun τ ↦ a * lam * calT g τ + Real.exp (lam * s)) (a * lam * g t) t := by
    simpa only [mul_assoc] using (hT.const_mul (a * lam)).add_const (Real.exp (lam * s))
  refine ((harg.log hpos.ne').const_mul (1 / lam)).congr_deriv ?_
  rw [neg_mul, Real.exp_neg, expPartF_apply, exp_lam_div_lam_log hlam hpos]; field_simp [hlam]

theorem expPartG_expPartF {a lam : ℝ} (hlam : lam ≠ 0) (g : ℝ → ℝ) {t s : ℝ}
    (hpos : 0 < a * lam * calT g t + Real.exp (lam * s)) :
    expPartG a lam g t (expPartF a lam g t s) = s := by
  simp only [expPartG_apply, expPartF_apply]; rw [exp_lam_div_lam_log hlam hpos,
    show -a * lam * calT g t + (a * lam * calT g t + Real.exp (lam * s)) =
      Real.exp (lam * s) by ring, Real.log_exp]; field_simp [hlam]

theorem expPartF_expPartG {a lam : ℝ} (hlam : lam ≠ 0) (g : ℝ → ℝ) {t x : ℝ}
    (hpos : 0 < -a * lam * calT g t + Real.exp (lam * x)) :
    expPartF a lam g t (expPartG a lam g t x) = x := by
  simp only [expPartF_apply, expPartG_apply]; rw [exp_lam_div_lam_log hlam hpos,
    show a * lam * calT g t + (-a * lam * calT g t + Real.exp (lam * x)) =
      Real.exp (lam * x) by ring, Real.log_exp]; field_simp [hlam]

theorem expPartG_const_one_eq_expPartF_neg (a lam t x : ℝ) :
    expPartG a lam (fun _ ↦ 1) t x = expPartF a lam (fun _ ↦ 1) (-t) x := by
  simp only [expPartG_apply, expPartF_apply, calT_const_one]; ring_nf

theorem expPart_f_ratio_eq_smallU0Profile {a lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0)
    (u₀ t x : ℝ) (hpos : 0 < -a * lam * t + Real.exp (lam * x)) :
    u₀ * Real.exp t *
        ((a * Real.exp (-lam * expPartG a lam (fun _ ↦ 1) t x)) / (a * Real.exp (-lam * x))) =
      expPartSmallU0Profile a lam u₀ t x := by
  have hexp_s : Real.exp (-lam * expPartG a lam (fun _ ↦ 1) t x) =
      (-a * lam * t + Real.exp (lam * x))⁻¹ := by
    rw [neg_mul, Real.exp_neg, expPartG_apply, calT_const_one, exp_lam_div_lam_log hlam hpos]
  rw [hexp_s, expPartSmallU0Profile_apply, show -lam * x = -(lam * x) by ring, Real.exp_neg]
  field_simp [ha, hpos.ne', Real.exp_ne_zero (lam * x)]; ring

/-- Small-`u₀` asymptotic profile `u = u₀ exp(t) / (1 - a λ t exp(-λ x)) + O(u₀²)` (L625)
derived from `charDensitySol_separable_small_u0_isBigO`. -/
theorem expPart_charDensitySol_small_u0_isBigO {a lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0)
    {t x : ℝ} (hpos : 0 < -a * lam * t + Real.exp (lam * x)) :
    let f := fun z ↦ a * Real.exp (-lam * z)
    let F_curve := fun η ↦ expPartF a lam (fun _ ↦ 1) η (expPartG a lam (fun _ ↦ 1) t x)
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
          expPartSmallU0Profile a lam u₀ t x)
      =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv f (F_curve η)) (fun _ ↦ 1) t -
          expPartSmallU0Profile a lam u₀ t x)
      =O[𝓝[>] (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) := by
  set f : ℝ → ℝ := fun z ↦ a * Real.exp (-lam * z)
  set s : ℝ := expPartG a lam (fun _ ↦ 1) t x
  set F_curve : ℝ → ℝ := fun η ↦ expPartF a lam (fun _ ↦ 1) η s
  have hs_exp : Real.exp (lam * s) = -a * lam * t + Real.exp (lam * x) := by
    simp only [s, expPartG_apply, calT_const_one]; exact exp_lam_div_lam_log hlam hpos
  have hF0 : F_curve 0 = s := by
    simp only [F_curve, expPartF_apply, calT_zero, mul_zero, zero_add, Real.log_exp]
    field_simp [hlam]
  have hFt : F_curve t = x :=
    expPartF_expPartG hlam (fun _ ↦ 1) (by simpa [calT_const_one] using hpos)
  have harg_pos : ∀ η ∈ uIcc 0 t, 0 < a * lam * calT (fun _ ↦ 1) η + Real.exp (lam * s) := by
    intro η hη; rw [calT_const_one, hs_exp]
    rcases le_total 0 t with ht | ht <;>
      [rw [uIcc_of_le ht] at hη; rw [uIcc_of_ge ht] at hη] <;>
      rcases le_or_gt 0 (a * lam) with h | h <;>
      nlinarith [hη.1, hη.2, hpos, Real.exp_pos (lam * x)]
  have hF_deriv : ∀ η ∈ uIcc 0 t, HasDerivAt F_curve (f (F_curve η)) η := fun η hη ↦
    (hasDerivAt_expPartF hlam (hasDerivAt_calT_of_continuous continuous_const η)
      (harg_pos η hη)).congr_deriv (by simp only [f]; ring)
  have hf_diff : ∀ η ∈ uIcc 0 t, DifferentiableAt ℝ f (F_curve η) := fun η _ ↦
    (((hasDerivAt_id' (F_curve η)).const_mul (-lam)).exp.const_mul a).differentiableAt
  have hf_nz : ∀ η ∈ uIcc 0 t, f (F_curve η) ≠ 0 := fun η _ ↦ mul_ne_zero ha (Real.exp_ne_zero _)
  have hderiv_f : ∀ z : ℝ, deriv f z = -a * lam * Real.exp (-lam * z) := fun z ↦
    ((((hasDerivAt_id' z).const_mul (-lam)).exp.const_mul a).congr_deriv (by ring)).deriv
  have hf'_int : IntervalIntegrable (fun η ↦ deriv f (F_curve η)) volume 0 t :=
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul fun η hη ↦ (hF_deriv η hη).continuousAt.continuousWithinAt))).congr
      fun η _ ↦ hderiv_f (F_curve η)).intervalIntegrable
  have hratio : ∀ u₀ : ℝ, u₀ * Real.exp t * (f s / f x) = expPartSmallU0Profile a lam u₀ t x :=
    fun u₀ ↦ expPart_f_ratio_eq_smallU0Profile ha hlam u₀ t x hpos
  simpa only [hratio] using
    charDensitySol_separable_small_u0_isBigO hF0 hFt hF_deriv hf_diff hf_nz hf'_int

/-- Denominator positivity bound (L627): when `0 < a`, `0 < λ`, `0 ≤ t`, and
`expPartFront a λ 1 t ≤ x`, we have `1 / (1 + a λ t) ≤ 1 - a λ t exp(-λ x)` and strict
positivity of both `1 - a λ t exp(-λ x)` and `-a λ t + exp(λ x)`. -/
theorem expPart_denom_pos_of_front_le {a lam t x : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (ht : 0 ≤ t) (hx : expPartFront a lam (fun _ ↦ 1) t ≤ x) :
    1 / (1 + a * lam * t) ≤ 1 - a * lam * t * Real.exp (-lam * x) ∧
      0 < 1 - a * lam * t * Real.exp (-lam * x) ∧ 0 < -a * lam * t + Real.exp (lam * x) := by
  have h1pos : 0 < 1 + a * lam * t := by positivity
  have hlog : Real.log (1 + a * lam * t) ≤ lam * x := by
    have hmul := mul_le_mul_of_nonneg_left hx hlam.le
    rwa [expPartFront_apply, calT_const_one, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul,
      mul_comm lam a] at hmul
  have hexp_lb : 1 + a * lam * t ≤ Real.exp (lam * x) :=
    (Real.exp_log h1pos) ▸ Real.exp_le_exp.mpr hlog
  have hinv_le : Real.exp (-lam * x) ≤ (1 + a * lam * t)⁻¹ := by
    rw [neg_mul, Real.exp_neg]; exact inv_anti₀ h1pos hexp_lb
  have hmul_le := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ a * lam * t)
  have heq : 1 / (1 + a * lam * t) = 1 - a * lam * t * (1 + a * lam * t)⁻¹ := by
    field_simp [h1pos.ne']; ring
  have hlb : 1 / (1 + a * lam * t) ≤ 1 - a * lam * t * Real.exp (-lam * x) := by linarith
  exact ⟨hlb, lt_of_lt_of_le (div_pos one_pos h1pos) hlb, by linarith⟩

end ExponentialChemotaxis

end Papers.arxiv_2210_14217
