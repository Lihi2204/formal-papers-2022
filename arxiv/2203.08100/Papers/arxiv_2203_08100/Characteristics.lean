module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2203_08100.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Characteristic Curves and Variational Estimates (`arXiv:2203.08100`)

Characteristic vector fields, characteristic curves `x_±(s; t, x)`, uniform Lipschitz estimates,
spatial variational derivatives `∂_x x_±(s; t, x)`, joint continuity, initial-time derivatives,
and a formal counterexample to the time-evaluation typo in printed `\eqref{lve-eq}`, for
Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field
degeneracy: 1D case* (`arXiv:2203.08100`, `main.tex`).

## Main declarations

* `Papers.arxiv_2203_08100.charField`, `Papers.arxiv_2203_08100.charField_def`,
  `Papers.arxiv_2203_08100.charCurve`,
  `Papers.arxiv_2203_08100.charCurve_def`, `Papers.arxiv_2203_08100.charPlus`,
  `Papers.arxiv_2203_08100.charPlus_def`,
  `Papers.arxiv_2203_08100.charMinus`, `Papers.arxiv_2203_08100.charMinus_def`,
  `Papers.arxiv_2203_08100.charVariationalCoeff`,
  `Papers.arxiv_2203_08100.charVariationalCoeff_def`:
  characteristic velocity field `± u^a`, forward/backward characteristic flows `x_±(s; t, x)`, and
  variational coefficient `± a u^(a - 1) ∂_x u`.
* `Papers.arxiv_2203_08100.charCurve_init`, `Papers.arxiv_2203_08100.charCurve_eq_integral`,
  `Papers.arxiv_2203_08100.hasDerivWithinAt_charCurve`,
  `Papers.arxiv_2203_08100.charCurve_comp`,
  `Papers.arxiv_2203_08100.eq_charCurve_of_hasDerivWithinAt`,
  `Papers.arxiv_2203_08100.abs_charCurve_sub_le`,
  `Papers.arxiv_2203_08100.charCurve_between`,
  `Papers.arxiv_2203_08100.dist_charCurve_le_of_pert`:
  well-posedness, integral equation, cocycle property, uniqueness, spatial excursion estimates,
  and compact-interval Grönwall perturbation comparison for characteristic curves.
* `Papers.arxiv_2203_08100.lip_x_lm_general`, `Papers.arxiv_2203_08100.lip_x_lm`,
  `Papers.arxiv_2203_08100.continuousOn_charCurve`: general exponential and small-time uniform
  Lipschitz
  estimates (`Lemma \ref{lip-x-lm}`) and joint space-time continuity.
* `Papers.arxiv_2203_08100.contDiff_charCurve_space`,
  `Papers.arxiv_2203_08100.deriv_charCurve_space_eq_exp`,
  `Papers.arxiv_2203_08100.x_d_lm`,
  `Papers.arxiv_2203_08100.continuousOn_deriv_charCurve_space`,
  `Papers.arxiv_2203_08100.hasDerivWithinAt_charCurve_initTime`: `C¹` spatial regularity,
  closed-form
  exponential representation, repaired linear variational ODE (`Lemma \ref{x-d-lm}`), joint
  continuity of `∂_x x_±(s; t, x)`, and initial-time transport derivative.
* `Papers.arxiv_2203_08100.counterexample_printed_lve_eq`: counterexample showing that the printed
  variational equation evaluating `u^(a - 1) ∂_x u` at the initial time `t` rather than `s` fails
  for `u(s, x) = 3 + (s / (T + 1)) * arctan x` and every `T > 0`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 287–320 (`\eqref{cc}`, `\eqref{int-x}`, `\eqref{u-pro}`, `\eqref{u-pro2}`,
    `\eqref{x-es}`): `charField`, `charCurve`, `charPlus`, `charMinus`, `charCurve_init`,
    `charCurve_eq_integral`, `hasDerivWithinAt_charCurve`, `charCurve_comp`,
    `eq_charCurve_of_hasDerivWithinAt`, `abs_charCurve_sub_le`, `charCurve_between`.
  * Lines 323–369 (`Lemma \ref{lip-x-lm}`, `\eqref{lip-x}`): `lip_x_lm_general`, `lip_x_lm`,
    `continuousOn_charCurve`.
  * Lines 371–395 (`Lemma \ref{x-d-lm}`, `\eqref{lve-eq}`, `\eqref{x-d-es}`):
    `contDiff_charCurve_space`, `charVariationalCoeff`, `deriv_charCurve_space_eq_exp`, `x_d_lm`,
    `continuousOn_deriv_charCurve_space`, `hasDerivWithinAt_charCurve_initTime`.

## Formalization Notes

* In `main.tex` line 376 (`\eqref{lve-eq}`), the linear variational equation evaluates the factor
  `u^(a - 1) u_x` at `(t, x_±(s; t, x))` instead of `(s, x_±(s; t, x))`. The repaired identity is
  established in `Papers.arxiv_2203_08100.x_d_lm`, and
  `Papers.arxiv_2203_08100.counterexample_printed_lve_eq`
  disproves the printed formula for every `T > 0`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Characteristic Vector Field, Flows, and Basic Estimates -/

section CharacteristicFlow

/-- Characteristic velocity field `(τ, y) ↦ sign * u (τ, y) ^ a` from `\eqref{cc}`. -/
noncomputable def charField (a sign : ℝ) (u : ℝ × ℝ → ℝ) (τ y : ℝ) : ℝ :=
  sign * u (τ, y) ^ a
/-- Definitional unfolding of `charField`. -/
theorem charField_def (a sign : ℝ) (u : ℝ × ℝ → ℝ) (τ y : ℝ) :
    charField a sign u τ y = sign * u (τ, y) ^ a := by rw [charField]
/-- Characteristic curve `x_{sign}(s; t, x)` solving `\eqref{cc}` on `[0, T]` with `x(t) = x`. -/
noncomputable def charCurve (T a sign : ℝ) (u : ℝ × ℝ → ℝ) (s t x : ℝ) : ℝ :=
  ODE.nonautFlow (charField a sign u) 0 T t x s
/-- Definitional unfolding of `charCurve`. -/
theorem charCurve_def (T a sign : ℝ) (u : ℝ × ℝ → ℝ) (s t x : ℝ) :
    charCurve T a sign u s t x = ODE.nonautFlow (charField a sign u) 0 T t x s := by rw [charCurve]
/-- Forward characteristic curve `x_+(s; t, x)` with `sign = 1`. -/
noncomputable def charPlus (T a : ℝ) (u : ℝ × ℝ → ℝ) (s t x : ℝ) : ℝ :=
  charCurve T a 1 u s t x
/-- Definitional unfolding of `charPlus`. -/
theorem charPlus_def (T a : ℝ) (u : ℝ × ℝ → ℝ) (s t x : ℝ) :
    charPlus T a u s t x = charCurve T a 1 u s t x := by rw [charPlus]
/-- Backward characteristic curve `x_-(s; t, x)` with `sign = -1`. -/
noncomputable def charMinus (T a : ℝ) (u : ℝ × ℝ → ℝ) (s t x : ℝ) : ℝ :=
  charCurve T a (-1) u s t x
/-- Definitional unfolding of `charMinus`. -/
theorem charMinus_def (T a : ℝ) (u : ℝ × ℝ → ℝ) (s t x : ℝ) :
    charMinus T a u s t x = charCurve T a (-1) u s t x := by rw [charMinus]
/-- Coefficient `sign * a * u (σ, y) ^ (a - 1) * spaceDeriv u (σ, y)` of the spatial
variational equation along characteristics. -/
noncomputable def charVariationalCoeff (a sign : ℝ) (u : ℝ × ℝ → ℝ) (σ y : ℝ) : ℝ :=
  sign * a * u (σ, y) ^ (a - 1) * spaceDeriv u (σ, y)
/-- Definitional unfolding of `charVariationalCoeff`. -/
theorem charVariationalCoeff_def (a sign : ℝ) (u : ℝ × ℝ → ℝ) (σ y : ℝ) :
    charVariationalCoeff a sign u σ y = sign * a * u (σ, y) ^ (a - 1) * spaceDeriv u (σ, y) := by
  rw [charVariationalCoeff]
@[simp, grind =]
theorem charVariationalCoeff_zero (sign : ℝ) (u : ℝ × ℝ → ℝ) (σ y : ℝ) :
    charVariationalCoeff 0 sign u σ y = 0 := by simp [charVariationalCoeff_def]
private lemma u_pos_of_bnd {T α A₀ A₁ : ℝ} {u : ℝ × ℝ → ℝ} (hA₀ : 0 < A₀)
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) : 0 < u (t, x) :=
  lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hu_bnd t ht x).1

private lemma charField_continuousOn {T α A₀ A₁ : ℝ} {u : ℝ × ℝ → ℝ} (a sign : ℝ)
    (hA₀ : 0 < A₀) (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁) :
    ContinuousOn (uncurry (charField a sign u)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ u p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu_cd.continuousOn.rpow_const fun p hp ↦ Or.inl (u_pos_of_bnd hA₀ hu_bnd hp.1 p.2).ne'
  exact ((continuousOn_const (c := sign)).mul hpow).congr fun p _ ↦ by simp [charField_def, uncurry]

private lemma hasDerivAt_charField_space {T α A₀ A₁ : ℝ} {u : ℝ × ℝ → ℝ} (a sign : ℝ)
    (hA₀ : 0 < A₀) (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (y : ℝ) :
    HasDerivAt (fun z ↦ charField a sign u τ z) (charVariationalCoeff a sign u τ y) y := by
  have hrpow := Real.hasDerivAt_rpow_const (p := a) (Or.inl (u_pos_of_bnd hA₀ hu_bnd hτ y).ne')
  refine ((hrpow.comp y (ContDiffOn.hasDerivAt_spaceDeriv hu_cd hτ (x := y))).const_mul
    sign).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  simp [charVariationalCoeff_def]; ring

private lemma abs_charVariationalCoeff_le {T a α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ} (sign : ℝ)
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (y : ℝ) :
    |charVariationalCoeff a sign u τ y| ≤ |sign| * a * A₂ / A₀ := by
  have hupos : 0 < u (τ, y) := u_pos_of_bnd hA₀ hu_bnd hτ y
  have hjb_pos : 0 < japaneseBracket y ^ (-α) := japaneseBracket_rpow_pos y (-α)
  rw [charVariationalCoeff_def, show u (τ, y) ^ (a - 1) = u (τ, y) ^ a / u (τ, y) by
    rw [Real.rpow_sub hupos, Real.rpow_one]]
  rw [show |sign * a * (u (τ, y) ^ a / u (τ, y)) * spaceDeriv u (τ, y)| =
      |sign| * a * (u (τ, y) ^ a * |spaceDeriv u (τ, y)|) / u (τ, y) by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg ha,
      abs_of_pos (Real.rpow_pos_of_pos hupos a), abs_of_pos hupos]; ring]
  have hnum := mul_le_mul_of_nonneg_left (hu_grad τ hτ y) (mul_nonneg (abs_nonneg sign) ha)
  have hquot := div_le_div₀ (by positivity) hnum (mul_pos hA₀ hjb_pos) (hu_bnd τ hτ y).1
  refine hquot.trans_eq ?_; field_simp [hjb_pos.ne', hA₀.ne']

private lemma charField_lipschitz {T a α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ} (sign : ℝ)
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) (y₁ y₂ : ℝ) :
    ‖charField a sign u τ y₁ - charField a sign u τ y₂‖ ≤
      (|sign| * a * A₂ / A₀) * ‖y₁ - y₂‖ := by
  have hd : ∀ y : ℝ, HasDerivAt (fun z ↦ charField a sign u τ z)
      (charVariationalCoeff a sign u τ y) y := fun y ↦
    hasDerivAt_charField_space a sign hA₀ hu_cd hu_bnd hτ y
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ (hd y).differentiableAt)
    (fun y _ ↦ by
      rw [(hd y).deriv, Real.norm_eq_abs]
      exact abs_charVariationalCoeff_le sign ha hA₀ hA₂ hu_bnd hu_grad hτ y)
    (mem_univ y₂) (mem_univ y₁)

/-- Initial condition `x_±(t; t, x) = x` for `t ∈ [0, T]`. -/
@[simp, grind =]
theorem charCurve_init {T a sign : ℝ} {u : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    charCurve T a sign u t t x = x := by
  rw [charCurve_def]; exact ODE.nonautFlow_init (charField a sign u) ht x

/-- Integral characterization `x_±(s; t, x) = x + sign * ∫ τ in t..s, u (τ, x_±(τ; t, x)) ^ a`
for `s, t ∈ [0, T]`. -/
theorem charCurve_eq_integral {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    charCurve T a sign u s t x = x + sign * ∫ τ in t..s, u (τ, charCurve T a sign u τ t x) ^ a := by
  rw [charCurve_def, ODE.nonautFlow_eq_integral ht (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
    (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad) x hs]
  congr 1; simp only [charField_def, charCurve_def, intervalIntegral.integral_const_mul]

/-- Within-interval ODE derivative `(d/ds) x_±(s; t, x) = sign * u (s, x_±(s; t, x)) ^ a` on
`[0, T]` (`\eqref{cc}`). -/
theorem hasDerivWithinAt_charCurve {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun σ ↦ charCurve T a sign u σ t x)
      (sign * u (s, charCurve T a sign u s t x) ^ a) (Set.Icc 0 T) s := by
  simpa only [charCurve_def, charField_def] using ODE.hasDerivWithinAt_nonautFlow ht
    (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
    (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad) x hs

/-- Cocycle (groupoid) law `x_±(r; s, x_±(s; t, x)) = x_±(r; t, x)` on `[0, T]`. -/
theorem charCurve_comp {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {r s t : ℝ} (hr : r ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    charCurve T a sign u r s (charCurve T a sign u s t x) = charCurve T a sign u r t x := by
  simp only [charCurve_def]
  exact ODE.nonautFlow_comp ht hs hr (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
    (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad) x

/-- Uniqueness on `[0, T]` for solutions of the characteristic ODE `\eqref{cc}` with initial value
`γ t = x`. -/
theorem eq_charCurve_of_hasDerivWithinAt {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_init : γ t = x)
    (hγ_deriv : ∀ σ ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (sign * u (σ, γ σ) ^ a) (Set.Icc 0 T) σ) :
    EqOn γ (fun σ ↦ charCurve T a sign u σ t x) (Set.Icc 0 T) := by
  intro σ hσ; dsimp only; rw [charCurve_def]
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt ht (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
    (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad) hγ_cont hγ_init
    (fun r hr ↦ by simpa only [charField_def] using hγ_deriv r hr) hσ

/-- Excursion bound `\eqref{x-es}`: `|x_±(s; t, x) - x| ≤ |sign| * A₁ ^ a * |t - s|` for
`s, t ∈ [0, T]`. -/
theorem abs_charCurve_sub_le {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |charCurve T a sign u s t x - x| ≤ |sign| * A₁ ^ a * |t - s| := by
  rw [charCurve_eq_integral ha hA₀ hA₂ hu_cd hu_bnd hu_grad hs ht x, add_sub_cancel_left, abs_mul]
  have hle : ∀ τ ∈ Set.uIoc t s, ‖u (τ, charCurve T a sign u τ t x) ^ a‖ ≤ A₁ ^ a := fun τ hτ ↦ by
    have hτ_mem : τ ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ht hs (Set.uIoc_subset_uIcc hτ)
    have hpos := u_pos_of_bnd hA₀ hu_bnd hτ_mem (charCurve T a sign u τ t x)
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos a)]
    exact Real.rpow_le_rpow hpos.le (hu_bnd τ hτ_mem _).2 ha
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [Real.norm_eq_abs, abs_sub_comm] at hint
  exact (mul_le_mul_of_nonneg_left hint (abs_nonneg sign)).trans_eq (by ring)

/-- Two-sided excursion interval `\eqref{x-es}` for `|sign| ≤ 1` (`charPlus` and `charMinus`). -/
theorem charCurve_between {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hsign : |sign| ≤ 1)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    x - A₁ ^ a * |t - s| ≤ charCurve T a sign u s t x ∧
      charCurve T a sign u s t x ≤ x + A₁ ^ a * |t - s| := by
  have hA1_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg
    ((u_pos_of_bnd hA₀ hu_bnd ht x).le.trans (hu_bnd t ht x).2) a
  have h2 : |charCurve T a sign u s t x - x| ≤ A₁ ^ a * |t - s| :=
    (abs_charCurve_sub_le ha hA₀ hA₂ hu_cd hu_bnd hu_grad hs ht x (sign := sign)).trans
      (by calc |sign| * A₁ ^ a * |t - s| ≤ 1 * A₁ ^ a * |t - s| := by gcongr
        _ = A₁ ^ a * |t - s| := by ring)
  rw [abs_le] at h2; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- Grönwall perturbation comparison between characteristic curves of `u₁` and `u₂` on a compact
spatial interval `[-R, R]` containing all excursions from `x`. -/
theorem dist_charCurve_le_of_pert {T a sign α A₀ A₁ A₂ R δ : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu₁_cd : ContDiffOn ℝ 1 u₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hu₁_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u₁ (t, x) ∧ u₁ (t, x) ≤ A₁)
    (hu₁_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u₁ (t, x) ^ a * |spaceDeriv u₁ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hu₂_cd : ContDiffOn ℝ 1 u₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hu₂_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u₂ (t, x) ∧ u₂ (t, x) ≤ A₁)
    (hu₂_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u₂ (t, x) ^ a * |spaceDeriv u₂ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t x : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    (hR : |x| + |sign| * A₁ ^ a * T ≤ R)
    (hδ : ∀ τ ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (-R) R, |u₁ (τ, y) - u₂ (τ, y)| ≤ δ) :
    |charCurve T a sign u₁ s t x - charCurve T a sign u₂ s t x| ≤
      |sign| * a * max ((A₀ * japaneseBracket R ^ (-α)) ^ (a - 1)) (A₁ ^ (a - 1)) * δ *
        |s - t| * Real.exp (|sign| * a * A₂ / A₀ * |s - t|) := by
  let γ₁ : ℝ → ℝ := fun τ ↦ charCurve T a sign u₁ τ t x
  let γ₂ : ℝ → ℝ := fun τ ↦ charCurve T a sign u₂ τ t x
  let m : ℝ := A₀ * japaneseBracket R ^ (-α)
  let M : ℝ := max (m ^ (a - 1)) (A₁ ^ (a - 1))
  let K : ℝ := |sign| * a * A₂ / A₀
  let ε : ℝ := |sign| * a * M * δ
  have hm_pos : 0 < m := mul_pos hA₀ (japaneseBracket_rpow_pos R (-α))
  have hA1_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg
    ((u_pos_of_bnd hA₀ hu₁_bnd ht x).le.trans (hu₁_bnd t ht x).2) a
  have hR_nn : 0 ≤ R := le_trans (add_nonneg (abs_nonneg x)
    (mul_nonneg (mul_nonneg (abs_nonneg sign) hA1_nn) (ht.1.trans ht.2))) hR
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans
    (hδ 0 ⟨le_rfl, ht.1.trans ht.2⟩ 0 ⟨by linarith, hR_nn⟩)
  have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg hm_pos.le (a - 1)) (le_max_left _ _)
  have hpow_diff : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Set.Icc m A₁ → θ₂ ∈ Set.Icc m A₁ →
      |θ₁ ^ a - θ₂ ^ a| ≤ a * M * |θ₁ - θ₂| := fun {θ₁ θ₂} hθ₁ hθ₂ ↦ by
    have hd : ∀ θ ∈ Set.Icc m A₁,
        HasDerivWithinAt (fun z : ℝ ↦ z ^ a) (a * θ ^ (a - 1)) (Set.Icc m A₁) θ := fun θ hθ ↦
      (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos hθ.1).ne')).hasDerivWithinAt
    have hbd : ∀ θ ∈ Set.Icc m A₁, ‖a * θ ^ (a - 1)‖ ≤ a * M := fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le hm_pos hθ.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha,
        abs_of_pos (Real.rpow_pos_of_pos hθ_pos (a - 1))]
      refine mul_le_mul_of_nonneg_left ?_ ha
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (Real.rpow_le_rpow hθ_pos.le hθ.2 (sub_nonneg.mpr ha1)).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hm_pos hθ.1 (sub_nonpos.mpr ha1.le)).trans
          (le_max_left _ _)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc m A₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hθ₂ hθ₁
  have hγ₂_mem : ∀ τ ∈ Set.Icc 0 T, γ₂ τ ∈ Set.Icc (-R) R := fun τ hτ ↦ by
    have hex : |γ₂ τ - x| ≤ |sign| * A₁ ^ a * |t - τ| :=
      abs_charCurve_sub_le ha hA₀ hA₂ hu₂_cd hu₂_bnd hu₂_grad hτ ht x (sign := sign)
    have htd : |t - τ| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1, ht.2, hτ.1, hτ.2], by linarith [ht.1, ht.2, hτ.1, hτ.2]⟩
    have htri : |γ₂ τ| ≤ |γ₂ τ - x| + |x| := by
      simpa only [sub_add_cancel] using abs_add_le (γ₂ τ - x) x
    exact abs_le.mp <| calc |γ₂ τ| ≤ |γ₂ τ - x| + |x| := htri
      _ ≤ |sign| * A₁ ^ a * |t - τ| + |x| := by linarith
      _ ≤ |sign| * A₁ ^ a * T + |x| :=
          add_le_add (mul_le_mul_of_nonneg_left htd (mul_nonneg (abs_nonneg sign) hA1_nn)) le_rfl
      _ ≤ R := by linarith
  have h_low : ∀ y ∈ Set.Icc (-R) R, m ≤ A₀ * japaneseBracket y ^ (-α) := fun y hy ↦ by
    have hjb_le : japaneseBracket y ≤ japaneseBracket R := by
      rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
      exact Real.sqrt_le_sqrt (by
        have hsq : y ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
        linarith)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hjb_le (neg_nonpos.mpr hα)) hA₀.le
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ γ₁ τ - γ₂ τ)
    (f' := fun τ ↦ charField a sign u₁ τ (γ₁ τ) - charField a sign u₂ τ (γ₂ τ))
    (δ := 0) (K := K) (ε := ε) ht
    ((ODE.continuousOn_nonautFlow ht (charField_continuousOn a sign hA₀ hu₁_cd hu₁_bnd)
      (charField_lipschitz sign ha hA₀ hA₂ hu₁_cd hu₁_bnd hu₁_grad) x).sub
      (ODE.continuousOn_nonautFlow ht (charField_continuousOn a sign hA₀ hu₂_cd hu₂_bnd)
        (charField_lipschitz sign ha hA₀ hA₂ hu₂_cd hu₂_bnd hu₂_grad) x))
    (fun τ hτ ↦ (ODE.hasDerivAt_nonautFlow ht (charField_continuousOn a sign hA₀ hu₁_cd hu₁_bnd)
      (charField_lipschitz sign ha hA₀ hA₂ hu₁_cd hu₁_bnd hu₁_grad) x hτ).sub
      (ODE.hasDerivAt_nonautFlow ht (charField_continuousOn a sign hA₀ hu₂_cd hu₂_bnd)
        (charField_lipschitz sign ha hA₀ hA₂ hu₂_cd hu₂_bnd hu₂_grad) x hτ))
    (by simp [γ₁, γ₂, charCurve_init ht]) (fun τ hτ ↦ by
      have hτ_icc : τ ∈ Set.Icc 0 T := Ioo_subset_Icc_self hτ
      have hsplit : charField a sign u₁ τ (γ₁ τ) - charField a sign u₂ τ (γ₂ τ) =
          (charField a sign u₁ τ (γ₁ τ) - charField a sign u₁ τ (γ₂ τ)) +
            (charField a sign u₁ τ (γ₂ τ) - charField a sign u₂ τ (γ₂ τ)) := by ring
      have h1 : ‖charField a sign u₁ τ (γ₁ τ) - charField a sign u₁ τ (γ₂ τ)‖ ≤ K * ‖γ₁ τ - γ₂ τ‖ :=
        charField_lipschitz sign ha hA₀ hA₂ hu₁_cd hu₁_bnd hu₁_grad τ hτ_icc (γ₁ τ) (γ₂ τ)
      have h2_mem := hγ₂_mem τ hτ_icc
      have hm_le := h_low (γ₂ τ) h2_mem
      have h2 : ‖charField a sign u₁ τ (γ₂ τ) - charField a sign u₂ τ (γ₂ τ)‖ ≤ ε := by
        rw [Real.norm_eq_abs, charField_def, charField_def, ← mul_sub, abs_mul]
        calc |sign| * |u₁ (τ, γ₂ τ) ^ a - u₂ (τ, γ₂ τ) ^ a|
            ≤ |sign| * (a * M * |u₁ (τ, γ₂ τ) - u₂ (τ, γ₂ τ)|) :=
              mul_le_mul_of_nonneg_left (hpow_diff
                ⟨hm_le.trans (hu₁_bnd τ hτ_icc _).1, (hu₁_bnd τ hτ_icc _).2⟩
                ⟨hm_le.trans (hu₂_bnd τ hτ_icc _).1, (hu₂_bnd τ hτ_icc _).2⟩) (abs_nonneg sign)
          _ ≤ |sign| * (a * M * δ) := by gcongr; exact hδ τ hτ_icc (γ₂ τ) h2_mem
          _ = ε := by dsimp only [ε]; ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)) s hs
  rw [Real.norm_eq_abs] at hgr
  exact hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity) (by positivity))

end CharacteristicFlow

/-! ### 2. Uniform Lipschitz Continuity (`Lemma \ref{lip-x-lm}`) and Joint Continuity -/

section LipschitzAndContinuity

/-- General exponential Lipschitz estimate for characteristic curves on `[0, T]`:
`|x_±(t₃; t₁, x₁) - x_±(t₄; t₂, x₂)| ≤ exp (|sign| * a * A₂ / A₀ * T) *
(|x₁ - x₂| + |sign| * A₁ ^ a * |t₁ - t₂|) + |sign| * A₁ ^ a * |t₃ - t₄|`. -/
theorem lip_x_lm_general {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {t₁ t₂ t₃ t₄ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (ht₃ : t₃ ∈ Set.Icc 0 T) (ht₄ : t₄ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    |charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₄ t₂ x₂| ≤
      Real.exp (|sign| * a * A₂ / A₀ * T) * (|x₁ - x₂| + |sign| * A₁ ^ a * |t₁ - t₂|) +
        |sign| * A₁ ^ a * |t₃ - t₄| := by
  let K : ℝ := |sign| * a * A₂ / A₀
  have hK_nn : 0 ≤ K := by positivity
  have hfirst : |charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₃ t₂ x₂| ≤
      Real.exp (K * T) * (|x₁ - x₂| + |sign| * A₁ ^ a * |t₁ - t₂|) := by
    rw [← charCurve_comp ha hA₀ hA₂ hu_cd hu_bnd hu_grad ht₃ ht₂ ht₁ x₁]
    have hdist := ODE.dist_nonautFlow_self_le ht₂ ht₃
      (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
      (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad)
      (charCurve T a sign u t₂ t₁ x₁) x₂
    simp only [Real.dist_eq, ← charCurve_def] at hdist
    have hex := abs_charCurve_sub_le ha hA₀ hA₂ hu_cd hu_bnd hu_grad ht₂ ht₁ x₁ (sign := sign)
    have htri : |charCurve T a sign u t₂ t₁ x₁ - x₂| ≤
        |charCurve T a sign u t₂ t₁ x₁ - x₁| + |x₁ - x₂| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (charCurve T a sign u t₂ t₁ x₁ - x₁) (x₁ - x₂)
    have ht32 : |t₃ - t₂| ≤ T := abs_le.mpr ⟨by linarith [ht₃.1, ht₂.2], by linarith [ht₃.2, ht₂.1]⟩
    have hA1_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg
      ((u_pos_of_bnd hA₀ hu_bnd ht₁ x₁).le.trans (hu_bnd t₁ ht₁ x₁).2) a
    calc |charCurve T a sign u t₃ t₂ (charCurve T a sign u t₂ t₁ x₁) -
            charCurve T a sign u t₃ t₂ x₂|
        ≤ |charCurve T a sign u t₂ t₁ x₁ - x₂| * Real.exp (K * |t₃ - t₂|) := hdist
      _ ≤ (|x₁ - x₂| + |sign| * A₁ ^ a * |t₁ - t₂|) * Real.exp (K * T) := mul_le_mul
          (by linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht32 hK_nn))
          (Real.exp_pos _).le (by positivity)
      _ = Real.exp (K * T) * (|x₁ - x₂| + |sign| * A₁ ^ a * |t₁ - t₂|) := by ring
  have hsecond : |charCurve T a sign u t₃ t₂ x₂ - charCurve T a sign u t₄ t₂ x₂| ≤
      |sign| * A₁ ^ a * |t₃ - t₄| := by
    rw [← charCurve_comp ha hA₀ hA₂ hu_cd hu_bnd hu_grad ht₃ ht₄ ht₂ x₂]
    simpa only [abs_sub_comm t₄ t₃] using
      abs_charCurve_sub_le ha hA₀ hA₂ hu_cd hu_bnd hu_grad ht₃ ht₄ (charCurve T a sign u t₄ t₂ x₂)
  have htri_all : |charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₄ t₂ x₂| ≤
      |charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₃ t₂ x₂| +
        |charCurve T a sign u t₃ t₂ x₂ - charCurve T a sign u t₄ t₂ x₂| := by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₃ t₂ x₂)
      (charCurve T a sign u t₃ t₂ x₂ - charCurve T a sign u t₄ t₂ x₂)
  exact htri_all.trans (add_le_add hfirst hsecond)

/-- **Lemma `\ref{lip-x-lm}`** (`\eqref{lip-x}`): when `|sign| ≤ 1` and
`(|sign| * a * A₂ / A₀) * T ≤ Real.log 2`, characteristic curves satisfy
`|x_±(t₃; t₁, x₁) - x_±(t₄; t₂, x₂)| ≤ 3 * (1 + A₁ ^ a) * (|x₁ - x₂| + |t₁ - t₂| + |t₃ - t₄|)`. -/
theorem lip_x_lm {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hsign : |sign| ≤ 1)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hT_small : |sign| * a * A₂ / A₀ * T ≤ Real.log 2)
    {t₁ t₂ t₃ t₄ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (ht₃ : t₃ ∈ Set.Icc 0 T) (ht₄ : t₄ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    |charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₄ t₂ x₂| ≤
      3 * (1 + A₁ ^ a) * (|x₁ - x₂| + |t₁ - t₂| + |t₃ - t₄|) := by
  have hgen := lip_x_lm_general ha hA₀ hA₂ hu_cd hu_bnd hu_grad ht₁ ht₂ ht₃ ht₄ x₁ x₂
    (sign := sign)
  have hexp2 : Real.exp (|sign| * a * A₂ / A₀ * T) ≤ 2 :=
    (Real.exp_le_exp.mpr hT_small).trans_eq (Real.exp_log two_pos)
  have hA1_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg
    ((u_pos_of_bnd hA₀ hu_bnd ht₁ x₁).le.trans (hu_bnd t₁ ht₁ x₁).2) a
  have hsign_A1 : |sign| * A₁ ^ a ≤ 1 + A₁ ^ a := by nlinarith
  have h1_le : (1 : ℝ) ≤ 1 + A₁ ^ a := by linarith
  have h1 : 0 ≤ (1 + A₁ ^ a) * |x₁ - x₂| := by positivity
  have h2 : 0 ≤ (1 + A₁ ^ a) * |t₁ - t₂| := by positivity
  have h3 : 0 ≤ (1 + A₁ ^ a) * |t₃ - t₄| := by positivity
  calc |charCurve T a sign u t₃ t₁ x₁ - charCurve T a sign u t₄ t₂ x₂|
      ≤ Real.exp (|sign| * a * A₂ / A₀ * T) * (|x₁ - x₂| + |sign| * A₁ ^ a * |t₁ - t₂|) +
          |sign| * A₁ ^ a * |t₃ - t₄| := hgen
    _ ≤ 2 * (|x₁ - x₂| + (1 + A₁ ^ a) * |t₁ - t₂|) + (1 + A₁ ^ a) * |t₃ - t₄| := by gcongr
    _ ≤ 2 * ((1 + A₁ ^ a) * |x₁ - x₂| + (1 + A₁ ^ a) * |t₁ - t₂|) +
          (1 + A₁ ^ a) * |t₃ - t₄| := by gcongr; exact le_mul_of_one_le_left (abs_nonneg _) h1_le
    _ ≤ 3 * (1 + A₁ ^ a) * (|x₁ - x₂| + |t₁ - t₂| + |t₃ - t₄|) := by linarith

/-- Joint space-time continuity of `(s, t, x) ↦ x_±(s; t, x)` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_charCurve {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ charCurve T a sign u p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨s₀, t₀, x₀⟩ ⟨hs₀, ht₀, _⟩ ε hε
  let E : ℝ := Real.exp (|sign| * a * A₂ / A₀ * T)
  let M : ℝ := |sign| * A₁ ^ a
  let L : ℝ := E * (1 + M) + M
  have hE_pos : 0 < E := Real.exp_pos _
  have hA1_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg
    ((u_pos_of_bnd hA₀ hu_bnd ht₀ x₀).le.trans (hu_bnd t₀ ht₀ x₀).2) a
  have hM_nn : 0 ≤ M := mul_nonneg (abs_nonneg sign) hA1_nn
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨ε / (L + 1), div_pos hε (by positivity), ?_⟩
  rintro ⟨s, t, x⟩ ⟨hs, ht, _⟩ hdist
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
  rcases hdist with ⟨hds, hdt, hdx⟩
  have hlip := lip_x_lm_general ha hA₀ hA₂ hu_cd hu_bnd hu_grad ht ht₀ hs hs₀ x x₀ (sign := sign)
  rw [Real.dist_eq]
  have hL1 : 0 < L + 1 := by linarith
  calc |charCurve T a sign u s t x - charCurve T a sign u s₀ t₀ x₀|
      ≤ E * (|x - x₀| + M * |t - t₀|) + M * |s - s₀| := hlip
    _ ≤ E * (ε / (L + 1) + M * (ε / (L + 1))) + M * (ε / (L + 1)) := by gcongr
    _ = L * (ε / (L + 1)) := by dsimp [L]; ring
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL1)
    _ = ε := by field_simp [hL1.ne']

end LipschitzAndContinuity

/-! ### 3. Spatial Variational Derivative (`Lemma \ref{x-d-lm}`) and Initial-Time Derivative -/

section SpatialVariational

private lemma continuousOn_charVariationalCoeff {T α A₀ A₁ : ℝ} {u : ℝ × ℝ → ℝ} (a sign : ℝ)
    (hT : 0 < T) (hA₀ : 0 < A₀) (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁) :
    ContinuousOn (uncurry (charVariationalCoeff a sign u)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hux : ContinuousOn (spaceDeriv u) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hu_cd hT (m := 0)).continuousOn
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ u p ^ (a - 1)) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu_cd.continuousOn.rpow_const fun p hp ↦ Or.inl (u_pos_of_bnd hA₀ hu_bnd hp.1 p.2).ne'
  exact (((continuousOn_const (c := sign * a)).mul hpow).mul hux).congr fun p _ ↦ by
    simp [charVariationalCoeff_def, uncurry, mul_assoc]

private lemma charField_contDiff_iter {T α A₀ A₁ : ℝ} {u : ℝ × ℝ → ℝ} (a sign : ℝ)
    (hT : 0 < T) (hA₀ : 0 < A₀) (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁) :
    (∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((0 : ℕ∞) + 1) (charField a sign u τ)) ∧
    (∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k (charField a sign u p.1) p.2)
        (Set.Icc 0 T ×ˢ Set.univ)) := by
  have hcoeff := continuousOn_charVariationalCoeff a sign hT hA₀ hu_cd hu_bnd
  refine ⟨fun τ hτ ↦ ?_, fun k hk ↦ ?_⟩
  · have hu_slice := contDiffOn_univ.mp (hu_cd.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      fun y _ ↦ ⟨hτ, mem_univ y⟩)
    have hpow := hu_slice.rpow_const_of_ne (p := a) fun y ↦ (u_pos_of_bnd hA₀ hu_bnd hτ y).ne'
    rw [show charField a sign u τ = fun y ↦ sign * u (τ, y) ^ a from
      funext (charField_def a sign u τ), WithTop.coe_zero, zero_add]
    exact contDiff_const.mul hpow
  · have hk1 : k ≤ 1 := by exact_mod_cast (by simpa using hk : (k : ℕ∞) ≤ (1 : ℕ))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · have h0 : ContinuousOn (fun p : ℝ × ℝ ↦ (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm
          (charField a sign u p.1 p.2)) (Set.Icc 0 T ×ˢ Set.univ) :=
        (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.toContinuousLinearEquiv.continuous
          |>.comp_continuousOn (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
      exact h0.congr fun p _ ↦ by rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    · have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm
          (ContinuousLinearMap.toSpanSingleton ℝ (charVariationalCoeff a sign u p.1 p.2)))
          (Set.Icc 0 T ×ˢ Set.univ) :=
        ((continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm.toContinuousLinearEquiv.continuous.comp
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous).comp_continuousOn
          hcoeff
      refine h1.congr fun p hp ↦ ContinuousMultilinearMap.ext fun m ↦ ?_
      have hfd := (hasDerivAt_charField_space a sign hA₀ hu_cd hu_bnd hp.1 p.2).hasFDerivAt.fderiv
      simp [iteratedFDeriv_one_apply, hfd, smul_eq_mul]

private lemma eqOn_const_of_deriv_eq_zero_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_deriv : ∀ σ ∈ Set.Ioo 0 T, HasDerivAt f 0 σ)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) : f s = f t := by
  have hioo : ∀ r ∈ Set.Ioo 0 T, f r = f ((0 + T) / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 T).isPreconnected
      (fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hf_deriv z hz).deriv) hr ⟨by linarith, by linarith⟩
  have hconst : ∀ r ∈ Set.Icc 0 T, f r = f ((0 + T) / 2) := fun r hr ↦ by
    have hclo : r ∈ closure (Set.Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact hr
    have : (𝓝[Set.Ioo 0 T] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclo
    exact tendsto_nhds_unique ((hf_cont r hr).mono Ioo_subset_Icc_self)
      ((tendsto_const_nhds (x := f ((0 + T) / 2))).congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ (hioo z hz).symm))
  rw [hconst s hs, hconst t ht]

/-- Spatial `C¹` regularity `y ↦ x_±(s; t, y)` for `s, t ∈ [0, T]`. -/
theorem contDiff_charCurve_space {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ 1 (fun y ↦ charCurve T a sign u s t y) := by
  obtain ⟨hF_smooth, hF_iter⟩ := charField_contDiff_iter a sign hT hA₀ hu_cd hu_bnd
  have hcd := ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht hs hF_smooth hF_iter
    (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad)
  simpa only [WithTop.coe_zero, zero_add, ← charCurve_def] using hcd

/-- Closed-form exponential representation for the spatial derivative of characteristic curves:
`∂_x x_±(s; t, x) = exp (∫ σ in t..s, charVariationalCoeff a sign u σ (x_±(σ; t, x)))`. -/
theorem deriv_charCurve_space_eq_exp {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ charCurve T a sign u s t y) x =
      Real.exp (∫ σ in t..s, charVariationalCoeff a sign u σ (charCurve T a sign u σ t x)) := by
  obtain ⟨hF_smooth, hF_iter⟩ := charField_contDiff_iter a sign hT hA₀ hu_cd hu_bnd
  have hF_cont := charField_continuousOn a sign hA₀ hu_cd hu_bnd
  have hF_lip := charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad
  let Φ : ℝ → C(Set.Icc 0 T, ℝ) := fun y ↦
    ⟨fun σ : Set.Icc 0 T ↦ ODE.nonautFlow (charField a sign u) 0 T t y σ,
      (ODE.continuousOn_nonautFlow ht hF_cont hF_lip y).comp_continuous
        continuous_subtype_val fun σ ↦ σ.2⟩
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    simpa only [WithTop.coe_zero, zero_add] using
      ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht hF_cont hF_smooth hF_iter hF_lip
  have hΦ_diff : ∀ y : ℝ, DifferentiableAt ℝ Φ y := fun y ↦ hΦ_cd.differentiable one_ne_zero y
  have hdΦ_cont : Continuous (fun y : ℝ ↦ deriv Φ y) :=
    (ContinuousLinearMap.apply ℝ C(Set.Icc 0 T, ℝ) (1 : ℝ)).continuous.comp
      (hΦ_cd.continuous_fderiv one_ne_zero)
  have hderiv_eval : ∀ (σ : Set.Icc 0 T) (y : ℝ),
      deriv (fun z ↦ charCurve T a sign u (σ : ℝ) t z) y = (deriv Φ y) σ := fun σ y ↦ by
    simp_rw [charCurve_def]
    exact ((ContinuousMap.evalCLM (R := ℝ) σ).hasFDerivAt.comp_hasDerivAt y
      (hΦ_diff y).hasDerivAt).deriv
  have hderiv_joint_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun z ↦ charCurve T a sign u p.1 t z) p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨σ₀, y₀⟩ ⟨hσ₀, _⟩ ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hdΦ_cont.continuousAt (x := y₀))
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp
      ((deriv Φ y₀).continuous.continuousAt (x := ⟨σ₀, hσ₀⟩)) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨σ, y⟩ ⟨hσ, _⟩ hp ↦ ?_⟩
    simp only [Prod.dist_eq, lt_min_iff, max_lt_iff] at hp
    have ha1 : |(deriv Φ y) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ, hσ⟩| < ε / 2 := Real.dist_eq _ _ ▸
      (ContinuousMap.dist_apply_le_dist ⟨σ, hσ⟩).trans_lt (h1 hp.1.2)
    have ha2 : |(deriv Φ y₀) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ₀, hσ₀⟩| < ε / 2 :=
      Real.dist_eq _ _ ▸ h2 (show dist (⟨σ, hσ⟩ : Set.Icc 0 T) ⟨σ₀, hσ₀⟩ < δ₂ from hp.2.1)
    rw [hderiv_eval ⟨σ, hσ⟩ y, hderiv_eval ⟨σ₀, hσ₀⟩ y₀, Real.dist_eq]
    have htri : |(deriv Φ y) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ₀, hσ₀⟩| ≤
        |(deriv Φ y) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ, hσ⟩| +
          |(deriv Φ y₀) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ₀, hσ₀⟩| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        ((deriv Φ y) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ, hσ⟩)
        ((deriv Φ y₀) ⟨σ, hσ⟩ - (deriv Φ y₀) ⟨σ₀, hσ₀⟩)
    linarith
  let c : ℝ → ℝ := fun σ ↦ charVariationalCoeff a sign u σ (charCurve T a sign u σ t x)
  let w : ℝ → ℝ := fun σ ↦ deriv (fun z ↦ charCurve T a sign u σ t z) x
  have hchar_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a sign u p.1 t p.2)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_charCurve ha hA₀ hA₂ hu_cd hu_bnd hu_grad (sign := sign)).comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, ht, mem_univ _⟩
  have hcoeff_cont := continuousOn_charVariationalCoeff a sign hT hA₀ hu_cd hu_bnd
  have hc_cont : ContinuousOn c (Set.Icc 0 T) := hcoeff_cont.comp
    (continuousOn_id.prodMk (hchar_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun σ hσ ↦ ⟨hσ, mem_univ _⟩)) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    hderiv_joint_cont.comp (continuousOn_id.prodMk continuousOn_const) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hw_int : ∀ σ ∈ Set.Icc 0 T, w σ = 1 + ∫ τ in t..σ, c τ * w τ := fun σ hσ ↦ by
    let F : ℝ → ℝ → ℝ := fun τ y ↦ charField a sign u τ (charCurve T a sign u τ t y)
    let Ft : ℝ → ℝ → ℝ := fun τ y ↦
      charVariationalCoeff a sign u τ (charCurve T a sign u τ t y) *
        deriv (fun z ↦ charCurve T a sign u τ t z) y
    have hF_c : ContinuousOn (uncurry F) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      hF_cont.comp (continuousOn_fst.prodMk (hchar_cont.mono (prod_mono_right (subset_univ _))))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hFt_c : ContinuousOn (uncurry Ft) (Set.Icc 0 T ×ˢ Set.Icc (x - 1) (x + 1)) :=
      (hcoeff_cont.comp (continuousOn_fst.prodMk
        (hchar_cont.mono (prod_mono_right (subset_univ _)))) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul
        (hderiv_joint_cont.mono (prod_mono_right (subset_univ _)))
    have hderiv_y : ∀ τ ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (x - 1) (x + 1),
        HasDerivAt (fun z ↦ F τ z) (Ft τ y) y := fun τ hτ y _ ↦
      (hasDerivAt_charField_space a sign hA₀ hu_cd hu_bnd hτ (charCurve T a sign u τ t y)).comp y
        ((contDiff_charCurve_space hT ha hA₀ hA₂ hu_cd hu_bnd hu_grad
          hτ ht).differentiable one_ne_zero y).hasDerivAt
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (A := 0) (B := T) (δ := 1) (t₀ := x) (r := fun _ ↦ t) (s := fun _ ↦ σ) (r' := 0) (s' := 0)
      one_pos hF_c hFt_c hderiv_y (Eventually.of_forall fun _ ↦ ht)
      (Eventually.of_forall fun _ ↦ hσ) (hasDerivAt_const x t) (hasDerivAt_const x σ)
    have hsum : HasDerivAt (fun y ↦ y + ∫ τ in t..σ, F τ y)
        (1 + (F σ x * 0 - F t x * 0 + ∫ τ in t..σ, Ft τ x)) x := (hasDerivAt_id x).add hleib
    have heq_f : (fun y ↦ y + ∫ τ in t..σ, F τ y) = fun y ↦ charCurve T a sign u σ t y := by
      ext y; rw [charCurve_def]; exact (ODE.nonautFlow_eq_integral ht hF_cont hF_lip y hσ).symm
    rw [heq_f] at hsum; simpa [c, w, Ft] using hsum.deriv
  let E_int : ℝ → ℝ := fun σ ↦ ∫ τ in t..σ, c τ
  have hproj_eq (f : ℝ → ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
      ∫ τ in t..r, f τ = ∫ τ in t..r, f (projIcc 0 T hT.le τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [projIcc_of_mem hT.le (uIcc_subset_Icc ht hr hτ)]
  have hcw_proj : Continuous (fun τ ↦ c (projIcc 0 T hT.le τ) * w (projIcc 0 T hT.le τ)) :=
    (hc_cont.mul hw_cont).comp_continuous (continuous_subtype_val.comp (continuous_projIcc))
      fun τ ↦ (projIcc 0 T hT.le τ).2
  have hc_proj : Continuous (fun τ ↦ c (projIcc 0 T hT.le τ)) :=
    hc_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc))
      fun τ ↦ (projIcc 0 T hT.le τ).2
  have hw_deriv : ∀ σ ∈ Set.Ioo 0 T, HasDerivAt w (c σ * w σ) σ := fun σ hσ ↦ by
    have hprim := (hcw_proj.integral_hasStrictDerivAt t σ).hasDerivAt.const_add 1
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hσ)] at hprim
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hσ.1 hσ.2) fun r hr ↦ ?_)
    rw [hw_int r hr]; exact congrArg (1 + ·) (hproj_eq (fun τ ↦ c τ * w τ) hr)
  have hE_cont : ContinuousOn E_int (Set.Icc 0 T) :=
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hc_proj.intervalIntegrable a b) t).continuousOn.congr fun σ hσ ↦ hproj_eq c hσ
  have hE_deriv : ∀ σ ∈ Set.Ioo 0 T, HasDerivAt E_int (c σ) σ := fun σ hσ ↦ by
    have hprim := (hc_proj.integral_hasStrictDerivAt t σ).hasDerivAt
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hσ)] at hprim
    exact hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hσ.1 hσ.2) fun r hr ↦ hproj_eq c hr)
  let q : ℝ → ℝ := fun σ ↦ w σ * Real.exp (-E_int σ)
  have hqs : q s = q t := eqOn_const_of_deriv_eq_zero_Icc hT
    (hw_cont.mul (Real.continuous_exp.comp_continuousOn hE_cont.neg))
    (fun σ hσ ↦ ((hw_deriv σ hσ).mul (hE_deriv σ hσ).neg.exp).congr_deriv (by ring)) hs ht
  have hqt : q t = 1 := by
    have hwt : w t = 1 := by simpa only [intervalIntegral.integral_same, add_zero] using hw_int t ht
    simp [q, E_int, hwt]
  calc w s = q s * Real.exp (E_int s) := by
        simp only [q]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (E_int s) := by rw [hqs, hqt, one_mul]

/-- **Lemma `\ref{x-d-lm}`** (repaired `\eqref{lve-eq}` and `\eqref{x-d-es}`): along `[0, T]`,
`∂_x x_±(s; t, x)` solves the variational ODE at `s`, equals `1` at `s = t`, stays strictly
positive, and satisfies `|∂_x x_±(s; t, x)| ≤ exp (|sign| * a * A₂ / A₀ * |t - s|)`. -/
theorem x_d_lm {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun σ ↦ deriv (fun y ↦ charCurve T a sign u σ t y) x)
      (charVariationalCoeff a sign u s (charCurve T a sign u s t x) *
        deriv (fun y ↦ charCurve T a sign u s t y) x) (Set.Icc 0 T) s ∧
    deriv (fun y ↦ charCurve T a sign u t t y) x = 1 ∧
    0 < deriv (fun y ↦ charCurve T a sign u s t y) x ∧
    |deriv (fun y ↦ charCurve T a sign u s t y) x| ≤ Real.exp (|sign| * a * A₂ / A₀ * |t - s|) := by
  let c : ℝ → ℝ := fun σ ↦ charVariationalCoeff a sign u σ (charCurve T a sign u σ t x)
  have heq : ∀ σ ∈ Set.Icc 0 T,
      deriv (fun y ↦ charCurve T a sign u σ t y) x = Real.exp (∫ τ in t..σ, c τ) := fun σ hσ ↦
    deriv_charCurve_space_eq_exp hT ha hA₀ hA₂ hu_cd hu_bnd hu_grad hσ ht x
  have hc_cont : ContinuousOn c (Set.Icc 0 T) :=
    (continuousOn_charVariationalCoeff a sign hT hA₀ hu_cd hu_bnd).comp
      (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht
        (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
        (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad) x))
      fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hc_proj : Continuous (fun τ ↦ c (projIcc 0 T hT.le τ)) :=
    hc_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT.le)))
      fun τ ↦ (projIcc 0 T hT.le τ).2
  have hode : HasDerivWithinAt (fun σ ↦ deriv (fun y ↦ charCurve T a sign u σ t y) x)
      (c s * deriv (fun y ↦ charCurve T a sign u s t y) x) (Set.Icc 0 T) s := by
    have hprim := (hc_proj.integral_hasStrictDerivAt t s).hasDerivAt.exp
    rw [projIcc_of_mem hT.le hs] at hprim
    have hcongr : EqOn (fun σ ↦ Real.exp (∫ τ in t..σ, c (projIcc 0 T hT.le τ)))
        (fun σ ↦ deriv (fun y ↦ charCurve T a sign u σ t y) x) (Set.Icc 0 T) := fun σ hσ ↦ by
      dsimp only; rw [heq σ hσ]
      exact congrArg Real.exp (intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [projIcc_of_mem hT.le (uIcc_subset_Icc ht hσ hτ)])
    have hderiv_val : Real.exp (∫ τ in t..s, c (projIcc 0 T hT.le τ)) * c s =
        c s * deriv (fun y ↦ charCurve T a sign u s t y) x := by
      have hs_eq := hcongr hs; dsimp only at hs_eq; rw [hs_eq, mul_comm]
    exact (hprim.hasDerivWithinAt.congr (fun σ hσ ↦ (hcongr hσ).symm)
      (hcongr hs).symm).congr_deriv hderiv_val
  have hpos : 0 < deriv (fun y ↦ charCurve T a sign u s t y) x := by
    rw [heq s hs]; exact Real.exp_pos _
  refine ⟨hode, by rw [heq t ht, intervalIntegral.integral_same, Real.exp_zero], hpos, ?_⟩
  rw [abs_of_pos hpos, heq s hs]
  have hle : ∀ τ ∈ Set.uIoc t s, ‖c τ‖ ≤ |sign| * a * A₂ / A₀ := fun τ hτ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_charVariationalCoeff_le sign ha hA₀ hA₂ hu_bnd hu_grad
      (Set.uIcc_subset_Icc ht hs (Set.uIoc_subset_uIcc hτ)) (charCurve T a sign u τ t x)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [Real.norm_eq_abs, abs_sub_comm] at hint
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans hint)

/-- Joint continuity of `(s, t, x) ↦ ∂_x x_±(s; t, x)` on `[0, T] × [0, T] × ℝ`. -/
theorem continuousOn_deriv_charCurve_space {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a sign u p.1 p.2.1 y) p.2.2)
      (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) := by
  let g : ℝ → ℝ × ℝ → ℝ := fun σ q ↦
    charVariationalCoeff a sign u σ (charCurve T a sign u σ q.1 q.2)
  have hg_cont : ContinuousOn (uncurry g) (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) :=
    (continuousOn_charVariationalCoeff a sign hT hA₀ hu_cd hu_bnd).comp
      (continuousOn_fst.prodMk (continuousOn_charCurve ha hA₀ hA₂ hu_cd hu_bnd hu_grad))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hint_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ∫ σ in p.2.1..p.1, g σ (p.2.1, p.2.2))
      (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) := by
    intro ⟨s₀, t₀, x₀⟩ ⟨hs₀, ht₀, _⟩
    let J : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (x₀ - 1) (x₀ + 1)
    have hK_comp : IsCompact (Set.Icc 0 T ×ˢ J) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hmem0 : (0, (t₀, x₀)) ∈ Set.Icc 0 T ×ˢ J :=
      ⟨⟨le_rfl, hT.le⟩, ht₀, ⟨by linarith, by linarith⟩⟩
    have hg_K : ContinuousOn (uncurry g) (Set.Icc 0 T ×ˢ J) :=
      hg_cont.mono (prod_mono_right (prod_mono_right (subset_univ _)))
    obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn ⟨(0, (t₀, x₀)), hmem0⟩
      (continuous_norm.comp_continuousOn hg_K)
    set M : ℝ := ‖uncurry g p_max‖
    have hg_le : ∀ σ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1),
        |g σ (t, x)| ≤ M := fun σ hσ t ht x hx ↦ isMaxOn_iff.mp hp_max (σ, (t, x)) ⟨hσ, ht, hx⟩
    have hM_nn : 0 ≤ M := norm_nonneg _
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hg_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hg_K)
      (ε / (3 * (T + 1))) (div_pos hε (by positivity))
    set δ := min 1 (min δ₁ (ε / (3 * (M + 1))))
    refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), ?_⟩
    rintro ⟨s, t, x⟩ ⟨hs, ht, _⟩ hdist
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
    rcases hdist with ⟨hds, hdt, hdx⟩
    have hx_mem : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
      have h1 : |x - x₀| < 1 := hdx.trans_le (min_le_left _ _)
      rw [abs_lt] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hi (t' x' : ℝ) (ht' : t' ∈ Set.Icc 0 T) (a' b' : ℝ)
        (ha' : a' ∈ Set.Icc 0 T) (hb' : b' ∈ Set.Icc 0 T) :
        IntervalIntegrable (fun σ ↦ g σ (t', x')) volume a' b' :=
      ((hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun σ hσ ↦
        ⟨hσ, ht', mem_univ _⟩).mono (Set.uIcc_subset_Icc ha' hb')).intervalIntegrable
    have hsplit : (∫ σ in t..s, g σ (t, x)) - (∫ σ in t₀..s₀, g σ (t₀, x₀)) =
        (∫ σ in t..s, (g σ (t, x) - g σ (t₀, x₀))) + (∫ σ in s₀..s, g σ (t₀, x₀)) -
          (∫ σ in t₀..t, g σ (t₀, x₀)) := by
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hi t₀ x₀ ht₀ t t₀ ht ht₀) (hi t₀ x₀ ht₀ t₀ s₀ ht₀ hs₀)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hi t₀ x₀ ht₀ t s₀ ht hs₀) (hi t₀ x₀ ht₀ s₀ s hs₀ hs)
      have hsymm := intervalIntegral.integral_symm t₀ t (μ := volume) (f := fun σ ↦ g σ (t₀, x₀))
      have hsub := intervalIntegral.integral_sub (hi t x ht t s ht hs) (hi t₀ x₀ ht₀ t s ht hs)
      linarith
    have hb1 : |∫ σ in t..s, (g σ (t, x) - g σ (t₀, x₀))| < ε / 3 := by
      have hpt : ∀ σ ∈ Set.uIoc t s, ‖g σ (t, x) - g σ (t₀, x₀)‖ ≤ ε / (3 * (T + 1)) :=
        fun σ hσ ↦ by
        have hσ_mem : σ ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ht hs (Set.uIoc_subset_uIcc hσ)
        have hdp : dist (σ, (t, x)) (σ, (t₀, x₀)) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, Real.dist_eq,
            Real.dist_eq]
          exact max_lt (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
            (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hg_unif (σ, (t, x)) ⟨hσ_mem, ht, hx_mem⟩ (σ, (t₀, x₀)) ⟨hσ_mem, hmem0.2⟩ hdp).le
      have hterm1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hterm1
      have hst_le : |s - t| ≤ T := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      have hT1 : (0 : ℝ) < T + 1 := by linarith
      calc |∫ σ in t..s, (g σ (t, x) - g σ (t₀, x₀))| ≤ (ε / (3 * (T + 1))) * |s - t| := hterm1
        _ ≤ (ε / (3 * (T + 1))) * T := mul_le_mul_of_nonneg_left hst_le (by positivity)
        _ < (ε / (3 * (T + 1))) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 3 := by field_simp [hT1.ne']
    have hb_ref (a' b' : ℝ) (ha' : a' ∈ Set.Icc 0 T) (hb' : b' ∈ Set.Icc 0 T)
        (hdiff : |b' - a'| < δ) : |∫ σ in a'..b', g σ (t₀, x₀)| < ε / 3 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a') (b := b')
        (f := fun σ ↦ g σ (t₀, x₀)) fun σ hσ ↦ by
          rw [Real.norm_eq_abs]
          exact hg_le σ (Set.uIcc_subset_Icc ha' hb' (Set.uIoc_subset_uIcc hσ)) t₀ ht₀ x₀
            ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs] at hle
      have hM1 : 0 < M + 1 := by positivity
      calc |∫ σ in a'..b', g σ (t₀, x₀)| ≤ M * |b' - a'| := hle
        _ ≤ (M + 1) * |b' - a'| := by nlinarith [abs_nonneg (b' - a')]
        _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left
            (hdiff.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM1
        _ = ε / 3 := by field_simp [hM1.ne']
    have hb2 := hb_ref s₀ s hs₀ hs hds; have hb3 := hb_ref t₀ t ht₀ ht hdt
    rw [Real.dist_eq, hsplit]
    have htri := abs_sub ((∫ σ in t..s, (g σ (t, x) - g σ (t₀, x₀))) + ∫ σ in s₀..s, g σ (t₀, x₀))
      (∫ σ in t₀..t, g σ (t₀, x₀))
    have htri2 := abs_add_le (∫ σ in t..s, (g σ (t, x) - g σ (t₀, x₀))) (∫ σ in s₀..s, g σ (t₀, x₀))
    linarith
  exact (Real.continuous_exp.comp_continuousOn hint_cont).congr fun p hp ↦
    deriv_charCurve_space_eq_exp hT ha hA₀ hA₂ hu_cd hu_bnd hu_grad hp.1 hp.2.1 p.2.2
      (sign := sign)

/-- Initial-time derivative of `charCurve`: for `s, t ∈ [0, T]`,
`(d/dτ) x_±(s; τ, x)|_{τ = t} = -sign * u (t, x) ^ a * ∂_x x_±(s; t, x)`. -/
theorem hasDerivWithinAt_charCurve_initTime {T a sign α A₀ A₁ A₂ : ℝ} {u : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ charCurve T a sign u s τ x)
      (-sign * u (t, x) ^ a * deriv (fun y ↦ charCurve T a sign u s t y) x) (Set.Icc 0 T) t := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ ODE.nonautFlow (charField a sign u) 0 T t y s) x :=
    (contDiff_charCurve_space hT ha hA₀ hA₂ hu_cd hu_bnd hu_grad hs ht).differentiable
      one_ne_zero x
  refine (ODE.hasDerivWithinAt_nonautFlow_initTime ht hs
    (charField_continuousOn a sign hA₀ hu_cd hu_bnd)
    (charField_lipschitz sign ha hA₀ hA₂ hu_cd hu_bnd hu_grad) hdiff).congr_deriv ?_
  rw [(hdiff.hasDerivAt).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, charField_def]
  change - (sign * u (t, x) ^ a) * deriv (fun y ↦ charCurve T a sign u s t y) x = _
  ring

end SpatialVariational

/-! ### 4. Counterexample to Printed `\eqref{lve-eq}` (`main.tex` line 376) -/

section Counterexample

/-- **Erratum counterexample for printed `\eqref{lve-eq}`** (`main.tex` line 376): for every
`T > 0`, the function `u(s, x) = 3 + (s / (T + 1)) * arctan x` is `C¹` on `[0, T] × ℝ` and
satisfies `\eqref{u-pro}` and `\eqref{u-pro2}` with `a = 1`, `α = 0`, `A₀ = 1`, `A₁ = 5`, `A₂ = 5`,
yet violates the printed variational ODE (which evaluates `u^(a - 1) u_x` at `t` instead of `s`)
at `(t, x) = (0, 0)`. -/
theorem counterexample_printed_lve_eq {T : ℝ} (hT : 0 < T) :
    let u : ℝ × ℝ → ℝ := fun p ↦ 3 + (p.1 / (T + 1)) * Real.arctan p.2
    ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, 1 * japaneseBracket x ^ (-(0 : ℝ)) ≤ u (t, x) ∧ u (t, x) ≤ 5) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ (1 : ℝ) * |spaceDeriv u (t, x)| ≤ 5 * japaneseBracket x ^ (-(0 : ℝ))) ∧
    ¬ (∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun σ ↦ deriv (fun y ↦ charPlus T 1 u σ 0 y) 0)
        (1 * u (0, charPlus T 1 u s 0 0) ^ ((1 : ℝ) - 1) *
          spaceDeriv u (0, charPlus T 1 u s 0 0) *
          deriv (fun y ↦ charPlus T 1 u s 0 y) 0) (Set.Icc 0 T) s) := by
  intro u
  have hT1_pos : 0 < T + 1 := by linarith
  have hcd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) :=
    (contDiff_const.add ((contDiff_fst.div_const (T + 1)).mul
      (Real.contDiff_arctan.comp contDiff_snd))).contDiffOn
  have harctan_abs : ∀ x : ℝ, |Real.arctan x| ≤ 2 := fun x ↦ abs_le.mpr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four],
     by linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]⟩
  have hfrac : ∀ t ∈ Set.Icc 0 T, 0 ≤ t / (T + 1) ∧ t / (T + 1) ≤ 1 := fun t ht ↦
    ⟨div_nonneg ht.1 hT1_pos.le, (div_le_one hT1_pos).mpr (by linarith [ht.2])⟩
  have hbnd : ∀ t ∈ Set.Icc 0 T, ∀ x,
      1 * japaneseBracket x ^ (-(0 : ℝ)) ≤ u (t, x) ∧ u (t, x) ≤ 5 := fun t ht x ↦ by
    have ⟨hf0, hf1⟩ := hfrac t ht
    have hprod_abs : |(t / (T + 1)) * Real.arctan x| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hf0]
      exact (mul_le_mul hf1 (harctan_abs x) (abs_nonneg _) zero_le_one).trans_eq (by ring)
    rw [abs_le] at hprod_abs; dsimp only [u]; simp only [neg_zero, Real.rpow_zero, mul_one]
    exact ⟨by linarith [hprod_abs.1], by linarith [hprod_abs.2]⟩
  have hsp : ∀ t x : ℝ, spaceDeriv u (t, x) = (t / (T + 1)) * (1 + x ^ 2)⁻¹ := fun t x ↦ by
    rw [spaceDeriv_def]; dsimp only [u]
    exact (by simpa using ((Real.hasDerivAt_arctan' x).const_mul (t / (T + 1))).const_add 3 :
      HasDerivAt (fun y : ℝ ↦ 3 + (t / (T + 1)) * Real.arctan y)
        ((t / (T + 1)) * (1 + x ^ 2)⁻¹) x).deriv
  have hgrad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) ^ (1 : ℝ) * |spaceDeriv u (t, x)| ≤ 5 * japaneseBracket x ^ (-(0 : ℝ)) :=
    fun t ht x ↦ by
    have ⟨hf0, hf1⟩ := hfrac t ht
    have hinv_nn : 0 ≤ (1 + x ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hinv_le : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    have hu_nn : 0 ≤ u (t, x) := by
      have := (hbnd t ht x).1; simp only [neg_zero, Real.rpow_zero, mul_one] at this; linarith
    simp only [Real.rpow_one, neg_zero, Real.rpow_zero, mul_one]
    rw [hsp t x, abs_mul, abs_of_nonneg hf0, abs_of_nonneg hinv_nn]
    exact (mul_le_mul (hbnd t ht x).2 (mul_le_mul hf1 hinv_le hinv_nn zero_le_one)
      (by positivity) (by norm_num)).trans_eq (by ring)
  refine ⟨hcd, hbnd, hgrad, fun hfalse ↦ ?_⟩
  let f : ℝ → ℝ := fun σ ↦ deriv (fun y ↦ charPlus T 1 u σ 0 y) 0
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hf_zero_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) s := fun s hs ↦ by
    have hsp0 : spaceDeriv u (0, charPlus T 1 u s 0 0) = 0 := by rw [hsp]; ring
    simpa [f, hsp0] using hfalse s hs
  have hf0 : f 0 = 1 := by
    simpa [f, charPlus_def] using (x_d_lm hT zero_le_one one_pos (by norm_num : (0 : ℝ) ≤ 5)
      hcd hbnd hgrad h0_mem h0_mem 0 (sign := 1)).2.1
  have hfT : f T = 1 :=
    (eqOn_const_of_deriv_eq_zero_Icc hT (fun s hs ↦ (hf_zero_deriv s hs).continuousWithinAt)
      (fun r hr ↦ (hf_zero_deriv r (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)) hT_mem h0_mem).trans hf0
  have hfT_exp : f T =
      Real.exp (∫ σ in (0 : ℝ)..T, charVariationalCoeff 1 1 u σ (charPlus T 1 u σ 0 0)) := by
    simpa [f, charPlus_def] using deriv_charCurve_space_eq_exp hT zero_le_one one_pos
      (by norm_num : (0 : ℝ) ≤ 5) hcd hbnd hgrad hT_mem h0_mem 0 (sign := 1)
  have hc_eq : ∀ σ : ℝ, charVariationalCoeff 1 1 u σ (charPlus T 1 u σ 0 0) =
      (σ / (T + 1)) * (1 + (charPlus T 1 u σ 0 0) ^ 2)⁻¹ := fun σ ↦ by
    rw [charVariationalCoeff_def, sub_self, Real.rpow_zero, hsp]; ring
  have hchar_cont : ContinuousOn (fun σ ↦ charPlus T 1 u σ 0 0) (Set.Icc 0 T) :=
    ((continuousOn_charCurve zero_le_one one_pos (by norm_num : (0 : ℝ) ≤ 5) hcd hbnd hgrad
      (sign := 1)).comp (continuousOn_id.prodMk (continuousOn_const (c := ((0 : ℝ), (0 : ℝ)))))
      fun σ hσ ↦ ⟨hσ, h0_mem, mem_univ _⟩).congr fun σ _ ↦ by simp [charPlus_def]
  have hint_cont : ContinuousOn
      (fun σ ↦ charVariationalCoeff 1 1 u σ (charPlus T 1 u σ 0 0)) (Set.Icc 0 T) := by
    rw [show (fun σ ↦ charVariationalCoeff 1 1 u σ (charPlus T 1 u σ 0 0)) =
        fun σ ↦ (σ / (T + 1)) * (1 + (charPlus T 1 u σ 0 0) ^ 2)⁻¹ from funext hc_eq]
    exact (continuousOn_id.div_const (T + 1)).mul
      (((continuousOn_const (c := (1 : ℝ))).add (hchar_cont.pow 2)).inv₀
        fun σ _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))
  have hint_pos : 0 < ∫ σ in (0 : ℝ)..T, charVariationalCoeff 1 1 u σ (charPlus T 1 u σ 0 0) :=
    intervalIntegral.integral_pos hT hint_cont
      (fun σ hσ ↦ by rw [hc_eq]; exact mul_nonneg (div_nonneg hσ.1.le hT1_pos.le) (by positivity))
      ⟨T, hT_mem, by rw [hc_eq]; exact mul_pos (div_pos hT hT1_pos) (by positivity)⟩
  have hfT_gt_one : 1 < f T := by rw [hfT_exp]; exact Real.one_lt_exp_iff.mpr hint_pos
  linarith

end Counterexample

end Papers.arxiv_2203_08100

