module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Gholizadeh Zivlaei and Angelo B.
   Mingarelli, "On the basic theory of some generalized and fractional derivatives",
   arXiv:2204.12450, https://arxiv.org/abs/2204.12450. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_12450.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exceptional Kernels (`p_h(t, 0) = 0`) and Weierstrass's Nowhere `p`-Differentiable Function

Formalization of Section 5 (`p_h(t, 0) = 0`) of Zivlaei and Mingarelli, *On the basic theory of
some generalized and fractional derivatives* (`arXiv:2204.12450`): the quadratic exceptional kernel
`p(t, h) = t + h^2`, the square-root and absolute-value examples, the repaired vanishing theorem,
polygonal functions (`\ref{th2.22}`), and Weierstrass's continuous nowhere `p`-differentiable
function for `p(t, h) = t + h^\alpha` with `\alpha > 1`.

## Main declarations

- **Quadratic exceptional kernel and examples**: `Papers.«arxiv-2204.12450».quadKernel`,
  `Papers.«arxiv-2204.12450».hasDerivAt_quadKernel_zero`,
  `Papers.«arxiv-2204.12450».deriv_quadKernel_zero`,
  `Papers.«arxiv-2204.12450».hasPDerivRightAt_quadKernel_sqrt_zero`,
  `Papers.«arxiv-2204.12450».hasPDerivLeftAt_quadKernel_sqrt_zero`,
  `Papers.«arxiv-2204.12450».not_pDifferentiableAt_quadKernel_sqrt_zero`,
  `Papers.«arxiv-2204.12450».not_differentiableAt_sqrt_zero`,
  `Papers.«arxiv-2204.12450».hasPDerivAt_quadKernel_abs_zero`,
  `Papers.«arxiv-2204.12450».pDeriv_quadKernel_abs_zero`,
  `Papers.«arxiv-2204.12450».not_differentiableAt_abs_zero`.
- **Repaired Theorem `\ref{th5.1xx}`**:
  `Papers.«arxiv-2204.12450».exists_pDeriv_eq_zero_of_deriv_zero`,
  `Papers.«arxiv-2204.12450».pDeriv_eq_zero_of_continuousOn_of_deriv_zero`.
- **Polygonal functions (Theorem `\ref{th2.22}`)**: `Papers.«arxiv-2204.12450».IsPolygonal`,
  `Papers.«arxiv-2204.12450».IsPolygonal.continuous`,
  `Papers.«arxiv-2204.12450».isPolygonal_const`, `Papers.«arxiv-2204.12450».isPolygonal_abs`,
  `Papers.«arxiv-2204.12450».isPolygonal_add`, `Papers.«arxiv-2204.12450».isPolygonal_smul`,
  `Papers.«arxiv-2204.12450».hasPDerivAt_quadKernel_zero_of_isPolygonal`,
  `Papers.«arxiv-2204.12450».pDeriv_quadKernel_eq_zero_of_isPolygonal`.
- **Weierstrass nowhere `p`-differentiable function (`\eqref{kw}`, `\eqref{aaa}`)**:
  `Papers.«arxiv-2204.12450».weierstrassFun`,
  `Papers.«arxiv-2204.12450».continuous_weierstrassFun`,
  `Papers.«arxiv-2204.12450».not_hasPDerivRightAt_weierstrassFun`,
  `Papers.«arxiv-2204.12450».not_differentiableAt_weierstrassFun`,
  `Papers.«arxiv-2204.12450».not_pDifferentiableAt_weierstrassFun`,
  `Papers.«arxiv-2204.12450».not_pDifferentiableAt_weierstrassFun_abs`,
  `Papers.«arxiv-2204.12450».exists_weierstrassFun_nowhere_pDifferentiable`.

## Source correspondence

* `main.tex`: Section 5 (`\eqref{eqq04}`, Example `\ref{ex5.1x}`,
  Theorem `\ref{th5.1xx}`, Section 5 line 465 example, Section 5.1 Theorem `\ref{th2.22}`, and
  Section 5.2 `\eqref{kw}`–`\eqref{aaa}`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12450

open Filter Set
open scoped Topology

/-! ### 1. Quadratic Exceptional Kernel and Section 5 Examples -/

/-- The quadratic exceptional kernel `p(t, h) = t + h ^ 2` satisfying `p_h(t, 0) = 0`. -/
def quadKernel (t h : ℝ) : ℝ := t + h ^ 2

/-- Definitional formula for `quadKernel`. -/
theorem quadKernel_def : quadKernel = fun t h ↦ t + h ^ 2 := rfl

/-- Evaluation formula for `quadKernel`. -/
@[simp]
theorem quadKernel_apply (t h : ℝ) : quadKernel t h = t + h ^ 2 := rfl

/-- At `h = 0`, `quadKernel t` has ordinary derivative `0`. -/
theorem hasDerivAt_quadKernel_zero (t : ℝ) : HasDerivAt (quadKernel t) 0 0 := by
  have h := (hasDerivAt_pow 2 (0 : ℝ)).const_add t
  rw [show ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) = 0 by norm_num] at h
  exact h

/-- Partial derivative `p_h(t, 0)` of `quadKernel` equals `0`. -/
@[simp]
theorem deriv_quadKernel_zero (t : ℝ) : deriv (quadKernel t) 0 = 0 :=
  (hasDerivAt_quadKernel_zero t).deriv

/-- For `quadKernel`, `Real.sqrt` has right `p`-derivative `1` at `0`. -/
theorem hasPDerivRightAt_quadKernel_sqrt_zero :
    HasPDerivRightAt quadKernel Real.sqrt 1 0 := by
  rw [hasPDerivRightAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hpos
  have hpos' : 0 < h := hpos
  simp [quadKernel_apply, Real.sqrt_sq hpos'.le, div_self hpos'.ne']

/-- For `quadKernel`, `Real.sqrt` has left `p`-derivative `-1` at `0`. -/
theorem hasPDerivLeftAt_quadKernel_sqrt_zero :
    HasPDerivLeftAt quadKernel Real.sqrt (-1) 0 := by
  rw [hasPDerivLeftAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hneg
  have hneg' : h < 0 := hneg
  rw [quadKernel_apply, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hneg', Real.sqrt_zero,
    sub_zero, neg_div, div_self hneg'.ne]

/-- Because its right and left `quadKernel`-derivatives at `0` are `1` and `-1`, `Real.sqrt` is
not two-sided `quadKernel`-differentiable at `0`. -/
theorem not_pDifferentiableAt_quadKernel_sqrt_zero :
    ¬ PDifferentiableAt quadKernel Real.sqrt 0 := by
  rw [pDifferentiableAt_def]
  rintro ⟨L, hL⟩
  have hR := hasPDerivAt_hasPDerivRightAt hL
  have hL' := hasPDerivAt_hasPDerivLeftAt hL
  rw [hasPDerivRightAt_iff] at hR
  rw [hasPDerivLeftAt_iff] at hL'
  have hR0 := hasPDerivRightAt_quadKernel_sqrt_zero
  have hL0 := hasPDerivLeftAt_quadKernel_sqrt_zero
  rw [hasPDerivRightAt_iff] at hR0
  rw [hasPDerivLeftAt_iff] at hL0
  have h1 : L = 1 := tendsto_nhds_unique hR hR0
  have h2 : L = -1 := tendsto_nhds_unique hL' hL0
  linarith

/-- `Real.sqrt` is not differentiable at `0` in the ordinary sense. -/
theorem not_differentiableAt_sqrt_zero : ¬ DifferentiableAt ℝ Real.sqrt 0 := by
  intro hdiff
  have hp0 : quadKernel 0 0 = 0 := by simp
  have hp := hasPDerivAt_comp_hasDerivAt hp0 (hasDerivAt_quadKernel_zero 0) hdiff.hasDerivAt
  rw [zero_mul] at hp
  have hR := hasPDerivAt_hasPDerivRightAt hp
  rw [hasPDerivRightAt_iff] at hR
  have hR1 := hasPDerivRightAt_quadKernel_sqrt_zero
  rw [hasPDerivRightAt_iff] at hR1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hR hR1
  norm_num at h01

/-- For `quadKernel`, `abs` has two-sided `p`-derivative `0` at `0`. -/
theorem hasPDerivAt_quadKernel_abs_zero : HasPDerivAt quadKernel abs 0 0 := by
  rw [hasPDerivAt_iff]
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  refine hid.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hne
  have hne' : h ≠ 0 := hne
  simp only [quadKernel_apply, zero_add, abs_of_nonneg (sq_nonneg h), abs_zero, sub_zero]
  rw [sq, mul_div_cancel_right₀ h hne']

/-- The `quadKernel`-derivative of `abs` at `0` equals `0`. -/
theorem pDeriv_quadKernel_abs_zero : pDeriv quadKernel abs 0 = 0 :=
  hasPDerivAt_pDeriv_eq hasPDerivAt_quadKernel_abs_zero

/-- The absolute value function `abs` is not differentiable at `0` in the ordinary sense. -/
theorem not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  _root_.not_differentiableAt_abs_zero

/-! ### 2. Repaired Theorem `\ref{th5.1xx}` -/

/-- Vanishing of `pDeriv p f` at an interior point when `p_h(t, 0) = 0`: if `a < b`, `f` is
continuous on `Set.Icc a b` and `p`-differentiable on `Set.Ioo a b`, and for every
`t ∈ Set.Ioo a b` we have `p t 0 = t`, `DifferentiableAt ℝ (p t) 0`, and `deriv (p t) 0 = 0`,
then there exists `c ∈ Set.Ioo a b` such that `pDeriv p f c = 0`. -/
theorem exists_pDeriv_eq_zero_of_deriv_zero {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b,
      p t 0 = t ∧ DifferentiableAt ℝ (p t) 0 ∧ deriv (p t) 0 = 0) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = 0 := by
  obtain ⟨c, hc, hmv⟩ := exists_hasPDerivAt_mvt_deriv hab hfc hf
    fun t ht ↦ ⟨(hp t ht).1, (hp t ht).2.1⟩
  refine ⟨c, hc, ?_⟩
  rw [hmv, (hp c hc).2.2, mul_zero]

/-- Global vanishing of `pDeriv p f` when `p_h(t, 0) = 0` and `pDeriv p f` is continuous: if `f`
is continuous on `Set.Icc a b` and `p`-differentiable on `Set.Ioo a b`, `p t 0 = t`,
`DifferentiableAt ℝ (p t) 0`, and `deriv (p t) 0 = 0` on `Set.Ioo a b`, and `pDeriv p f` is
continuous on `Set.Ioo a b`, then `pDeriv p f t = 0` for every `t ∈ Set.Ioo a b`. -/
theorem pDeriv_eq_zero_of_continuousOn_of_deriv_zero {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b,
      p t 0 = t ∧ DifferentiableAt ℝ (p t) 0 ∧ deriv (p t) 0 = 0)
    (hcont : ContinuousOn (pDeriv p f) (Set.Ioo a b)) :
    ∀ t ∈ Set.Ioo a b, pDeriv p f t = 0 := by
  intro t ht
  by_contra hne
  have hcat : ContinuousAt (pDeriv p f) t :=
    (hcont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  obtain ⟨δ₁, hδ₁, hball_ne⟩ := Metric.eventually_nhds_iff.mp (hcat.eventually_ne hne)
  obtain ⟨δ₂, hδ₂, hball_Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  let r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  have hr_eq : 2 * r = min δ₁ δ₂ := by dsimp only [r]; ring
  have hIcc_ball : Set.Icc (t - r) (t + r) ⊆ Metric.ball t (min δ₁ δ₂) := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, hr, hr_eq], by linarith [hy.2, hr, hr_eq]⟩
  have hIcc_Ioo : Set.Icc (t - r) (t + r) ⊆ Set.Ioo a b :=
    hIcc_ball.trans ((Metric.ball_subset_ball (min_le_right _ _)).trans hball_Ioo)
  have hIoo_sub : Set.Ioo (t - r) (t + r) ⊆ Set.Ioo a b := Ioo_subset_Icc_self.trans hIcc_Ioo
  obtain ⟨c, hc, hc_zero⟩ := exists_pDeriv_eq_zero_of_deriv_zero (by linarith : t - r < t + r)
    (hfc.mono (hIcc_Ioo.trans Ioo_subset_Icc_self)) (hf.mono hIoo_sub)
    (fun s hs ↦ hp s (hIoo_sub hs))
  have hc_ball : dist c t < δ₁ :=
    (Metric.ball_subset_ball (min_le_left _ _)) (hIcc_ball (Ioo_subset_Icc_self hc))
  exact hball_ne hc_ball hc_zero

/-! ### 3. Polygonal Functions and Theorem `\ref{th2.22}` -/

/-- A function `f : ℝ → ℝ` is polygonal (piecewise linear) if it is continuous on `ℝ` and at
every `x : ℝ` agrees with an affine function on `(x - δ, x)` and an affine function on
`(x, x + δ)` for some `δ > 0`. -/
def IsPolygonal (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
    ∀ x : ℝ, ∃ δ > 0, ∃ m₁ m₂ : ℝ,
      (∀ y ∈ Set.Ioo (x - δ) x, f y = f x + m₁ * (y - x)) ∧
      (∀ y ∈ Set.Ioo x (x + δ), f y = f x + m₂ * (y - x))

/-- Definitional unfolding of `IsPolygonal`. -/
theorem isPolygonal_def (f : ℝ → ℝ) :
    IsPolygonal f ↔
      Continuous f ∧
        ∀ x : ℝ, ∃ δ > 0, ∃ m₁ m₂ : ℝ,
          (∀ y ∈ Set.Ioo (x - δ) x, f y = f x + m₁ * (y - x)) ∧
          (∀ y ∈ Set.Ioo x (x + δ), f y = f x + m₂ * (y - x)) := Iff.rfl

/-- Characterization of `IsPolygonal` for simplification. -/
@[simp, grind =]
theorem isPolygonal_iff (f : ℝ → ℝ) :
    IsPolygonal f ↔
      Continuous f ∧
        ∀ x : ℝ, ∃ δ > 0, ∃ m₁ m₂ : ℝ,
          (∀ y ∈ Set.Ioo (x - δ) x, f y = f x + m₁ * (y - x)) ∧
          (∀ y ∈ Set.Ioo x (x + δ), f y = f x + m₂ * (y - x)) := Iff.rfl

/-- Every polygonal function is continuous. -/
theorem IsPolygonal.continuous {f : ℝ → ℝ} (hf : IsPolygonal f) : Continuous f := hf.1

/-- Every constant function is polygonal. -/
theorem isPolygonal_const (c : ℝ) : IsPolygonal (fun _ : ℝ ↦ c) :=
  ⟨continuous_const, fun _ ↦ ⟨1, zero_lt_one, 0, 0, fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩⟩

/-- The absolute value function `abs` is polygonal. -/
theorem isPolygonal_abs : IsPolygonal (abs : ℝ → ℝ) := by
  refine ⟨continuous_abs, fun x ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · refine ⟨-x, neg_pos.mpr hx_neg, -1, -1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [abs_of_neg (hy.2.trans hx_neg), abs_of_neg hx_neg]; ring
    · rw [abs_of_neg (by linarith [hy.2] : y < 0), abs_of_neg hx_neg]; ring
  · refine ⟨1, zero_lt_one, -1, 1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [abs_of_neg hy.2, abs_zero]; ring
    · rw [abs_of_pos hy.1, abs_zero]; ring
  · refine ⟨x, hx_pos, 1, 1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [abs_of_pos (by linarith [hy.1] : 0 < y), abs_of_pos hx_pos]; ring
    · rw [abs_of_pos (hy.1.trans' hx_pos), abs_of_pos hx_pos]; ring

/-- The sum of two polygonal functions is polygonal. -/
theorem isPolygonal_add {f g : ℝ → ℝ} (hf : IsPolygonal f) (hg : IsPolygonal g) :
    IsPolygonal (fun x ↦ f x + g x) := by
  refine ⟨hf.continuous.add hg.continuous, fun x ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, m₁, m₂, hL₁, hR₁⟩ := hf.2 x
  obtain ⟨δ₂, hδ₂, n₁, n₂, hL₂, hR₂⟩ := hg.2 x
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, m₁ + n₁, m₂ + n₂, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy₁ : y ∈ Set.Ioo (x - δ₁) x := ⟨by linarith [hy.1, min_le_left δ₁ δ₂], hy.2⟩
    have hy₂ : y ∈ Set.Ioo (x - δ₂) x := ⟨by linarith [hy.1, min_le_right δ₁ δ₂], hy.2⟩
    dsimp only; rw [hL₁ y hy₁, hL₂ y hy₂]; ring
  · have hy₁ : y ∈ Set.Ioo x (x + δ₁) := ⟨hy.1, by linarith [hy.2, min_le_left δ₁ δ₂]⟩
    have hy₂ : y ∈ Set.Ioo x (x + δ₂) := ⟨hy.1, by linarith [hy.2, min_le_right δ₁ δ₂]⟩
    dsimp only; rw [hR₁ y hy₁, hR₂ y hy₂]; ring

/-- A scalar multiple of a polygonal function is polygonal. -/
theorem isPolygonal_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsPolygonal f) :
    IsPolygonal (fun x ↦ c * f x) := by
  refine ⟨continuous_const.mul hf.continuous, fun x ↦ ?_⟩
  obtain ⟨δ, hδ, m₁, m₂, hL, hR⟩ := hf.2 x
  refine ⟨δ, hδ, c * m₁, c * m₂, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [hL y hy]; ring
  · dsimp only; rw [hR y hy]; ring

/-- For `quadKernel (t, h) = t + h^2`, every polygonal function `f` on `ℝ` has
`quadKernel`-derivative `0` at every `x : ℝ`. -/
theorem hasPDerivAt_quadKernel_zero_of_isPolygonal {f : ℝ → ℝ} (hf : IsPolygonal f) (x : ℝ) :
    HasPDerivAt quadKernel f 0 x := by
  rw [hasPDerivAt_iff]
  obtain ⟨δ, hδ, _, m₂, _, hR⟩ := hf.2 x
  have hlim : Tendsto (fun h : ℝ ↦ m₂ * h) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun h : ℝ ↦ m₂ * h) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), h ^ 2 < δ := by
    have hc : ContinuousAt (fun h : ℝ ↦ h ^ 2) 0 := by fun_prop
    have hev : ∀ᶠ y : ℝ in 𝓝 ((0 : ℝ) ^ 2), y < δ := by
      rw [zero_pow (by norm_num)]; exact Iio_mem_nhds hδ
    exact (hc.tendsto.eventually hev).filter_mono nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [hsq, self_mem_nhdsWithin] with h hlt hne
  have hpos : 0 < h ^ 2 := sq_pos_iff.mpr hne
  have hmem : quadKernel x h ∈ Set.Ioo x (x + δ) := by
    rw [quadKernel_apply]; exact ⟨by linarith, by linarith⟩
  rw [hR _ hmem, quadKernel_apply, add_sub_cancel_left, add_sub_cancel_left]
  field_simp [hne]

/-- For every polygonal function `f` on `ℝ`, `pDeriv quadKernel f x = 0` for all `x : ℝ`. -/
theorem pDeriv_quadKernel_eq_zero_of_isPolygonal {f : ℝ → ℝ} (hf : IsPolygonal f) (x : ℝ) :
    pDeriv quadKernel f x = 0 :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_quadKernel_zero_of_isPolygonal hf x)

/-! ### 4. Weierstrass's Nowhere `p`-Differentiable Function (`\eqref{kw}`, `\eqref{aaa}`) -/

/-- Weierstrass's cosine series:
`weierstrassFun a b x = ∑' n : ℕ, b ^ n * Real.cos ((a : ℝ) ^ n * Real.pi * x)`. -/
noncomputable def weierstrassFun (a : ℕ) (b x : ℝ) : ℝ :=
  ∑' n : ℕ, b ^ n * Real.cos ((a : ℝ) ^ n * Real.pi * x)

/-- Definitional formula for `weierstrassFun`. -/
theorem weierstrassFun_def (a : ℕ) (b x : ℝ) :
    weierstrassFun a b x = ∑' n : ℕ, b ^ n * Real.cos ((a : ℝ) ^ n * Real.pi * x) := rfl

/-- When `0 ≤ b < 1`, the Weierstrass function `weierstrassFun a b` is continuous on `ℝ`. -/
theorem continuous_weierstrassFun (a : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Continuous (weierstrassFun a b) := by
  refine continuous_tsum (fun n ↦ by fun_prop) (summable_geometric_of_lt_one hb0 hb1) ?_
  intro n x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 n)]
  exact mul_le_of_le_one_right (pow_nonneg hb0 n) (Real.abs_cos_le_one _)

private lemma weierstrass_holder_bound {α b : ℝ} {a : ℕ} (hα : 1 < α)
    {x L : ℝ} (hderiv : HasPDerivRightAt (fun t h ↦ t + h ^ α) (weierstrassFun a b) L x) :
    ∃ δ > 0, ∀ t ∈ Set.Ico (0 : ℝ) (δ ^ α),
      |weierstrassFun a b (x + t) - weierstrassFun a b x| ≤ (|L| + 1) * t ^ (1 / α) := by
  rw [hasPDerivRightAt_iff] at hderiv
  have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      |(weierstrassFun a b (x + h ^ α) - weierstrassFun a b x) / h - L| < 1 :=
    hderiv.eventually (Metric.ball_mem_nhds L zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [one_div, hα0.ne']
  · let h : ℝ := t ^ (1 / α)
    have hh_pos : 0 < h := Real.rpow_pos_of_pos ht_pos (1 / α)
    have hh_lt : h < δ := by
      have hpow : h < (δ ^ α) ^ (1 / α) :=
        Real.rpow_lt_rpow ht_pos.le ht.2 (one_div_pos.mpr hα0)
      rwa [← Real.rpow_mul hδ.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at hpow
    have hdist : dist h 0 < δ := by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt
    have hq := hball hdist hh_pos
    have hq_abs : |(weierstrassFun a b (x + h ^ α) - weierstrassFun a b x) / h| ≤ |L| + 1 := by
      have htri := abs_sub_abs_le_abs_sub
        ((weierstrassFun a b (x + h ^ α) - weierstrassFun a b x) / h) L
      linarith
    have hh_pow : h ^ α = t := by
      dsimp only [h]
      rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos, hh_pow] at hq_abs
    exact hq_abs

private noncomputable def weierstrassTerm (a : ℕ) (b x : ℝ) (m n : ℕ) (u : ℝ) : ℂ :=
  ((b ^ n * Real.cos ((a : ℝ) ^ n * Real.pi * (x + (a : ℝ)⁻¹ ^ m * u)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * Real.pi * u)

private lemma intervalIntegral_exp_zero_two_int {k : ℤ} (hk : k ≠ 0) :
    ∫ u in (0 : ℝ)..2, Complex.exp ((Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) * u) = 0 := by
  have hc : Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero))
  rw [_root_.integral_exp_mul_complex hc]
  have hexp : Complex.exp (Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) = 1 := by
    have hmul : Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) * (2 : ℝ) =
        (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma weierstrassTermIntegral_eq (a : ℕ) (b x : ℝ) (m n : ℕ) :
    ∫ u in (0 : ℝ)..2, weierstrassTerm a b x m n u =
      (b ^ n : ℂ) *
        ((1 / 2 : ℂ) * Complex.exp (Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ)) *
            (∫ u in (0 : ℝ)..2, Complex.exp ((Complex.I *
              (((a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi - Real.pi : ℝ) : ℂ)) * u)) +
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ)) *
            (∫ u in (0 : ℝ)..2, Complex.exp ((-Complex.I *
              (((a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi + Real.pi : ℝ) : ℂ)) * u))) := by
  let θ₀ : ℝ := (a : ℝ) ^ n * Real.pi * x
  let θ₁ : ℝ := (a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi
  let f₁ : ℝ → ℂ := fun u ↦ (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) *
    Complex.exp ((Complex.I * ((θ₁ - Real.pi : ℝ) : ℂ)) * u)
  let f₂ : ℝ → ℂ := fun u ↦ (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) *
    Complex.exp ((-Complex.I * ((θ₁ + Real.pi : ℝ) : ℂ)) * u)
  have hcongr : (fun u ↦ weierstrassTerm a b x m n u) = fun u ↦ (b ^ n : ℂ) * (f₁ u + f₂ u) := by
    ext u
    have harg : (a : ℝ) ^ n * Real.pi * (x + (a : ℝ)⁻¹ ^ m * u) = θ₀ + θ₁ * u := by
      dsimp only [θ₀, θ₁]; ring
    have hcos : ((Real.cos (θ₀ + θ₁ * u) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_cos]
      have h2 := Complex.two_cos (((θ₀ + θ₁ * u : ℝ) : ℂ))
      have hdiv := congrArg (fun z : ℂ ↦ z / 2) h2
      simpa [div_eq_mul_inv, mul_comm] using hdiv
    have h1 : Complex.exp (((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * Real.pi * u) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
          Complex.exp ((Complex.I * ((θ₁ - Real.pi : ℝ) : ℂ)) * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h2 : Complex.exp (-((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * Real.pi * u) =
        Complex.exp (-Complex.I * (θ₀ : ℂ)) *
          Complex.exp ((-Complex.I * ((θ₁ + Real.pi : ℝ) : ℂ)) * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp only [weierstrassTerm, harg, Complex.ofReal_mul, Complex.ofReal_pow, hcos, f₁, f₂]
    calc (b : ℂ) ^ n * ((1 / 2 : ℂ) *
          (Complex.exp (((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I))) *
          Complex.exp (-Complex.I * Real.pi * u)
        = (b : ℂ) ^ n * ((1 / 2 : ℂ) *
            (Complex.exp (((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-Complex.I * Real.pi * u) +
            Complex.exp (-((θ₀ + θ₁ * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-Complex.I * Real.pi * u))) := by ring
      _ = (b : ℂ) ^ n * ((1 / 2 : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) *
            Complex.exp ((Complex.I * ((θ₁ - Real.pi : ℝ) : ℂ)) * u) +
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) *
            Complex.exp ((-Complex.I * ((θ₁ + Real.pi : ℝ) : ℂ)) * u)) := by
          rw [h1, h2]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hf₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 2 :=
    Continuous.intervalIntegrable (by fun_prop) 0 2
  have hf₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 2 :=
    Continuous.intervalIntegrable (by fun_prop) 0 2
  rw [intervalIntegral.integral_add hf₁ hf₂]
  simp only [f₁, f₂, intervalIntegral.integral_const_mul, θ₀, θ₁]

private lemma weierstrassTermIntegral_gt {a : ℕ} (ha2 : 2 ≤ a) (b x : ℝ) {m n : ℕ}
    (hmn : m < n) : ∫ u in (0 : ℝ)..2, weierstrassTerm a b x m n u = 0 := by
  rw [weierstrassTermIntegral_eq]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_eq : (a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m = ((a ^ (n - m) : ℕ) : ℝ) := by
    have hn : n = m + (n - m) := (Nat.add_sub_cancel' hmn.le).symm
    conv_lhs =>
      rw [hn, pow_add, inv_pow, mul_comm ((a : ℝ) ^ m), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero m ha0), mul_one, ← Nat.cast_pow]
  have hk_ge : 2 ≤ a ^ (n - m) := by
    calc 2 ≤ a := ha2
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ (n - m) := Nat.pow_le_pow_right (by omega) (Nat.sub_pos_of_lt hmn)
  let k₁ : ℤ := ((a ^ (n - m) : ℕ) : ℤ) - 1
  let k₂ : ℤ := -(((a ^ (n - m) : ℕ) : ℤ) + 1)
  have hk₁ : k₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : a ^ (n - m) ≠ 1))
  have hk₂ : k₂ ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (by omega : a ^ (n - m) + 1 ≠ 0))
  have hI₁ : (∫ u in (0 : ℝ)..2, Complex.exp ((Complex.I *
      (((a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi - Real.pi : ℝ) : ℂ)) * u)) = 0 := by
    have hcast : (((a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi - Real.pi : ℝ)) =
        (k₁ : ℝ) * Real.pi := by
      rw [hpow_eq]; dsimp only [k₁]; push_cast; ring
    rw [hcast]
    exact intervalIntegral_exp_zero_two_int hk₁
  have hI₂ : (∫ u in (0 : ℝ)..2, Complex.exp ((-Complex.I *
      (((a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi + Real.pi : ℝ) : ℂ)) * u)) = 0 := by
    have hcast : -Complex.I *
        ((((a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi + Real.pi : ℝ) : ℂ)) =
        Complex.I * (((k₂ : ℝ) * Real.pi : ℝ) : ℂ) := by
      rw [hpow_eq]; dsimp only [k₂]; push_cast; ring
    simp_rw [hcast]
    exact intervalIntegral_exp_zero_two_int hk₂
  rw [hI₁, hI₂]; simp

private lemma weierstrassTermIntegral_eq_self {a : ℕ} (ha : 0 < a) {b : ℝ} (hb0 : 0 ≤ b)
    (x : ℝ) (m : ℕ) : ‖∫ u in (0 : ℝ)..2, weierstrassTerm a b x m m u‖ = b ^ m := by
  rw [weierstrassTermIntegral_eq]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hpow : (a : ℝ) ^ m * (a : ℝ)⁻¹ ^ m = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero m ha0)]
  have hI₁ : (∫ u in (0 : ℝ)..2, Complex.exp ((Complex.I *
      (((a : ℝ) ^ m * (a : ℝ)⁻¹ ^ m * Real.pi - Real.pi : ℝ) : ℂ)) * u)) = 2 := by
    rw [hpow, one_mul, sub_self]; simp
  have hI₂ : (∫ u in (0 : ℝ)..2, Complex.exp ((-Complex.I *
      (((a : ℝ) ^ m * (a : ℝ)⁻¹ ^ m * Real.pi + Real.pi : ℝ) : ℂ)) * u)) = 0 := by
    have hcast : -Complex.I *
        ((((a : ℝ) ^ m * (a : ℝ)⁻¹ ^ m * Real.pi + Real.pi : ℝ) : ℂ)) =
        Complex.I * ((((-2 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by
      rw [hpow]; push_cast; ring
    simp_rw [hcast]
    exact intervalIntegral_exp_zero_two_int (by norm_num : (-2 : ℤ) ≠ 0)
  rw [hI₁, hI₂]
  have heq : (b ^ m : ℂ) * ((1 / 2 : ℂ) * Complex.exp (Complex.I *
      (((a : ℝ) ^ m * Real.pi * x : ℝ) : ℂ)) * 2 + (1 / 2 : ℂ) * Complex.exp (-Complex.I *
      (((a : ℝ) ^ m * Real.pi * x : ℝ) : ℂ)) * 0) =
      ((b ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (((a : ℝ) ^ m * Real.pi * x : ℝ) : ℂ)) := by
    push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hb0 m),
    Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma norm_exp_I_mul_sub_one_le (φ : ℝ) :
    ‖Complex.exp (Complex.I * φ) - 1‖ ≤ |φ| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |Real.sin (φ / 2)| ≤ 2 * |φ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |φ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma weierstrassTermIntegral_lt_norm_le {a : ℕ} (ha2 : 2 ≤ a) {b : ℝ} (hb0 : 0 ≤ b)
    (x : ℝ) {m n : ℕ} (hnm : n < m) :
    ‖∫ u in (0 : ℝ)..2, weierstrassTerm a b x m n u‖ ≤
      (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * ((a : ℝ) * b) ^ n := by
  rw [weierstrassTermIntegral_eq]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℝ := (a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m
  have hr_eq : r = ((a : ℝ) ^ (m - n))⁻¹ := by
    dsimp only [r]
    have hm : m = n + (m - n) := (Nat.add_sub_cancel' hnm.le).symm
    conv_lhs =>
      rw [inv_pow, hm, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n ha0), one_mul]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_le : r ≤ 1 / 2 := by
    rw [hr_eq, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have hpow : 2 ≤ a ^ (m - n) := by
      calc 2 ≤ a := ha2
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ (m - n) := Nat.pow_le_pow_right (by omega) (Nat.sub_pos_of_lt hnm)
    exact_mod_cast hpow
  have hc₁ : Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    exact mul_ne_zero (by linarith) Real.pi_ne_zero
  have hc₂ : -Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ?_)
    exact mul_ne_zero (by linarith) Real.pi_ne_zero
  have hr1 : (a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi - Real.pi = (r - 1) * Real.pi := by
    dsimp only [r]; ring
  have hr2 : (a : ℝ) ^ n * (a : ℝ)⁻¹ ^ m * Real.pi + Real.pi = (r + 1) * Real.pi := by
    dsimp only [r]; ring
  rw [hr1, hr2]
  have hnorm_I₁ : ‖∫ u in (0 : ℝ)..2,
      Complex.exp ((Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ)) * u)‖ ≤
      2 * r / (1 - r) := by
    rw [_root_.integral_exp_mul_complex hc₁, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      norm_div]
    have hexp1 : Complex.exp (Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) =
        Complex.exp (Complex.I * ((2 * r * Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ) =
          Complex.I * ((2 * r * Real.pi : ℝ) : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hnum : ‖Complex.exp (Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) - 1‖ ≤
        2 * r * Real.pi := by
      rw [hexp1]
      exact (norm_exp_I_mul_sub_one_le _).trans_eq (abs_of_nonneg (by positivity))
    have hden : ‖Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ)‖ = (1 - r) * Real.pi := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_neg (by linarith : r - 1 < 0), abs_of_pos Real.pi_pos]
      ring
    rw [hden]
    have hden_pos : 0 ≤ (1 - r) * Real.pi := mul_nonneg (by linarith) Real.pi_pos.le
    calc ‖Complex.exp (Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) - 1‖ /
          ((1 - r) * Real.pi)
        ≤ (2 * r * Real.pi) / ((1 - r) * Real.pi) := div_le_div_of_nonneg_right hnum hden_pos
      _ = 2 * r / (1 - r) := by field_simp [Real.pi_ne_zero]
  have hnorm_I₂ : ‖∫ u in (0 : ℝ)..2,
      Complex.exp ((-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ)) * u)‖ ≤
      2 * r / (1 + r) := by
    rw [_root_.integral_exp_mul_complex hc₂, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      norm_div]
    have hexp2 : Complex.exp (-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) =
        Complex.exp (Complex.I * ((-(2 * r * Real.pi) : ℝ) : ℂ)) := by
      have harg : -Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ) =
          Complex.I * ((-(2 * r * Real.pi) : ℝ) : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hnum : ‖Complex.exp (-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) - 1‖ ≤
        2 * r * Real.pi := by
      rw [hexp2]
      refine (norm_exp_I_mul_sub_one_le _).trans_eq ?_
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hden : ‖-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ)‖ = (1 + r) * Real.pi := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by linarith : 0 < r + 1), abs_of_pos Real.pi_pos]
      ring
    rw [hden]
    calc ‖Complex.exp (-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ) * (2 : ℝ)) - 1‖ /
          ((1 + r) * Real.pi)
        ≤ (2 * r * Real.pi) / ((1 + r) * Real.pi) := by gcongr
      _ = 2 * r / (1 + r) := by field_simp [Real.pi_ne_zero]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hneg_exp : ‖Complex.exp (-Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ))‖ = 1 := by
    have harg : -Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ) =
        Complex.I * ((-((a : ℝ) ^ n * Real.pi * x) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hpos_exp : ‖Complex.exp (Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ))‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have hnorm_sum :
      ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ)) *
          (∫ u in (0 : ℝ)..2, Complex.exp ((Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ)) * u)) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ)) *
          (∫ u in (0 : ℝ)..2, Complex.exp ((-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ)) * u))‖ ≤
        (8 / 3 : ℝ) * r := by
    calc _ ≤ ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ)) *
          (∫ u in (0 : ℝ)..2, Complex.exp ((Complex.I * (((r - 1) * Real.pi : ℝ) : ℂ)) * u))‖ +
        ‖(1 / 2 : ℂ) * Complex.exp (-Complex.I * (((a : ℝ) ^ n * Real.pi * x : ℝ) : ℂ)) *
          (∫ u in (0 : ℝ)..2, Complex.exp ((-Complex.I * (((r + 1) * Real.pi : ℝ) : ℂ)) * u))‖ :=
        norm_add_le _ _
      _ ≤ (1 / 2) * (2 * r / (1 - r)) + (1 / 2) * (2 * r / (1 + r)) := by
        rw [norm_mul, norm_mul, h12, hpos_exp, mul_one,
          norm_mul, norm_mul, h12, hneg_exp, mul_one]
        gcongr
      _ = 2 * r / (1 - r ^ 2) := by
        have h1 : 1 - r ≠ 0 := by linarith
        have h2 : 1 + r ≠ 0 := by linarith
        have h3 : 1 - r ^ 2 ≠ 0 := by nlinarith
        field_simp [h1, h2, h3]; ring
      _ ≤ (8 / 3 : ℝ) * r := by
        have hsq : 3 / 4 ≤ 1 - r ^ 2 := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith
  have hb_norm : ‖(b ^ n : ℂ)‖ = b ^ n := by
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hb0 n)]
  rw [norm_mul, hb_norm]
  calc b ^ n * _ ≤ b ^ n * ((8 / 3 : ℝ) * r) := by gcongr
    _ = (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * ((a : ℝ) * b) ^ n := by
      dsimp only [r]; rw [mul_pow]; ring

private lemma weierstrassIntegral_tsum (a : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (x : ℝ) (m : ℕ) :
    (∫ u in (0 : ℝ)..2, ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) -
        weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u)) =
      ∑' n : ℕ, ∫ u in (0 : ℝ)..2, weierstrassTerm a b x m n u := by
  have hcont_w : Continuous (weierstrassFun a b) := continuous_weierstrassFun a hb0 hb1
  have hint_sub : IntervalIntegrable
      (fun u ↦ ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * Real.pi * u)) MeasureTheory.volume 0 2 :=
    Continuous.intervalIntegrable (by fun_prop) 0 2
  have hint_const : IntervalIntegrable
      (fun u ↦ ((weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u))
      MeasureTheory.volume 0 2 :=
    Continuous.intervalIntegrable (by fun_prop) 0 2
  have hconst_zero : (∫ u in (0 : ℝ)..2, ((weierstrassFun a b x : ℝ) : ℂ) *
      Complex.exp (-Complex.I * Real.pi * u)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hcast : ∀ u : ℝ, -Complex.I * Real.pi * u =
        Complex.I * ((((-1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * u := fun u ↦ by push_cast; ring
    simp_rw [hcast]
    rw [intervalIntegral_exp_zero_two_int (by norm_num : (-1 : ℤ) ≠ 0), mul_zero]
  have hsplit : (fun u ↦ ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) -
        weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u)) =
      fun u ↦ ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * Real.pi * u) -
        ((weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u) := by
    ext u; push_cast; ring
  rw [hsplit, intervalIntegral.integral_sub hint_sub hint_const, hconst_zero, sub_zero]
  have hseries : (fun u ↦ ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * Real.pi * u)) =
      fun u ↦ ∑' n : ℕ, weierstrassTerm a b x m n u := by
    ext u
    have hsum : Summable (fun n : ℕ ↦
        ((b ^ n * Real.cos ((a : ℝ) ^ n * Real.pi * (x + (a : ℝ)⁻¹ ^ m * u)) : ℝ) : ℂ)) := by
      rw [Complex.summable_ofReal]
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one hb0 hb1) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 n)]
      exact mul_le_of_le_one_right (pow_nonneg hb0 n) (Real.abs_cos_le_one _)
    rw [weierstrassFun_def, Complex.ofReal_tsum, ← hsum.tsum_mul_right]
    rfl
  rw [hseries]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (weierstrassTerm a b x m n)
      (MeasureTheory.volume.restrict (Set.Ioc 0 2)) := fun n ↦
    (by unfold weierstrassTerm; fun_prop : Continuous (weierstrassTerm a b x m n)).integrableOn_Ioc
  have hF_bound : ∀ n : ℕ,
      ∫ u in Set.Ioc (0 : ℝ) 2, ‖weierstrassTerm a b x m n u‖ ≤ 2 * b ^ n := fun n ↦ by
    have hle : ∀ u ∈ Set.Ioc (0 : ℝ) 2, ‖weierstrassTerm a b x m n u‖ ≤ b ^ n := fun u _ ↦ by
      have hexp : ‖Complex.exp (-Complex.I * Real.pi * u)‖ = 1 := by
        have harg : -Complex.I * Real.pi * u = Complex.I * ((-(Real.pi * u) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [weierstrassTerm, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hb0 n)]
      exact mul_le_of_le_one_right (pow_nonneg hb0 n) (Real.abs_cos_le_one _)
    calc ∫ u in Set.Ioc (0 : ℝ) 2, ‖weierstrassTerm a b x m n u‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) 2, b ^ n :=
          MeasureTheory.setIntegral_mono_on (hF_int n).norm
            (MeasureTheory.integrableOn_const (hs := by simp)) measurableSet_Ioc hle
      _ = 2 * b ^ n := by
        simp [Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hF_sum : Summable fun n : ℕ ↦
      ∫ u in Set.Ioc (0 : ℝ) 2, ‖weierstrassTerm a b x m n u‖ :=
    Summable.of_nonneg_of_le (fun n ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hF_bound ((summable_geometric_of_lt_one hb0 hb1).mul_left 2)
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm

private lemma weierstrassIntegral_norm_lower {a : ℕ} (ha2 : 2 ≤ a) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hab1 : 1 < (a : ℝ) * b) (x : ℝ) (m : ℕ) :
    b ^ m * (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1)) ≤
      ‖∫ u in (0 : ℝ)..2, ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) -
        weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u)‖ := by
  rw [weierstrassIntegral_tsum a hb0.le hb1 x m]
  let I : ℕ → ℂ := fun n ↦ ∫ u in (0 : ℝ)..2, weierstrassTerm a b x m n u
  have hsum_eq : ∑' n : ℕ, I n = (∑ n ∈ Finset.range m, I n) + I m := by
    rw [tsum_eq_sum (s := Finset.range (m + 1)), Finset.sum_range_succ]
    intro n hn
    exact weierstrassTermIntegral_gt ha2 b x (by simpa [Finset.mem_range, not_lt] using hn)
  have hhead_le : ‖∑ n ∈ Finset.range m, I n‖ ≤ (8 / 3 : ℝ) * b ^ m / ((a : ℝ) * b - 1) := by
    have hterm_le : ∀ n ∈ Finset.range m,
        ‖I n‖ ≤ (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * ((a : ℝ) * b) ^ n :=
      fun n hn ↦ weierstrassTermIntegral_lt_norm_le ha2 hb0.le x (Finset.mem_range.mp hn)
    have hgeom : ∑ n ∈ Finset.range m, ((a : ℝ) * b) ^ n =
        (((a : ℝ) * b) ^ m - 1) / ((a : ℝ) * b - 1) := geom_sum_eq hab1.ne' m
    have hpow_le : ((a : ℝ) * b) ^ m - 1 ≤ ((a : ℝ) * b) ^ m := sub_le_self _ zero_le_one
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ‖∑ n ∈ Finset.range m, I n‖
        ≤ ∑ n ∈ Finset.range m, ‖I n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range m, (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * ((a : ℝ) * b) ^ n :=
          Finset.sum_le_sum hterm_le
      _ = (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * ∑ n ∈ Finset.range m, ((a : ℝ) * b) ^ n := by
          rw [← Finset.mul_sum]
      _ = (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * ((((a : ℝ) * b) ^ m - 1) / ((a : ℝ) * b - 1)) := by
          rw [hgeom]
      _ ≤ (8 / 3 : ℝ) * (a : ℝ)⁻¹ ^ m * (((a : ℝ) * b) ^ m / ((a : ℝ) * b - 1)) := by
          gcongr
      _ = (8 / 3 : ℝ) * b ^ m / ((a : ℝ) * b - 1) := by
          rw [mul_pow, inv_pow]; field_simp [ha0]
  have hIm : ‖I m‖ = b ^ m := weierstrassTermIntegral_eq_self (by omega) hb0.le x m
  have htri : ‖I m‖ ≤ ‖∑ n ∈ Finset.range m, I n‖ + ‖∑' n : ℕ, I n‖ := by
    rw [hsum_eq]
    simpa [add_sub_cancel_left] using norm_add_le (-(∑ n ∈ Finset.range m, I n))
      ((∑ n ∈ Finset.range m, I n) + I m)
  rw [hIm] at htri
  have h_eq : b ^ m * (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1)) =
      b ^ m - (8 / 3 : ℝ) * b ^ m / ((a : ℝ) * b - 1) := by ring
  linarith

private lemma weierstrassIntegral_norm_upper {α b : ℝ} {a : ℕ} (ha : 0 < a) (hα : 1 < α)
    {x L δ : ℝ}
    (hhold : ∀ t ∈ Set.Ico (0 : ℝ) (δ ^ α),
      |weierstrassFun a b (x + t) - weierstrassFun a b x| ≤ (|L| + 1) * t ^ (1 / α))
    {m : ℕ} (hm : 2 * (a : ℝ)⁻¹ ^ m < δ ^ α) :
    ‖∫ u in (0 : ℝ)..2, ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) -
        weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u)‖ ≤
      2 * (|L| + 1) * (2 : ℝ) ^ (1 / α) * ((a : ℝ) ^ (1 / α))⁻¹ ^ m := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hα0 : 0 < α := zero_lt_one.trans hα
  let C : ℝ := (|L| + 1) * (2 : ℝ) ^ (1 / α) * ((a : ℝ) ^ (1 / α))⁻¹ ^ m
  have hpow_eq : (2 * (a : ℝ)⁻¹ ^ m) ^ (1 / α) =
      (2 : ℝ) ^ (1 / α) * ((a : ℝ) ^ (1 / α))⁻¹ ^ m := by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg (inv_nonneg.mpr ha_pos.le) m), inv_pow,
      Real.inv_rpow (pow_nonneg ha_pos.le m), ← Real.rpow_natCast (a : ℝ) m,
      ← Real.rpow_mul ha_pos.le, mul_comm (m : ℝ) (1 / α),
      Real.rpow_mul ha_pos.le, Real.rpow_natCast, inv_pow]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 2,
      ‖((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) - weierstrassFun a b x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * Real.pi * u)‖ ≤ C := fun u hu ↦ by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have hexp : ‖Complex.exp (-Complex.I * Real.pi * u)‖ = 1 := by
      have harg : -Complex.I * Real.pi * u = Complex.I * ((-(Real.pi * u) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    have ht_nonneg : 0 ≤ (a : ℝ)⁻¹ ^ m * u :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr ha_pos.le) m) hu.1.le
    have ht_le : (a : ℝ)⁻¹ ^ m * u ≤ 2 * (a : ℝ)⁻¹ ^ m := by
      calc (a : ℝ)⁻¹ ^ m * u ≤ (a : ℝ)⁻¹ ^ m * 2 :=
            mul_le_mul_of_nonneg_left hu.2 (pow_nonneg (inv_nonneg.mpr ha_pos.le) m)
        _ = 2 * (a : ℝ)⁻¹ ^ m := mul_comm _ _
    have ht_lt : (a : ℝ)⁻¹ ^ m * u < δ ^ α := ht_le.trans_lt hm
    have hdiff := hhold ((a : ℝ)⁻¹ ^ m * u) ⟨ht_nonneg, ht_lt⟩
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) - weierstrassFun a b x|
        ≤ (|L| + 1) * ((a : ℝ)⁻¹ ^ m * u) ^ (1 / α) := hdiff
      _ ≤ (|L| + 1) * (2 * (a : ℝ)⁻¹ ^ m) ^ (1 / α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht_nonneg ht_le (one_div_pos.mpr hα0).le) (by positivity)
      _ = C := by dsimp only [C]; rw [hpow_eq, mul_assoc]
  calc ‖∫ u in (0 : ℝ)..2, ((weierstrassFun a b (x + (a : ℝ)⁻¹ ^ m * u) -
        weierstrassFun a b x : ℝ) : ℂ) * Complex.exp (-Complex.I * Real.pi * u)‖
      ≤ C * |2 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 2 * (|L| + 1) * (2 : ℝ) ^ (1 / α) * ((a : ℝ) ^ (1 / α))⁻¹ ^ m := by
        dsimp only [C]; rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- Weierstrass's continuous nowhere right-`p`-differentiable function theorem: if `1 < α`,
`0 < b < 1`, `0 < a`, and `1 + (3 / 2) * π < a ^ (1 / α) * b`, then `weierstrassFun a b` has no
right `p`-derivative at any `x : ℝ` for the kernel `p(t, h) = t + h ^ α`. -/
theorem not_hasPDerivRightAt_weierstrassFun {α b : ℝ} {a : ℕ} (hα : 1 < α)
    (hb0 : 0 < b) (hb1 : b < 1) (ha : 0 < a)
    (hcond : 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) ^ (1 / α) * b) (x L : ℝ) :
    ¬ HasPDerivRightAt (fun t h ↦ t + h ^ α) (weierstrassFun a b) L x := by
  intro hderiv
  have ha1 : (1 : ℝ) < a := by
    by_contra hle
    have hle' : (a : ℝ) ≤ 1 := le_of_not_gt hle
    have hpow : (a : ℝ) ^ (1 / α) ≤ 1 :=
      Real.rpow_le_one (Nat.cast_nonneg a) hle' (one_div_pos.mpr (zero_lt_one.trans hα)).le
    have hmul : (a : ℝ) ^ (1 / α) * b < 1 := by nlinarith
    linarith [Real.pi_pos]
  have ha2 : 2 ≤ a := by
    have : 1 < a := Nat.one_lt_cast.mp ha1
    omega
  have ha_rpow_lt : (a : ℝ) ^ (1 / α) < a := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt ha1 ((div_lt_one (zero_lt_one.trans hα)).mpr hα)
  have hab_gt : 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) * b := by nlinarith
  have hc0 : 0 < 1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1) := by
    have hpi : 8 / 3 < (3 / 2 : ℝ) * Real.pi := by linarith [Real.pi_gt_three]
    have hden : 8 / 3 < (a : ℝ) * b - 1 := by linarith
    rw [sub_pos, div_lt_one (by linarith)]
    exact hden
  obtain ⟨δ, hδ, hhold⟩ := weierstrass_holder_bound hα hderiv
  have hinv_lt : (a : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
  have htend_inv : Tendsto (fun m : ℕ ↦ 2 * (a : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg a))
      hinv_lt).const_mul 2
  have hev_m : ∀ᶠ m : ℕ in atTop, 2 * (a : ℝ)⁻¹ ^ m < δ ^ α :=
    htend_inv.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos hδ α))
  have hconst_gt : 1 < (a : ℝ) ^ (1 / α) * b := by linarith [Real.pi_pos]
  have htend_top : Tendsto (fun m : ℕ ↦ ((a : ℝ) ^ (1 / α) * b) ^ m *
      (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hconst_gt).atTop_mul_const hc0
  let B : ℝ := 2 * (|L| + 1) * (2 : ℝ) ^ (1 / α)
  have hev_big : ∀ᶠ m : ℕ in atTop, B < ((a : ℝ) ^ (1 / α) * b) ^ m *
      (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1)) := htend_top.eventually_gt_atTop B
  obtain ⟨m, hm, hbig⟩ := (hev_m.and hev_big).exists
  have hlow := weierstrassIntegral_norm_lower ha2 hb0 hb1 (by linarith [Real.pi_pos]) x m
  have hupp := weierstrassIntegral_norm_upper ha hα hhold hm
  have hpow_pos : 0 < ((a : ℝ) ^ (1 / α)) ^ m := pow_pos (Real.rpow_pos_of_pos (by linarith) _) m
  have hmul_le : ((a : ℝ) ^ (1 / α) * b) ^ m * (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1)) ≤ B := by
    have hcomb := hlow.trans hupp
    have h1 := mul_le_mul_of_nonneg_left hcomb hpow_pos.le
    have heqL : ((a : ℝ) ^ (1 / α)) ^ m * (b ^ m * (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1))) =
        ((a : ℝ) ^ (1 / α) * b) ^ m * (1 - (8 / 3 : ℝ) / ((a : ℝ) * b - 1)) := by
      rw [mul_pow]; ring
    have heqR : ((a : ℝ) ^ (1 / α)) ^ m * (2 * (|L| + 1) * (2 : ℝ) ^ (1 / α) *
        ((a : ℝ) ^ (1 / α))⁻¹ ^ m) = B := by
      dsimp only [B]
      rw [inv_pow, mul_left_comm, mul_inv_cancel₀ hpow_pos.ne', mul_one]
    linarith [heqL, heqR]
  linarith

/-- Classical nowhere differentiability of `weierstrassFun a b` when `1 < α`, `0 < b < 1`,
`0 < a`, and `1 + (3 / 2) * π < a ^ (1 / α) * b`. -/
theorem not_differentiableAt_weierstrassFun {α b : ℝ} {a : ℕ} (hα : 1 < α)
    (hb0 : 0 < b) (hb1 : b < 1) (ha : 0 < a)
    (hcond : 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) ^ (1 / α) * b) (x : ℝ) :
    ¬ DifferentiableAt ℝ (weierstrassFun a b) x := by
  intro hdiff
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpow_lim : Tendsto (fun h : ℝ ↦ h ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun h : ℝ ↦ h ^ α) 0 :=
      (Real.continuous_rpow_const hα0.le).continuousAt
    simpa [Real.zero_rpow hα0.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hshift : Tendsto (fun h : ℝ ↦ x + h ^ α) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hpow_lim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hpos
    exact ne_of_gt (lt_add_of_pos_right x (Real.rpow_pos_of_pos hpos α))
  have hslope : Tendsto (fun h : ℝ ↦ (weierstrassFun a b (x + h ^ α) - weierstrassFun a b x) /
      h ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (weierstrassFun a b) x)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope_def_field]
  have hrem : Tendsto (fun h : ℝ ↦ h ^ (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun h : ℝ ↦ h ^ (α - 1)) 0 :=
      (Real.continuous_rpow_const hα1.le).continuousAt
    simpa [Real.zero_rpow hα1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR : HasPDerivRightAt (fun t h ↦ t + h ^ α) (weierstrassFun a b) 0 x := by
    rw [hasPDerivRightAt_iff]
    have hprod := hslope.mul hrem
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hpos
    have hpos' : 0 < h := hpos
    have hpow_split : h ^ α = h * h ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hpos', Real.rpow_one]
    rw [hpow_split, div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hpos' _).ne']
  exact not_hasPDerivRightAt_weierstrassFun hα hb0 hb1 ha hcond x 0 hR

/-- Nowhere `p`-differentiability of `weierstrassFun a b` for `p(t, h) = t + h ^ α`
(`1 < α`). -/
theorem not_pDifferentiableAt_weierstrassFun {α b : ℝ} {a : ℕ} (hα : 1 < α)
    (hb0 : 0 < b) (hb1 : b < 1) (ha : 0 < a)
    (hcond : 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) ^ (1 / α) * b) (x : ℝ) :
    ¬ PDifferentiableAt (fun t h ↦ t + h ^ α) (weierstrassFun a b) x := by
  rw [pDifferentiableAt_def]
  rintro ⟨L, hL⟩
  exact not_hasPDerivRightAt_weierstrassFun hα hb0 hb1 ha hcond x L
    (hasPDerivAt_hasPDerivRightAt hL)

/-- Nowhere `p`-differentiability of `weierstrassFun a b` for the symmetric kernel
`p(t, h) = t + |h| ^ α` (`1 < α`). -/
theorem not_pDifferentiableAt_weierstrassFun_abs {α b : ℝ} {a : ℕ} (hα : 1 < α)
    (hb0 : 0 < b) (hb1 : b < 1) (ha : 0 < a)
    (hcond : 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) ^ (1 / α) * b) (x : ℝ) :
    ¬ PDifferentiableAt (fun t h ↦ t + |h| ^ α) (weierstrassFun a b) x := by
  rw [pDifferentiableAt_def]
  rintro ⟨L, hL⟩
  have hR := hasPDerivAt_hasPDerivRightAt hL
  rw [hasPDerivRightAt_iff] at hR
  have hR' : HasPDerivRightAt (fun t h ↦ t + h ^ α) (weierstrassFun a b) L x := by
    rw [hasPDerivRightAt_iff]
    refine hR.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hpos
    have hpos' : 0 < h := hpos
    simp [abs_of_pos hpos']
  exact not_hasPDerivRightAt_weierstrassFun hα hb0 hb1 ha hcond x L hR'

/-- Existence of continuous nowhere `p`-differentiable Weierstrass functions for every `α > 1`
(Abstract and Section 5.2): for every `α > 1`, there exist `a : ℕ` and `b : ℝ` satisfying
`0 < a`, `0 < b < 1`, and `1 + (3 / 2) * π < a ^ (1 / α) * b`, such that `t + |h| ^ α` has
vanishing partial derivative at `h = 0` for every `t`, while `weierstrassFun a b` is continuous
on `ℝ`, nowhere classically differentiable, and nowhere `p`-differentiable with respect to both
`t + h ^ α` and `t + |h| ^ α`. -/
theorem exists_weierstrassFun_nowhere_pDifferentiable {α : ℝ} (hα : 1 < α) :
    ∃ (a : ℕ) (b : ℝ),
      0 < a ∧ 0 < b ∧ b < 1 ∧ 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) ^ (1 / α) * b ∧
      (∀ t : ℝ, HasDerivAt (fun h : ℝ ↦ t + |h| ^ α) 0 0 ∧
        deriv (fun h : ℝ ↦ t + |h| ^ α) 0 = 0) ∧
      Continuous (weierstrassFun a b) ∧
      (∀ x : ℝ, ¬ DifferentiableAt ℝ (weierstrassFun a b) x) ∧
      (∀ x : ℝ, ¬ PDifferentiableAt (fun t h ↦ t + h ^ α) (weierstrassFun a b) x) ∧
      (∀ x : ℝ, ¬ PDifferentiableAt (fun t h ↦ t + |h| ^ α) (weierstrassFun a b) x) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let C : ℝ := 2 * (1 + (3 / 2 : ℝ) * Real.pi)
  have hC : 0 < C := by dsimp only [C]; linarith [Real.pi_pos]
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt (C ^ α)
  let a : ℕ := max a₀ 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right a₀ 1)
  have hCa : C ^ α < (a : ℝ) := lt_of_lt_of_le ha₀ (Nat.cast_le.mpr (le_max_left a₀ 1))
  have hcond : 1 + (3 / 2 : ℝ) * Real.pi < (a : ℝ) ^ (1 / α) * (1 / 2 : ℝ) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le α) hCa (one_div_pos.mpr hα0)
    rw [← Real.rpow_mul hC.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at hpow
    dsimp only [C] at hpow
    linarith
  have hkernel : ∀ t : ℝ, HasDerivAt (fun h : ℝ ↦ t + |h| ^ α) 0 0 ∧
      deriv (fun h : ℝ ↦ t + |h| ^ α) 0 = 0 := fun t ↦ by
    have hd : HasDerivAt (fun h : ℝ ↦ t + |h| ^ α) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (α - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (α - 1)) 0 :=
          ((Real.continuous_rpow_const hα1.le).comp continuous_abs).continuousAt
        simpa [Real.zero_rpow hα1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hne
      have habs_pos : 0 < |h| := abs_pos.mpr hne
      rw [slope_def_field, Real.norm_eq_abs, abs_zero, Real.zero_rpow hα0.ne', add_zero,
        add_sub_cancel_left, sub_zero, abs_div, abs_of_nonneg (Real.rpow_nonneg habs_pos.le α),
        Real.rpow_sub habs_pos, Real.rpow_one]
    exact ⟨hd, hd.deriv⟩
  exact ⟨a, 1 / 2, ha, by norm_num, by norm_num, hcond, hkernel,
    continuous_weierstrassFun a (by norm_num) (by norm_num),
    not_differentiableAt_weierstrassFun hα (by norm_num) (by norm_num) ha hcond,
    not_pDifferentiableAt_weierstrassFun hα (by norm_num) (by norm_num) ha hcond,
    not_pDifferentiableAt_weierstrassFun_abs hα (by norm_num) (by norm_num) ha hcond⟩

end Papers.arxiv_2204_12450
