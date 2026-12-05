module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2202_07425.Basics

import Mathlib.Analysis.Calculus.Taylor

/-!
# Banach-Space Moduli of Continuity, Caputo Fractional Calculus, and Fractional Taylor Formulas

Formalizes moduli of continuity $\omega_1$, Definitions 15 & 17,
Lemmas 16 & 18, Convention 21, Theorems 19 & 20
(, , eqs. –), and Theorems 27 & 28
(, , eqs. –) of George A. Anastassiou,
*"Algebraic function based Banach space valued ordinary and fractional neural network
approximations"* (`arXiv:2202.07425v1`):

- specializations `modulusOn` and `modulusReal` of `Metric.modulusOfContinuityOn` and
  `Metric.modulusOfContinuity` from `PaperLib.Analysis.Approximation.Korovkin`, the uniform
  continuity equivalence `uniformContinuous_iff_tendsto_modulusReal`, sliding interval modulus
  continuity, and the interval sup-norm `supNormOn`;
- left and right Caputo–Bochner fractional derivatives `caputoLeft`, `caputoRight`, and their
  interval-intrinsic counterparts `caputoLeftWithin` and `caputoRightWithin` on $[a, b]$ built on
  `MeasureTheory.caputoDerivOrder` and `MeasureTheory.caputoDerivRightOrder`, together with the
  full-order left and right Caputo–Bochner Taylor expansions.

## Main declarations

- `Papers.arxiv_2202_07425.modulusOn`, `Papers.arxiv_2202_07425.modulusReal`,
  `Papers.arxiv_2202_07425.uniformContinuous_iff_tendsto_modulusReal`,
  `Papers.arxiv_2202_07425.supNormOn`,
  `Papers.arxiv_2202_07425.continuousOn_modulusOn_right`,
  `Papers.arxiv_2202_07425.continuousOn_modulusOn_left`
- `Papers.arxiv_2202_07425.caputoLeft`, `Papers.arxiv_2202_07425.caputoRight`,
  `Papers.arxiv_2202_07425.caputoLeftWithin`, `Papers.arxiv_2202_07425.caputoRightWithin`,
  `Papers.arxiv_2202_07425.caputoLeft_self`, `Papers.arxiv_2202_07425.caputoRight_self`
- `Papers.arxiv_2202_07425.taylor_left_caputo_within`,
  `Papers.arxiv_2202_07425.taylor_left_caputo`,
  `Papers.arxiv_2202_07425.taylor_right_caputo_within`,
  `Papers.arxiv_2202_07425.taylor_right_caputo`

## Source correspondence

- Section 2 ($\omega_1(f, \delta)_{[a, b]}$, $\omega_1(f, \delta)$):
  `modulusOn`, `modulusReal`, `uniformContinuous_iff_tendsto_modulusReal`, `supNormOn`,
  `tendsto_modulusOn_zero`, `tendsto_modulusReal_zero`
- Definitions 15 & 17, Lemmas 16 & 18, Convention 21 (–):
  `caputoLeft`, `caputoRight`, `caputoLeftWithin`, `caputoRightWithin`,
  `caputoLeft_self`, `caputoRight_self`, `caputoLeft_of_lt`, `caputoRight_of_gt`
- Theorems 19 & 20 (, , eqs. , ):
  `taylor_left_caputo_within`, `taylor_left_caputo`, `taylor_right_caputo_within`,
  `taylor_right_caputo`
- Theorems 27 & 28 (, , eqs. , ):
  `continuousOn_modulusOn_right`, `continuousOn_modulusOn_left`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Pointwise

namespace Papers.arxiv_2202_07425

/-! ### Moduli of Continuity and Uniform Norms -/

section ModuliAndNorms

variable {E : Type*} [SeminormedAddCommGroup E]

/-- First modulus of continuity $\omega_1(f, \delta)_{[a, b]} =
\sup \{ \|f(x) - f(y)\| : x, y \in [a, b],\, |x - y| \le \delta \}$, specialized from
`Metric.modulusOfContinuityOn`. -/
noncomputable abbrev modulusOn (f : ℝ → E) (a b δ : ℝ) : ℝ :=
  Metric.modulusOfContinuityOn f (Icc a b) δ

/-- Definitional equation for `modulusOn`. -/
lemma modulusOn_def (f : ℝ → E) (a b δ : ℝ) :
    modulusOn f a b δ = sSup ((fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖) ''
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ dist p.1 p.2 ≤ max 0 δ}) :=
  Metric.modulusOfContinuityOn_def f (Icc a b) δ

/-- Whole-line modulus of continuity $\omega_1(f, \delta) =
\sup \{ \|f(x) - f(y)\| : x, y \in \mathbb{R},\, |x - y| \le \delta \}$, specialized from
`Metric.modulusOfContinuity`. -/
noncomputable abbrev modulusReal (f : ℝ → E) (δ : ℝ) : ℝ :=
  Metric.modulusOfContinuity f δ

/-- Definitional equation for `modulusReal`. -/
lemma modulusReal_def (f : ℝ → E) (δ : ℝ) :
    modulusReal f δ = Metric.modulusOfContinuityOn f Set.univ δ :=
  Metric.modulusOfContinuity_apply f δ

/-- Uniform sup-norm on $[a, b]$: $\|f\|_{\infty, [a, b]} = \sup_{x \in [a, b]} \|f(x)\|$. -/
noncomputable def supNormOn (f : ℝ → E) (a b : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc a b)

/-- Definitional equation for `supNormOn`. -/
lemma supNormOn_def (f : ℝ → E) (a b : ℝ) :
    supNormOn f a b = sSup ((fun x : ℝ ↦ ‖f x‖) '' Icc a b) := by
  unfold supNormOn
  rfl

theorem modulusOn_nonneg (f : ℝ → E) (a b δ : ℝ) : 0 ≤ modulusOn f a b δ :=
  Metric.modulusOfContinuityOn_nonneg f (Icc a b) δ

theorem modulusReal_nonneg (f : ℝ → E) (δ : ℝ) : 0 ≤ modulusReal f δ :=
  Metric.modulusOfContinuity_nonneg f δ

theorem supNormOn_nonneg (f : ℝ → E) (a b : ℝ) : 0 ≤ supNormOn f a b :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

theorem norm_sub_le_modulusOn {f : ℝ → E} {a b δ x y : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : |x - y| ≤ δ) :
    ‖f x - f y‖ ≤ modulusOn f a b δ :=
  Metric.norm_sub_le_modulusOfContinuityOn (isCompact_Icc.image_of_continuousOn hf).isBounded
    hx hy hxy

theorem modulusOn_le {f : ℝ → E} {a b δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| ≤ δ → ‖f x - f y‖ ≤ C) :
    modulusOn f a b δ ≤ C := by
  change Metric.modulusOfContinuityOn f (Icc a b) δ ≤ C
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Metric.modulusOfContinuityOn_of_nonpos f (Icc a b) hδ]
    exact hC
  · refine Real.sSup_le ?_ hC
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    rw [max_eq_right hδ.le, Real.dist_eq] at hxy
    exact h x hx y hy hxy

theorem modulusOn_mono {f : ℝ → E} {a b δ₁ δ₂ : ℝ} (hf : ContinuousOn f (Icc a b))
    (hδ : δ₁ ≤ δ₂) :
    modulusOn f a b δ₁ ≤ modulusOn f a b δ₂ :=
  Metric.modulusOfContinuityOn_mono (isCompact_Icc.image_of_continuousOn hf).isBounded hδ

theorem modulusOn_subset {f : ℝ → E} {a b c d δ : ℝ} (hf : ContinuousOn f (Icc a b))
    (hsub : Icc c d ⊆ Icc a b) :
    modulusOn f c d δ ≤ modulusOn f a b δ :=
  Metric.modulusOfContinuityOn_subset hsub (isCompact_Icc.image_of_continuousOn hf).isBounded δ

theorem tendsto_modulusOn_zero {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (modulusOn f a b) (𝓝 0) (𝓝 0) := by
  have hpos := Metric.tendsto_modulusOfContinuityOn_of_isCompact isCompact_Icc hf
  rw [Metric.tendsto_nhdsWithin_nhds] at hpos
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ⟩ := hpos ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ_lt ↦ ?_⟩
  change dist (Metric.modulusOfContinuityOn f (Icc a b) δ) 0 < ε
  rcases le_or_gt δ 0 with hle | hgt
  · rw [Metric.modulusOfContinuityOn_of_nonpos f (Icc a b) hle, dist_self]
    exact hε
  · exact hδ hgt hδ_lt

theorem norm_le_supNormOn {f : ℝ → E} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ supNormOn f a b :=
  le_csSup (isCompact_Icc.bddAbove_image hf.norm) ⟨x, hx, rfl⟩

theorem supNormOn_le {f : ℝ → E} {a b M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) :
    supNormOn f a b ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hM

theorem supNormOn_mono_domain {f : ℝ → E} {a b c d : ℝ} (hf : ContinuousOn f (Icc a b))
    (hsub : Icc c d ⊆ Icc a b) :
    supNormOn f c d ≤ supNormOn f a b :=
  supNormOn_le (supNormOn_nonneg f a b) fun _ hx ↦ norm_le_supNormOn hf (hsub hx)

theorem norm_sub_le_modulusReal {f : ℝ → E} (hbd : Bornology.IsBounded (Set.range f))
    {δ x y : ℝ} (hxy : |x - y| ≤ δ) :
    ‖f x - f y‖ ≤ modulusReal f δ :=
  Metric.norm_sub_le_modulusOfContinuityOn (by simpa using hbd) (mem_univ x) (mem_univ y) hxy

theorem modulusReal_le {f : ℝ → E} {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ℝ, |x - y| ≤ δ → ‖f x - f y‖ ≤ C) :
    modulusReal f δ ≤ C := by
  change Metric.modulusOfContinuity f δ ≤ C
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Metric.modulusOfContinuity_of_nonpos f hδ]
    exact hC
  · refine Real.sSup_le ?_ hC
    rintro _ ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩
    rw [max_eq_right hδ.le, Real.dist_eq] at hxy
    exact h x y hxy

/-- Whole-line uniform continuity equivalence $f \in C_{uB}(\mathbb{R}, E) \iff
\lim_{\delta \to 0^+} \omega_1(f, \delta) = 0$ for bounded $f : \mathbb{R} \to E$. -/
theorem uniformContinuous_iff_tendsto_modulusReal {f : ℝ → E}
    (hbd : Bornology.IsBounded (Set.range f)) :
    UniformContinuous f ↔ Tendsto (modulusReal f) (𝓝[>] 0) (𝓝 0) :=
  Metric.uniformContinuous_iff_tendsto_modulusOfContinuity hbd

theorem tendsto_modulusReal_zero {f : ℝ → E}
    (hf : UniformContinuous f) (hbd : Bornology.IsBounded (Set.range f)) :
    Tendsto (modulusReal f) (𝓝 0) (𝓝 0) := by
  have hpos := (uniformContinuous_iff_tendsto_modulusReal hbd).mp hf
  rw [Metric.tendsto_nhdsWithin_nhds] at hpos
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ⟩ := hpos ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ_lt ↦ ?_⟩
  change dist (Metric.modulusOfContinuity f δ) 0 < ε
  rcases le_or_gt δ 0 with hle | hgt
  · rw [Metric.modulusOfContinuity_of_nonpos f hle, dist_self]
    exact hε
  · exact hδ hgt hδ_lt

/-- Two-step modulus bound on $[a, b]$: if $|x - y| \le 2\delta$, then
$\|f(x) - f(y)\| \le 2 \omega_1(f, \delta)_{[a, b]}$. -/
theorem norm_sub_le_two_mul_modulusOn {f : ℝ → E} {a b δ x y : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : |x - y| ≤ 2 * δ) :
    ‖f x - f y‖ ≤ 2 * modulusOn f a b δ := by
  have hz : (x + y) / 2 ∈ Icc a b := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have hxz : |x - (x + y) / 2| ≤ δ := by
    rw [show x - (x + y) / 2 = (x - y) / 2 by ring, abs_div, h2]
    linarith
  have hzy : |(x + y) / 2 - y| ≤ δ := by
    rw [show (x + y) / 2 - y = (x - y) / 2 by ring, abs_div, h2]
    linarith
  calc ‖f x - f y‖ ≤ ‖f x - f ((x + y) / 2)‖ + ‖f ((x + y) / 2) - f y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ modulusOn f a b δ + modulusOn f a b δ :=
        add_le_add (norm_sub_le_modulusOn hf hx hz hxz) (norm_sub_le_modulusOn hf hz hy hzy)
    _ = 2 * modulusOn f a b δ := by ring

/-- Whole-line two-step modulus bound: if $|x - y| \le 2\delta$ and $f : \mathbb{R} \to E$ is
bounded, then $\|f(x) - f(y)\| \le 2 \omega_1(f, \delta)$. -/
theorem norm_sub_le_two_mul_modulusReal {f : ℝ → E} (hbd : Bornology.IsBounded (Set.range f))
    {δ x y : ℝ} (hxy : |x - y| ≤ 2 * δ) :
    ‖f x - f y‖ ≤ 2 * modulusReal f δ := by
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have hxz : |x - (x + y) / 2| ≤ δ := by
    rw [show x - (x + y) / 2 = (x - y) / 2 by ring, abs_div, h2]
    linarith
  have hzy : |(x + y) / 2 - y| ≤ δ := by
    rw [show (x + y) / 2 - y = (x - y) / 2 by ring, abs_div, h2]
    linarith
  calc ‖f x - f y‖ ≤ ‖f x - f ((x + y) / 2)‖ + ‖f ((x + y) / 2) - f y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ modulusReal f δ + modulusReal f δ :=
        add_le_add (norm_sub_le_modulusReal hbd hxz) (norm_sub_le_modulusReal hbd hzy)
    _ = 2 * modulusReal f δ := by ring

/-- Multi-step modulus bound on $[a, b]$: for $\delta > 0$ and $x, y \in [a, b]$,
$\|f(x) - f(y)\| \le \left(1 + \frac{|x - y|}{\delta}\right) \omega_1(f, \delta)_{[a, b]}$. -/
theorem norm_sub_le_one_add_div_mul_modulusOn {f : ℝ → E} {a b δ x y : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hδ : 0 < δ) :
    ‖f x - f y‖ ≤ (1 + |x - y| / δ) * modulusOn f a b δ := by
  have h := Metric.norm_sub_le_one_add_div_mul_modulusOfContinuityOn
    (convex_Icc a b) (isCompact_Icc.image_of_continuousOn hf).isBounded hx hy hδ
  rwa [Real.norm_eq_abs] at h

private lemma abs_max_sub_max_le_abs (u v x : ℝ) : |max u x - max v x| ≤ |u - v| := by
  simpa using abs_max_sub_max_le_max u x v x

private lemma abs_min_sub_min_le_abs (u v x : ℝ) : |min u x - min v x| ≤ |u - v| := by
  have h1 : min u x = -max (-u) (-x) := by rcases le_total u x with h | h <;> simp [h]
  have h2 : min v x = -max (-v) (-x) := by rcases le_total v x with h | h <;> simp [h]
  rw [h1, h2, show -max (-u) (-x) - -max (-v) (-x) = -(max (-u) (-x) - max (-v) (-x)) by ring,
    abs_neg]
  have hle := abs_max_sub_max_le_max (-u) (-x) (-v) (-x)
  simp only [sub_self, abs_zero, show (-u) - (-v) = -(u - v) by ring, abs_neg] at hle
  exact hle.trans (max_le le_rfl (abs_nonneg _))

private lemma norm_sub_triangle4 {a b c d : E} :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  calc ‖a - d‖ ≤ ‖a - b‖ + ‖b - d‖ := norm_sub_le_norm_sub_add_norm_sub a b d
    _ ≤ ‖a - b‖ + (‖b - c‖ + ‖c - d‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub b c d
    _ = ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by ring

private lemma modulusOn_right_le_add {F : ℝ × ℝ → E} {a b δ η ε : ℝ}
    (hF_unif : ∀ u₁ y₁ u₂ y₂ : ℝ, u₁ ∈ Icc a b → y₁ ∈ Icc a b → u₂ ∈ Icc a b → y₂ ∈ Icc a b →
      |u₁ - u₂| < η → |y₁ - y₂| < η → ‖F (u₁, y₁) - F (u₂, y₂)‖ < ε)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : |x - y| < η)
    (hcont_x : ContinuousOn (fun u ↦ F (u, x)) (Icc x b)) :
    modulusOn (fun u ↦ F (u, y)) y b δ ≤ modulusOn (fun u ↦ F (u, x)) x b δ + 2 * ε := by
  have hη_pos : 0 < η := (abs_nonneg (x - y)).trans_lt hxy
  have hε_nonneg : 0 ≤ ε :=
    (norm_nonneg _).trans (hF_unif x y x y hx hy hx hy
      (by simpa using hη_pos) (by simpa using hη_pos)).le
  refine modulusOn_le (add_nonneg (modulusOn_nonneg _ _ _ _) (mul_nonneg zero_le_two hε_nonneg))
    fun u hu v hv huv ↦ ?_
  let u' : ℝ := max u x
  let v' : ℝ := max v x
  have hu' : u' ∈ Icc x b := ⟨le_max_right _ _, max_le hu.2 hx.2⟩
  have hv' : v' ∈ Icc x b := ⟨le_max_right _ _, max_le hv.2 hx.2⟩
  have hu_ab : u ∈ Icc a b := ⟨hy.1.trans hu.1, hu.2⟩
  have hv_ab : v ∈ Icc a b := ⟨hy.1.trans hv.1, hv.2⟩
  have hu'_ab : u' ∈ Icc a b := ⟨hx.1.trans hu'.1, hu'.2⟩
  have hv'_ab : v' ∈ Icc a b := ⟨hx.1.trans hv'.1, hv'.2⟩
  have hu_dist : |u - u'| < η := by
    rcases le_total u x with hux | hxu
    · have : u' = x := max_eq_right hux
      rw [this, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hux)]
      exact (sub_le_sub_left hu.1 x).trans_lt ((le_abs_self _).trans_lt hxy)
    · have : u' = u := max_eq_left hxu
      rw [this, sub_self, abs_zero]
      exact (abs_nonneg _).trans_lt hxy
  have hv_dist : |v - v'| < η := by
    rcases le_total v x with hvx | hxv
    · have : v' = x := max_eq_right hvx
      rw [this, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvx)]
      exact (sub_le_sub_left hv.1 x).trans_lt ((le_abs_self _).trans_lt hxy)
    · have : v' = v := max_eq_left hxv
      rw [this, sub_self, abs_zero]
      exact (abs_nonneg _).trans_lt hxy
  have h1 : ‖F (u, y) - F (u', x)‖ < ε :=
    hF_unif u y u' x hu_ab hy hu'_ab hx hu_dist (by rw [abs_sub_comm]; exact hxy)
  have h2 : ‖F (u', x) - F (v', x)‖ ≤ modulusOn (fun t ↦ F (t, x)) x b δ :=
    norm_sub_le_modulusOn hcont_x hu' hv' ((abs_max_sub_max_le_abs u v x).trans huv)
  have h3 : ‖F (v', x) - F (v, y)‖ < ε :=
    hF_unif v' x v y hv'_ab hx hv_ab hy (by rw [abs_sub_comm]; exact hv_dist) hxy
  calc ‖F (u, y) - F (v, y)‖
      ≤ ‖F (u, y) - F (u', x)‖ + ‖F (u', x) - F (v', x)‖ + ‖F (v', x) - F (v, y)‖ :=
          norm_sub_triangle4
    _ ≤ ε + modulusOn (fun t ↦ F (t, x)) x b δ + ε :=
          add_le_add (add_le_add h1.le h2) h3.le
    _ = modulusOn (fun t ↦ F (t, x)) x b δ + 2 * ε := by ring

private lemma modulusOn_left_le_add {F : ℝ × ℝ → E} {a b δ η ε : ℝ}
    (hF_unif : ∀ u₁ y₁ u₂ y₂ : ℝ, u₁ ∈ Icc a b → y₁ ∈ Icc a b → u₂ ∈ Icc a b → y₂ ∈ Icc a b →
      |u₁ - u₂| < η → |y₁ - y₂| < η → ‖F (u₁, y₁) - F (u₂, y₂)‖ < ε)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : |x - y| < η)
    (hcont_x : ContinuousOn (fun u ↦ F (u, x)) (Icc a x)) :
    modulusOn (fun u ↦ F (u, y)) a y δ ≤ modulusOn (fun u ↦ F (u, x)) a x δ + 2 * ε := by
  have hη_pos : 0 < η := (abs_nonneg (x - y)).trans_lt hxy
  have hε_nonneg : 0 ≤ ε :=
    (norm_nonneg _).trans (hF_unif x y x y hx hy hx hy
      (by simpa using hη_pos) (by simpa using hη_pos)).le
  refine modulusOn_le (add_nonneg (modulusOn_nonneg _ _ _ _) (mul_nonneg zero_le_two hε_nonneg))
    fun u hu v hv huv ↦ ?_
  let u' : ℝ := min u x
  let v' : ℝ := min v x
  have hu' : u' ∈ Icc a x := ⟨le_min hu.1 hx.1, min_le_right _ _⟩
  have hv' : v' ∈ Icc a x := ⟨le_min hv.1 hx.1, min_le_right _ _⟩
  have hu_ab : u ∈ Icc a b := ⟨hu.1, hu.2.trans hy.2⟩
  have hv_ab : v ∈ Icc a b := ⟨hv.1, hv.2.trans hy.2⟩
  have hu'_ab : u' ∈ Icc a b := ⟨hu'.1, hu'.2.trans hx.2⟩
  have hv'_ab : v' ∈ Icc a b := ⟨hv'.1, hv'.2.trans hx.2⟩
  have hu_dist : |u - u'| < η := by
    rcases le_total x u with hxu | hux
    · have : u' = x := min_eq_right hxu
      rw [this, abs_of_nonneg (sub_nonneg.mpr hxu)]
      exact (sub_le_sub_right hu.2 x).trans_lt
        ((le_abs_self _).trans_lt (by rw [abs_sub_comm]; exact hxy))
    · have : u' = u := min_eq_left hux
      rw [this, sub_self, abs_zero]
      exact (abs_nonneg _).trans_lt hxy
  have hv_dist : |v - v'| < η := by
    rcases le_total x v with hxv | hvx
    · have : v' = x := min_eq_right hxv
      rw [this, abs_of_nonneg (sub_nonneg.mpr hxv)]
      exact (sub_le_sub_right hv.2 x).trans_lt
        ((le_abs_self _).trans_lt (by rw [abs_sub_comm]; exact hxy))
    · have : v' = v := min_eq_left hvx
      rw [this, sub_self, abs_zero]
      exact (abs_nonneg _).trans_lt hxy
  have h1 : ‖F (u, y) - F (u', x)‖ < ε :=
    hF_unif u y u' x hu_ab hy hu'_ab hx hu_dist (by rw [abs_sub_comm]; exact hxy)
  have h2 : ‖F (u', x) - F (v', x)‖ ≤ modulusOn (fun t ↦ F (t, x)) a x δ :=
    norm_sub_le_modulusOn hcont_x hu' hv' ((abs_min_sub_min_le_abs u v x).trans huv)
  have h3 : ‖F (v', x) - F (v, y)‖ < ε :=
    hF_unif v' x v y hv'_ab hx hv_ab hy (by rw [abs_sub_comm]; exact hv_dist) hxy
  calc ‖F (u, y) - F (v, y)‖
      ≤ ‖F (u, y) - F (u', x)‖ + ‖F (u', x) - F (v', x)‖ + ‖F (v', x) - F (v, y)‖ :=
          norm_sub_triangle4
    _ ≤ ε + modulusOn (fun t ↦ F (t, x)) a x δ + ε :=
          add_le_add (add_le_add h1.le h2) h3.le
    _ = modulusOn (fun t ↦ F (t, x)) a x δ + 2 * ε := by ring

/-- Continuity of the sliding right-interval modulus
$x \mapsto \omega_1(F(\cdot, x), \delta)_{[x, b]}$ on $[a, b]$ for jointly continuous
$F : [a, b]^2 \to E$. -/
theorem continuousOn_modulusOn_right {F : ℝ × ℝ → E} {a b : ℝ} (δ : ℝ)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) x b δ) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF)
    (ε / 3) (by positivity)
  have hF_unif : ∀ u₁ y₁ u₂ y₂ : ℝ, u₁ ∈ Icc a b → y₁ ∈ Icc a b → u₂ ∈ Icc a b → y₂ ∈ Icc a b →
      |u₁ - u₂| < η → |y₁ - y₂| < η → ‖F (u₁, y₁) - F (u₂, y₂)‖ < ε / 3 := by
    intro u₁ y₁ u₂ y₂ hu₁ hy₁ hu₂ hy₂ hu hy
    rw [← dist_eq_norm]
    refine hunif (u₁, y₁) ⟨hu₁, hy₁⟩ (u₂, y₂) ⟨hu₂, hy₂⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu hy
  refine ⟨η, hη, fun y hy hyx₀ ↦ ?_⟩
  rw [Real.dist_eq] at hyx₀ ⊢
  have hcont_x₀ : ContinuousOn (fun u ↦ F (u, x₀)) (Icc x₀ b) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hu ↦ ⟨⟨hx₀.1.trans hu.1, hu.2⟩, hx₀⟩
  have hcont_y : ContinuousOn (fun u ↦ F (u, y)) (Icc y b) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hu ↦ ⟨⟨hy.1.trans hu.1, hu.2⟩, hy⟩
  have h1 := modulusOn_right_le_add (δ := δ) hF_unif hx₀ hy
    (by rw [abs_sub_comm]; exact hyx₀) hcont_x₀
  have h2 := modulusOn_right_le_add (δ := δ) hF_unif hy hx₀ hyx₀ hcont_y
  rw [abs_lt]
  constructor <;> linarith

/-- Continuity of the sliding left-interval modulus
$x \mapsto \omega_1(F(\cdot, x), \delta)_{[a, x]}$ on $[a, b]$ for jointly continuous
$F : [a, b]^2 \to E$. -/
theorem continuousOn_modulusOn_left {F : ℝ × ℝ → E} {a b : ℝ} (δ : ℝ)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) a x δ) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF)
    (ε / 3) (by positivity)
  have hF_unif : ∀ u₁ y₁ u₂ y₂ : ℝ, u₁ ∈ Icc a b → y₁ ∈ Icc a b → u₂ ∈ Icc a b → y₂ ∈ Icc a b →
      |u₁ - u₂| < η → |y₁ - y₂| < η → ‖F (u₁, y₁) - F (u₂, y₂)‖ < ε / 3 := by
    intro u₁ y₁ u₂ y₂ hu₁ hy₁ hu₂ hy₂ hu hy
    rw [← dist_eq_norm]
    refine hunif (u₁, y₁) ⟨hu₁, hy₁⟩ (u₂, y₂) ⟨hu₂, hy₂⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu hy
  refine ⟨η, hη, fun y hy hyx₀ ↦ ?_⟩
  rw [Real.dist_eq] at hyx₀ ⊢
  have hcont_x₀ : ContinuousOn (fun u ↦ F (u, x₀)) (Icc a x₀) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hu ↦ ⟨⟨hu.1, hu.2.trans hx₀.2⟩, hx₀⟩
  have hcont_y : ContinuousOn (fun u ↦ F (u, y)) (Icc a y) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hu ↦ ⟨⟨hu.1, hu.2.trans hy.2⟩, hy⟩
  have h1 := modulusOn_left_le_add (δ := δ) hF_unif hx₀ hy
    (by rw [abs_sub_comm]; exact hyx₀) hcont_x₀
  have h2 := modulusOn_left_le_add (δ := δ) hF_unif hy hx₀ hyx₀ hcont_y
  rw [abs_lt]
  constructor <;> linarith

end ModuliAndNorms

/-! ### Left and Right Caputo–Bochner Fractional Derivatives and Fractional Taylor Formulas -/

section CaputoBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Caputo–Bochner fractional derivative $(D_{\ast x_0}^\alpha f)(x)$ of order
$\alpha \ge 0$ anchored at $x_0 \in \mathbb{R}$, vanishing for $x < x_0$, equal to the
right-sided $m$-th derivative on $[x_0, \infty)$ when $\alpha = m \in \mathbb{N}$ (and to $f$
when $\alpha = 0$), and given by `MeasureTheory.caputoDerivOrder` otherwise. -/
noncomputable def caputoLeft (α x₀ : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if x < x₀ then 0
  else if α = (Nat.ceil α : ℝ) then iteratedDerivWithin (Nat.ceil α) f (Ici x₀) x
  else MeasureTheory.caputoDerivOrder (Nat.ceil α) α x₀ f x

/-- Right-sided Caputo–Bochner fractional derivative $(D_{x_0-}^\alpha f)(x)$ of order
$\alpha \ge 0$ anchored at $x_0 \in \mathbb{R}$, vanishing for $x > x_0$ and defined by
reflection $s \mapsto f(2x_0 - s)$ around $x_0$. -/
noncomputable def caputoRight (α x₀ : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  caputoLeft α x₀ (fun s ↦ f (2 * x₀ - s)) (2 * x₀ - x)

/-- Definitional equation for `caputoLeft`. -/
lemma caputoLeft_def (α x₀ : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoLeft α x₀ f x =
      if x < x₀ then 0
      else if α = (Nat.ceil α : ℝ) then iteratedDerivWithin (Nat.ceil α) f (Ici x₀) x
      else MeasureTheory.caputoDerivOrder (Nat.ceil α) α x₀ f x := by
  unfold caputoLeft
  rfl

/-- Definitional equation for `caputoRight`. -/
lemma caputoRight_def (α x₀ : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoRight α x₀ f x =
      caputoLeft α x₀ (fun s ↦ f (2 * x₀ - s)) (2 * x₀ - x) := by
  unfold caputoRight
  rfl

/-- Integer-order within-set evaluation $(D_{\ast x_0}^m f)(x) = f_{[x_0, \infty)}^{(m)}(x)$
for $m \in \mathbb{N}$ and $x_0 \le x$. -/
theorem caputoLeft_nat_within (m : ℕ) {x₀ x : ℝ} (hx : x₀ ≤ x) (f : ℝ → E) :
    caputoLeft (m : ℝ) x₀ f x = iteratedDerivWithin m f (Ici x₀) x := by
  rw [caputoLeft_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx h),
    Nat.ceil_natCast, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

/-- Integer-order evaluation $(D_{\ast x_0}^m f)(x) = f^{(m)}(x)$ for $m \in \mathbb{N}$,
$x_0 \le x$, and $f$ smooth at $x$. -/
theorem caputoLeft_nat (m : ℕ) {x₀ x : ℝ} (hx : x₀ ≤ x) {f : ℝ → E}
    (hf : ContDiffAt ℝ m f x) :
    caputoLeft (m : ℝ) x₀ f x = iteratedDeriv m f x := by
  rw [caputoLeft_nat_within m hx f,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici x₀) hf hx]

/-- Integer-order evaluation $(D_{x_0-}^m f)(x) = (-1)^m f^{(m)}(x)$ for $m \in \mathbb{N}$,
$x \le x_0$, and $f$ smooth at $x$. -/
theorem caputoRight_nat (m : ℕ) {x₀ x : ℝ} (hx : x ≤ x₀) {f : ℝ → E}
    (hf : ContDiffAt ℝ m f x) :
    caputoRight (m : ℝ) x₀ f x = (-1 : ℝ) ^ m • iteratedDeriv m f x := by
  have hf_refl : ContDiffAt ℝ m (fun s ↦ f (2 * x₀ - s)) (2 * x₀ - x) := by
    have h1 : ContDiffAt ℝ m f (2 * x₀ - (2 * x₀ - x)) := by
      rwa [show 2 * x₀ - (2 * x₀ - x) = x by ring]
    exact h1.comp (2 * x₀ - x) (contDiff_const.sub contDiff_id).contDiffAt
  rw [caputoRight_def, caputoLeft_nat m (by linarith) hf_refl]
  have h := congrFun (iteratedDeriv_comp_const_sub m f (2 * x₀)) (2 * x₀ - x)
  rwa [show 2 * x₀ - (2 * x₀ - x) = x by ring] at h

theorem caputoLeft_of_lt {α x₀ x : ℝ} (hx : x < x₀) (f : ℝ → E) :
    caputoLeft α x₀ f x = 0 := by
  rw [caputoLeft, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]

theorem caputoRight_of_gt {α x₀ x : ℝ} (hx : x₀ < x) (f : ℝ → E) :
    caputoRight α x₀ f x = 0 :=
  caputoLeft_of_lt (by linarith) _

theorem caputoLeft_zero {x₀ x : ℝ} (hx : x₀ ≤ x) (f : ℝ → E) :
    caputoLeft 0 x₀ f x = f x := by
  simp [caputoLeft, not_lt.mpr hx]

theorem caputoRight_zero {x₀ x : ℝ} (hx : x ≤ x₀) (f : ℝ → E) :
    caputoRight 0 x₀ f x = f x := by
  rw [caputoRight, caputoLeft_zero (by linarith)]
  simp

theorem caputoLeft_of_not_nat {α x₀ x : ℝ} (hx : x₀ ≤ x) (hα : α ≠ (Nat.ceil α : ℝ))
    (f : ℝ → E) :
    caputoLeft α x₀ f x = MeasureTheory.caputoDerivOrder (Nat.ceil α) α x₀ f x := by
  rw [caputoLeft,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hα h)]

theorem caputoRight_of_not_nat {α x₀ x : ℝ} (hx : x ≤ x₀) (hα : α ≠ (Nat.ceil α : ℝ))
    (f : ℝ → E) :
    caputoRight α x₀ f x = MeasureTheory.caputoDerivRightOrder (Nat.ceil α) α x₀ f x := by
  rw [caputoRight, caputoLeft_of_not_nat (by linarith) hα]
  simpa [two_mul] using
    (MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α x₀ x₀ f x).symm

/-- Basepoint vanishing $(D_{\ast a}^\alpha f)(a) = 0$ for $\alpha \notin \mathbb{N}$. -/
theorem caputoLeft_self {α a : ℝ} (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (f : ℝ → E) :
    caputoLeft α a f a = 0 := by
  rw [caputoLeft_of_not_nat le_rfl hα_not_nat, MeasureTheory.caputoDerivOrder_same]

/-- Basepoint vanishing $(D_{b-}^\alpha f)(b) = 0$ for $\alpha \notin \mathbb{N}$. -/
theorem caputoRight_self {α b : ℝ} (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (f : ℝ → E) :
    caputoRight α b f b = 0 := by
  rw [caputoRight_of_not_nat le_rfl hα_not_nat, MeasureTheory.caputoDerivRightOrder_same]

/-- Interval-intrinsic left-sided Caputo–Bochner fractional derivative $(D_{\ast a}^\alpha f)(x)$
for functions defined on $[a, b]$: vanishes for $x < a$, equals
`iteratedDerivWithin ⌈α⌉₊ f (Icc a b) x` for integer $\alpha = \lceil \alpha \rceil$ (matching
Definition  on $[a, b]$), and equals `MeasureTheory.caputoDerivOrder` when
$\alpha \notin \mathbb{N}$. -/
noncomputable def caputoLeftWithin (α a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if x < a then 0
  else if α = (Nat.ceil α : ℝ) then iteratedDerivWithin (Nat.ceil α) f (Icc a b) x
  else MeasureTheory.caputoDerivOrder (Nat.ceil α) α a f x

/-- Interval-intrinsic right-sided Caputo–Bochner fractional derivative $(D_{b-}^\alpha f)(x)$
for functions defined on $[a, b]$, defined by reflection across $b$. -/
noncomputable def caputoRightWithin (α a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  caputoLeftWithin α b (2 * b - a) (fun s ↦ f (2 * b - s)) (2 * b - x)

/-- Definitional equation for `caputoLeftWithin`. -/
lemma caputoLeftWithin_def (α a b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoLeftWithin α a b f x =
      if x < a then 0
      else if α = (Nat.ceil α : ℝ) then iteratedDerivWithin (Nat.ceil α) f (Icc a b) x
      else MeasureTheory.caputoDerivOrder (Nat.ceil α) α a f x := by
  unfold caputoLeftWithin
  rfl

/-- Definitional equation for `caputoRightWithin`. -/
lemma caputoRightWithin_def (α a b : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoRightWithin α a b f x =
      caputoLeftWithin α b (2 * b - a) (fun s ↦ f (2 * b - s)) (2 * b - x) := by
  unfold caputoRightWithin
  rfl

theorem caputoLeftWithin_of_lt {α a b x : ℝ} (hx : x < a) (f : ℝ → E) :
    caputoLeftWithin α a b f x = 0 := by
  rw [caputoLeftWithin_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]

theorem caputoRightWithin_of_gt {α a b x : ℝ} (hx : b < x) (f : ℝ → E) :
    caputoRightWithin α a b f x = 0 :=
  caputoLeftWithin_of_lt (by linarith) _

theorem caputoLeftWithin_nat_within (m : ℕ) {a b x : ℝ} (hx : a ≤ x) (f : ℝ → E) :
    caputoLeftWithin (m : ℝ) a b f x = iteratedDerivWithin m f (Icc a b) x := by
  rw [caputoLeftWithin_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx h),
    Nat.ceil_natCast, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

theorem caputoRightWithin_nat_within (m : ℕ) {a b x : ℝ} (hx : x ≤ b) (f : ℝ → E) :
    caputoRightWithin (m : ℝ) a b f x = (-1 : ℝ) ^ m • iteratedDerivWithin m f (Icc a b) x := by
  rw [caputoRightWithin_def, caputoLeftWithin_nat_within m (by linarith)]
  have hvadd : (2 * b) +ᵥ -(Icc b (2 * b - a)) = Icc a b := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - 2 * b, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have h := congrFun (iteratedDerivWithin_comp_const_sub (n := m) (f := f)
    (s := Icc b (2 * b - a)) (2 * b)) (2 * b - x)
  rw [hvadd, show 2 * b - (2 * b - x) = x by ring] at h
  exact h

theorem caputoLeftWithin_zero {a b x : ℝ} (hx : a ≤ x) (f : ℝ → E) :
    caputoLeftWithin 0 a b f x = f x := by
  simp [caputoLeftWithin, not_lt.mpr hx]

theorem caputoRightWithin_zero {a b x : ℝ} (hx : x ≤ b) (f : ℝ → E) :
    caputoRightWithin 0 a b f x = f x := by
  rw [caputoRightWithin, caputoLeftWithin_zero (by linarith)]
  simp

theorem caputoLeftWithin_of_not_nat {α a b x : ℝ} (hα : α ≠ (Nat.ceil α : ℝ))
    (f : ℝ → E) :
    caputoLeftWithin α a b f x = caputoLeft α a f x := by
  rw [caputoLeftWithin_def, caputoLeft_def]
  by_cases h1 : x < a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h hα),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]

theorem caputoRightWithin_of_not_nat {α a b x : ℝ} (hα : α ≠ (Nat.ceil α : ℝ))
    (f : ℝ → E) :
    caputoRightWithin α a b f x = caputoRight α b f x :=
  caputoLeftWithin_of_not_nat hα _

theorem caputoLeftWithin_eq_caputoLeft_of_lt {α a b x : ℝ} (hx : x < b) (f : ℝ → E) :
    caputoLeftWithin α a b f x = caputoLeft α a f x := by
  rw [caputoLeftWithin_def, caputoLeft_def]
  by_cases h1 : x < a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · by_cases h2 : α = (Nat.ceil α : ℝ)
    · have hset : Icc a b =ᶠ[𝓝 x] Ici a := by
        filter_upwards [Iio_mem_nhds hx] with u hu
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.mp hu).le⟩⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hset,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

theorem caputoRightWithin_eq_caputoRight_of_gt {α a b x : ℝ} (hx : a < x) (f : ℝ → E) :
    caputoRightWithin α a b f x = caputoRight α b f x :=
  caputoLeftWithin_eq_caputoLeft_of_lt (by linarith) _

theorem riemannLiouvilleIntegral_caputoLeftWithin {α a b x : ℝ} (hx : x ∈ Icc a b)
    (f : ℝ → E) :
    riemannLiouvilleIntegral α a (caputoLeftWithin α a b f) x =
      riemannLiouvilleIntegral α a (caputoLeft α a f) x :=
  riemannLiouvilleIntegral_congr fun _ ht ↦
    caputoLeftWithin_eq_caputoLeft_of_lt (ht.2.trans_le hx.2) f

theorem riemannLiouvilleIntegralRight_caputoRightWithin {α a b x : ℝ} (hx : x ∈ Icc a b)
    (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b (caputoRightWithin α a b f) x =
      riemannLiouvilleIntegralRight α b (caputoRight α b f) x :=
  riemannLiouvilleIntegralRight_congr fun _ ht ↦
    caputoRightWithin_eq_caputoRight_of_gt (hx.1.trans_lt ht.1) f

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {N : ℕ} {a b t : ℝ} {f : ℝ → E}
    (ht : t ∈ Ioo a b) :
    iteratedDerivWithin N f (Icc a b) t = iteratedDeriv N f t := by
  have hset : Icc a b =ᶠ[𝓝 t] univ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hu⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hset,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_univ]

private lemma riemannLiouvilleIntegral_within_eq_caputoLeft {α a b x : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral ((Nat.ceil α : ℝ) - α) a
        (iteratedDerivWithin (Nat.ceil α) f (Icc a b)) x =
      caputoLeft α a f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [caputoLeft_self hα_not_nat]
  · rw [caputoLeft_of_not_nat hx.1 hα_not_nat, MeasureTheory.caputoDerivOrder_def]
    exact riemannLiouvilleIntegral_congr fun t ht ↦
      iteratedDerivWithin_Icc_eq_iteratedDeriv ⟨ht.1, ht.2.trans_le hx.2⟩

private lemma taylor_within_eq_sum_add_rl [CompleteSpace E] {N : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hN : 1 ≤ N) (hf : ContDiffOn ℝ N f (Icc a b)) (hx : x ∈ Icc a b) :
    f x = (∑ i ∈ Finset.range N,
        ((x - a) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) a) +
      riemannLiouvilleIntegral (N : ℝ) a (iteratedDerivWithin N f (Icc a b)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    simp [Finset.sum_range_succ']
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    have htay := taylor_integral_remainder
      (by rw [uIcc_of_le hx.1]; exact hf.mono (Icc_subset_Icc_right hx.2) :
        ContDiffOn ℝ (m + 1 : ℕ) f (uIcc a x))
    rw [uIcc_of_le hx.1, taylor_within_apply] at htay
    have hsum : (∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) • iteratedDerivWithin k f (Icc a x) a) =
        ∑ i ∈ Finset.range (m + 1),
          ((x - a) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) a := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset : Icc a x =ᶠ[𝓝 a] Icc a b := by
        filter_upwards [Iio_mem_nhds hax] with s hs
        exact ⟨fun h ↦ ⟨h.1, h.2.trans hx.2⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
      simp only [div_eq_inv_mul, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hset]
    have hrem : (∫ t in a..x, ((x - t) ^ m / (m.factorial : ℝ)) •
          iteratedDerivWithin (m + 1) f (Icc a x) t) =
        riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a
          (iteratedDerivWithin (m + 1) f (Icc a b)) x := by
      rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hset : Icc a x =ᶠ[𝓝 t] Icc a b := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact ⟨fun h ↦ ⟨h.1, h.2.trans hx.2⟩, fun h ↦ ⟨h.1, hu.2.le⟩⟩
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
        Real.Gamma_nat_eq_factorial, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hset]
    rw [hsum, hrem] at htay
    exact eq_add_of_sub_eq' htay

/-- Left Caputo–Bochner fractional Taylor formula on $[a, b]$ for $\alpha > 0$ and
$f \in C^N([a, b], E)$ ($N = \lceil \alpha \rceil$) using `iteratedDerivWithin`:
$f(x) = \sum_{i = 0}^{N - 1} \frac{(x - a)^i}{i!} f_{[a, b]}^{(i)}(a) +
\frac{1}{\Gamma(\alpha)} \int_{(a, x)} (x - z)^{\alpha - 1}
(D_{\ast a}^\alpha f)(z)\,\mathrm{d}z$. -/
theorem taylor_left_caputo_within [CompleteSpace E] {α a b x : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hx : x ∈ Icc a b) :
    f x = (∑ i ∈ Finset.range (Nat.ceil α),
        ((x - a) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) a) +
      riemannLiouvilleIntegral α a (caputoLeft α a f) x := by
  set N : ℕ := Nat.ceil α
  have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr hα_pos
  have hab : a ≤ b := hx.1.trans hx.2
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨rfl⟩ := le_antisymm hx.2 hx.1
    obtain ⟨m, hmN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN_pos)
    simp [hmN, Finset.sum_range_succ']
  · by_cases hα_nat : α = (N : ℝ)
    · rw [hα_nat, taylor_within_eq_sum_add_rl hN_pos hf hx]
      congr 1
      refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
      rw [caputoLeft_nat_within N hz.1.le]
      have hset : Ici a =ᶠ[𝓝 z] Icc a b := by
        filter_upwards [Ioo_mem_nhds hz.1 (hz.2.trans_le hx.2)] with u hu
        exact ⟨fun h ↦ ⟨h, hu.2.le⟩, fun h ↦ h.1⟩
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hset]
    · have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_nat
      have hg_cont : ContinuousOn (iteratedDerivWithin N f (Icc a b)) (Icc a b) :=
        hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab_lt)
      rw [taylor_within_eq_sum_add_rl hN_pos hf hx,
        show (N : ℝ) = α + ((N : ℝ) - α) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos (sub_pos.mpr hN_lt) hg_cont hx]
      congr 1
      refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
      exact riemannLiouvilleIntegral_within_eq_caputoLeft hα_nat ⟨hz.1.le, hz.2.le.trans hx.2⟩

/-- Global $C^N(\mathbb{R}, E)$ left Caputo–Bochner fractional Taylor formula for $\alpha > 0$
and $a \le x$ using `iteratedDeriv`. -/
theorem taylor_left_caputo [CompleteSpace E] {α a x : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hf : ContDiff ℝ (Nat.ceil α) f) (hax : a ≤ x) :
    f x = (∑ i ∈ Finset.range (Nat.ceil α),
        ((x - a) ^ i / (i.factorial : ℝ)) • iteratedDeriv i f a) +
      riemannLiouvilleIntegral α a (caputoLeft α a f) x := by
  have hb : a < x + 1 := by linarith
  rw [taylor_left_caputo_within hα_pos (b := x + 1) hf.contDiffOn ⟨hax, by linarith⟩]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcd : ContDiffAt ℝ i f a :=
    hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hi).le)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb) hcd ⟨le_rfl, hb.le⟩]

/-- Right Caputo–Bochner fractional Taylor formula on $[a, b]$ for $\alpha > 0$ and
$f \in C^N([a, b], E)$ ($N = \lceil \alpha \rceil$) using `iteratedDerivWithin`:
$f(x) = \sum_{i = 0}^{N - 1} \frac{(x - b)^i}{i!} f_{[a, b]}^{(i)}(b) +
\frac{1}{\Gamma(\alpha)} \int_{(x, b)} (z - x)^{\alpha - 1} (D_{b-}^\alpha f)(z)\,\mathrm{d}z$. -/
theorem taylor_right_caputo_within [CompleteSpace E] {α a b x : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hx : x ∈ Icc a b) :
    f x = (∑ i ∈ Finset.range (Nat.ceil α),
        ((x - b) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) b) +
      riemannLiouvilleIntegralRight α b (caputoRight α b f) x := by
  let g : ℝ → E := fun s ↦ f (2 * b - s)
  have hg : ContDiffOn ℝ (Nat.ceil α) g (Icc b (2 * b - a)) :=
    hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgx := taylor_left_caputo_within hα_pos
    (a := b) (b := 2 * b - a) (x := 2 * b - x) hg
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hg_eval : g (2 * b - x) = f x := by simp [g]
  have hvadd : (2 * b) +ᵥ -(Icc b (2 * b - a)) = Icc a b := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - 2 * b, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hsum : (∑ i ∈ Finset.range (Nat.ceil α),
        (((2 * b - x) - b) ^ i / (i.factorial : ℝ)) •
          iteratedDerivWithin i g (Icc b (2 * b - a)) b) =
      ∑ i ∈ Finset.range (Nat.ceil α),
        ((x - b) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) b := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hder : iteratedDerivWithin i g (Icc b (2 * b - a)) b =
        (-1 : ℝ) ^ i • iteratedDerivWithin i f (Icc a b) b := by
      have h := congrFun (iteratedDerivWithin_comp_const_sub (n := i) (f := f)
        (s := Icc b (2 * b - a)) (2 * b)) b
      rw [hvadd, show 2 * b - b = b by ring] at h
      exact h
    rw [hder, smul_smul, div_mul_eq_mul_div, ← mul_pow,
      show ((2 * b - x) - b) * (-1 : ℝ) = x - b by ring]
  have hrem : riemannLiouvilleIntegral α b (caputoLeft α b g) (2 * b - x) =
      riemannLiouvilleIntegralRight α b (caputoRight α b f) x := by
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α b b (caputoRight α b f) x,
      show b + b - x = 2 * b - x by ring]
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [caputoRight, show b + b - s = 2 * b - s by ring,
      show 2 * b - (2 * b - s) = s by ring]
  rw [hg_eval, hsum, hrem] at hgx
  exact hgx

/-- Global $C^N(\mathbb{R}, E)$ right Caputo–Bochner fractional Taylor formula for $\alpha > 0$
and $x \le b$ using `iteratedDeriv`. -/
theorem taylor_right_caputo [CompleteSpace E] {α b x : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hf : ContDiff ℝ (Nat.ceil α) f) (hxb : x ≤ b) :
    f x = (∑ i ∈ Finset.range (Nat.ceil α),
        ((x - b) ^ i / (i.factorial : ℝ)) • iteratedDeriv i f b) +
      riemannLiouvilleIntegralRight α b (caputoRight α b f) x := by
  have ha : x - 1 < b := by linarith
  rw [taylor_right_caputo_within hα_pos (a := x - 1) hf.contDiffOn ⟨by linarith, hxb⟩]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcd : ContDiffAt ℝ i f b :=
    hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hi).le)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) hcd ⟨ha.le, le_rfl⟩]

end CaputoBochner

end Papers.arxiv_2202_07425
