module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02118.Regularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oscillatory Regularity Examples (`arXiv:2209.02118v1`, Section 4)

Formalization of the four oscillatory examples in Section 4 of Gulcin Dinc
Yalcin and Refail Kasimbeyli, *On radially epidifferentiable functions and regularity conditions in
nonconvex optimization* (`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), complementing
`Papers.arxiv_2209_02118.Regularity`:

1. **Example  (`ex4Fun`, `x ↦ x * sin (1 / x)`)**:
   `Papers.arxiv_2209_02118.ex4Fun`, `Papers.arxiv_2209_02118.ex4Fun_def`,
   `Papers.arxiv_2209_02118.ex4Fun_zero`, `Papers.arxiv_2209_02118.ex4Fun_ne_zero`,
   `Papers.arxiv_2209_02118.rockafellarSubderiv_ex4Fun_zero`,
   `Papers.arxiv_2209_02118.isRadiallyEpidifferentiableAt_ex4Fun_zero`,
   `Papers.arxiv_2209_02118.radialEpideriv_ex4Fun_zero`,
   `Papers.arxiv_2209_02118.not_hasDirDerivAt_ex4Fun_zero`,
   `Papers.arxiv_2209_02118.clarkeDirDeriv_ex4Fun_zero`,
   `Papers.arxiv_2209_02118.not_isLocallyLipschitzAt_ex4Fun_zero`.
2. **Example  (`ex5Fun`, `x ↦ x * sin (log |x|)`)**:
   `Papers.arxiv_2209_02118.ex5Fun`, `Papers.arxiv_2209_02118.ex5Fun_def`,
   `Papers.arxiv_2209_02118.ex5Fun_zero`, `Papers.arxiv_2209_02118.ex5Fun_ne_zero`,
   `Papers.arxiv_2209_02118.rockafellarSubderiv_ex5Fun_zero`,
   `Papers.arxiv_2209_02118.isRadiallyEpidifferentiableAt_ex5Fun_zero`,
   `Papers.arxiv_2209_02118.radialEpideriv_ex5Fun_zero`,
   `Papers.arxiv_2209_02118.not_hasDirDerivAt_ex5Fun_zero`,
   `Papers.arxiv_2209_02118.clarkeDirDeriv_ex5Fun_zero`,
   `Papers.arxiv_2209_02118.clarkeDirDeriv_ex5Fun_zero_discrepancy`.
3. **Example  (`ex6Fun`, `x ↦ x^2 * sin (1 / x)`)**:
   `Papers.arxiv_2209_02118.ex6Fun`, `Papers.arxiv_2209_02118.ex6Fun_def`,
   `Papers.arxiv_2209_02118.ex6Fun_zero`, `Papers.arxiv_2209_02118.ex6Fun_ne_zero`,
   `Papers.arxiv_2209_02118.ex6NegAlpha`, `Papers.arxiv_2209_02118.ex6NegAlpha_def`,
   `Papers.arxiv_2209_02118.ex6NegAlpha_bounds`,
   `Papers.arxiv_2209_02118.ex6NegAlpha_exists_min_Ioo`,
   `Papers.arxiv_2209_02118.hasDirDerivAt_ex6Fun_zero`,
   `Papers.arxiv_2209_02118.rockafellarSubderiv_ex6Fun_zero`,
   `Papers.arxiv_2209_02118.clarkeDirDeriv_ex6Fun_zero`,
   `Papers.arxiv_2209_02118.not_upperSemicontinuousAt_dirDeriv_ex6Fun_zero`,
   `Papers.arxiv_2209_02118.not_forall_dirDeriv_le_sub_ex6Fun_zero`,
   `Papers.arxiv_2209_02118.radialEpideriv_ex6Fun_zero`,
   `Papers.arxiv_2209_02118.disproof_ex6Fun_sq_formula`.
4. **Example  (`ex7Fun`, `x ↦ x^2 * sin^2 (1 / x)`)**:
   `Papers.arxiv_2209_02118.ex7Fun`, `Papers.arxiv_2209_02118.ex7Fun_def`,
   `Papers.arxiv_2209_02118.ex7Fun_zero`, `Papers.arxiv_2209_02118.ex7Fun_ne_zero`,
   `Papers.arxiv_2209_02118.hasDirDerivAt_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.rockafellarSubderiv_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.isRadiallyEpidifferentiableAt_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.radialEpideriv_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.not_upperSemicontinuousAt_dirDeriv_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.isLocallyLipschitzAt_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.clarkeDirDeriv_ex7Fun_zero`,
   `Papers.arxiv_2209_02118.not_isClarkeRegularAt_ex7Fun_zero`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 4, , lines 877–1021):

- Example  (`f_4`): `ex4Fun`, `ex4Fun_def`, `ex4Fun_zero`, `ex4Fun_ne_zero`,
  `rockafellarSubderiv_ex4Fun_zero`, `isRadiallyEpidifferentiableAt_ex4Fun_zero`,
  `radialEpideriv_ex4Fun_zero`, `not_hasDirDerivAt_ex4Fun_zero`, `clarkeDirDeriv_ex4Fun_zero`,
  `not_isLocallyLipschitzAt_ex4Fun_zero`.
- Example  (`f_5`): `ex5Fun`, `ex5Fun_def`, `ex5Fun_zero`, `ex5Fun_ne_zero`,
  `rockafellarSubderiv_ex5Fun_zero`, `isRadiallyEpidifferentiableAt_ex5Fun_zero`,
  `radialEpideriv_ex5Fun_zero`, `not_hasDirDerivAt_ex5Fun_zero`, `clarkeDirDeriv_ex5Fun_zero`,
  `clarkeDirDeriv_ex5Fun_zero_discrepancy`.
- Example  (`f_6`): `ex6Fun`, `ex6Fun_def`, `ex6Fun_zero`, `ex6Fun_ne_zero`,
  `ex6NegAlpha`, `ex6NegAlpha_def`, `ex6NegAlpha_bounds`, `ex6NegAlpha_exists_min_Ioo`,
  `hasDirDerivAt_ex6Fun_zero`, `rockafellarSubderiv_ex6Fun_zero`, `clarkeDirDeriv_ex6Fun_zero`,
  `not_upperSemicontinuousAt_dirDeriv_ex6Fun_zero`, `not_forall_dirDeriv_le_sub_ex6Fun_zero`,
  `radialEpideriv_ex6Fun_zero`, `disproof_ex6Fun_sq_formula`.
- Example  (`f_7`): `ex7Fun`, `ex7Fun_def`, `ex7Fun_zero`, `ex7Fun_ne_zero`,
  `hasDirDerivAt_ex7Fun_zero`, `rockafellarSubderiv_ex7Fun_zero`,
  `isRadiallyEpidifferentiableAt_ex7Fun_zero`, `radialEpideriv_ex7Fun_zero`,
  `not_upperSemicontinuousAt_dirDeriv_ex7Fun_zero`, `isLocallyLipschitzAt_ex7Fun_zero`,
  `clarkeDirDeriv_ex7Fun_zero`, `not_isClarkeRegularAt_ex7Fun_zero`.

## Formalization Notes

Statement discrepancies and typographical slips in Examples  through
 of `arXiv:2209.02118v1`:

1. **Example  (line 936)**: states `f_5^\circ(0; h) = |h|`, whereas
   `f_5'(x) = \sin(\ln |x|) + \cos(\ln |x|)` attains `±√2` arbitrarily close to `0`, so
   `clarkeDirDeriv ex5Fun 0 h = ((Real.sqrt 2 * |h| : ℝ) : EReal)`
   (`clarkeDirDeriv_ex5Fun_zero`, `clarkeDirDeriv_ex5Fun_zero_discrepancy`).
2. **Example  (line 973)**: writes `-α = x₀^2 \sin(1 / x₀)` for the
   slope of `f_6^r(0; h)` on `h ≥ 0`, whereas the radial epiderivative minimizes the difference
   quotient `x \sin(1 / x)` over `x > 0` (`ex6NegAlpha_exists_min_Ioo`,
   `radialEpideriv_ex6Fun_zero`); for every `x₀ ∈ (0.2, 0.3)`, `x₀^2 \sin(1 / x₀) ≥ -0.09 >
   ex6NegAlpha` (`disproof_ex6Fun_sq_formula`). (Also line 963 cites an undefined label
   `\eqref{mainconddirder}` for `\eqref{condradepidereqdirder}`.)
3. **Example  (line 1019)**: states that `f_7` is not Clarke
   directionally differentiable at `0`; in fact `f_7` is locally Lipschitz at `0` with
   `clarkeDirDeriv ex7Fun 0 h = (|h| : EReal)` (`isLocallyLipschitzAt_ex7Fun_zero`,
   `clarkeDirDeriv_ex7Fun_zero`), so it is Clarke directionally differentiable but not Clarke
   regular at `0` (`not_isClarkeRegularAt_ex7Fun_zero`).
4. **Typographical subscript slip in line 898**: prints `f_5^\circ(0; h)` for `f_4^\circ(0; h)`.
-/

@[expose] public section

open Filter Set Real
open scoped Topology NNReal
open VariationalAnalysis

namespace Papers.arxiv_2209_02118

/-! ### Private Helpers -/

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_le_liminf_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.liminf u l := by
  refine le_of_eq_of_le (Filter.liminf_const (f := l) a).symm ?_
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (h.and ha).mono fun _ ⟨h₁, h₂⟩ ↦ h₂.trans h₁

private lemma liminf_le_liminf_comp_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma coe_le_ereal_of_forall_lt {a : ℝ} {y : EReal}
    (h : ∀ r : ℝ, r < a → (r : EReal) ≤ y) : (a : EReal) ≤ y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hyr, hra⟩ := EReal.exists_between_coe_real hnot
  exact absurd (h r (EReal.coe_lt_coe_iff.mp hra)) hyr.not_ge

private lemma sin_three_pi_div_two : Real.sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma sin_two_pi_succ_add (n : ℕ) (θ : ℝ) :
    Real.sin (2 * π * ((n : ℝ) + 1) + θ) = Real.sin θ := by
  rw [show 2 * π * ((n : ℝ) + 1) + θ = θ + (n + 1 : ℕ) * (2 * π) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi]

private lemma cos_two_pi_succ_add (n : ℕ) (θ : ℝ) :
    Real.cos (2 * π * ((n : ℝ) + 1) + θ) = Real.cos θ := by
  rw [show 2 * π * ((n : ℝ) + 1) + θ = θ + (n + 1 : ℕ) * (2 * π) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]

private lemma rockafellarSubderiv_zero_eq_neg_abs {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hbdd : ∀ x : ℝ, |f x| ≤ |x|)
    (hseq : ∀ h : ℝ, h ≠ 0 → ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧ ∀ n, f (t n * h) / t n = -|h|) (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h = ((-|h| : ℝ) : EReal) := by
  have hge : ((-|h| : ℝ) : EReal) ≤ rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h := by
    refine coe_le_ereal_of_forall_lt fun r hr ↦ ?_
    let ε : ℝ := -|h| - r
    have hε : 0 < ε := sub_pos.mpr hr
    rw [rockafellarSubderiv_coe]
    refine (EReal.coe_lt_coe_iff.mpr (by linarith : r < -|h| - ε / 2)).le.trans ?_
    refine ereal_le_liminf_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds h (half_pos hε))
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p ⟨hu, ht⟩
    rw [EReal.coe_le_coe_iff, zero_add, hf0, sub_zero, smul_eq_mul]
    have hu_abs : |p.1| < |h| + ε / 2 := by
      have hd : |p.1 - h| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      linarith [abs_sub_abs_le_abs_sub p.1 h]
    have hfx : -(p.2 * |p.1|) ≤ f (p.2 * p.1) := by
      have h1 := (abs_le.mp (hbdd (p.2 * p.1))).1
      rwa [abs_mul, abs_of_pos ht] at h1
    have hquot : -|p.1| ≤ f (p.2 * p.1) / p.2 := (le_div_iff₀ ht).mpr (by linarith)
    linarith
  refine le_antisymm ?_ hge
  rcases eq_or_ne h 0 with rfl | hh
  · have hlim : Tendsto (fun n : ℕ ↦ ((0 : ℝ), 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      Tendsto.prodMk tendsto_const_nhds (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
          Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩)
    rw [rockafellarSubderiv_coe]
    have hcomp := liminf_le_liminf_comp_of_tendsto hlim
      (fun p : ℝ × ℝ ↦ (((f (0 + p.2 • p.1) - f 0) / p.2 : ℝ) : EReal))
    have hconst : (fun n : ℕ ↦
        (((f (0 + (1 / ((n : ℝ) + 1)) • (0 : ℝ)) - f 0) /
          (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by
      ext n; simp [hf0]
    rw [hconst, Filter.liminf_const] at hcomp
    simpa only [abs_zero, neg_zero, EReal.coe_zero] using hcomp
  · obtain ⟨t, ht_pos, ht0, hft⟩ := hseq h hh
    have hlim : Tendsto (fun n : ℕ ↦ (h, t n)) atTop (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) :=
      Tendsto.prodMk tendsto_const_nhds
        (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩)
    rw [rockafellarSubderiv_coe]
    have hcomp := liminf_le_liminf_comp_of_tendsto hlim
      (fun p : ℝ × ℝ ↦ (((f (0 + p.2 • p.1) - f 0) / p.2 : ℝ) : EReal))
    have hconst : (fun n : ℕ ↦ (((f (0 + t n • h) - f 0) / t n : ℝ) : EReal)) =
        fun _ ↦ ((-|h| : ℝ) : EReal) := by
      ext n
      rw [zero_add, hf0, sub_zero, smul_eq_mul, hft n]
    rw [hconst, Filter.liminf_const] at hcomp
    exact hcomp

private lemma radialEpideriv_zero_of_rockafellarSubderiv_neg_abs {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hbdd : ∀ x : ℝ, |f x| ≤ |x|)
    (hrock : ∀ w : ℝ, rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 w = ((-|w| : ℝ) : EReal)) :
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 ∧
      ∀ h : ℝ,
        radialEpideriv (fun z ↦ (f z : EReal)) 0 h = ((-|h| : ℝ) : EReal) ∧
          radialEpideriv (fun z ↦ (f z : EReal)) 0 h =
            (if h < 0 then (h : EReal) else ((-h : ℝ) : EReal)) := by
  have hsub : ∀ w : ℝ,
      rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 w ≠ ⊥ ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 w ≠ ⊤ := fun w ↦ by
    rw [hrock w]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hiff := (radialEpideriv_eq_rockafellarSubderiv_iff hsub).mpr fun x ↦ by
    rw [sub_zero, hrock x, hf0, sub_zero, EReal.coe_le_coe_iff]
    exact (abs_le.mp (hbdd x)).1
  refine ⟨hiff.1, fun h ↦ ?_⟩
  have heq := hiff.2 h
  rw [sub_zero, hrock h] at heq
  refine ⟨heq, heq.trans ?_⟩
  split_ifs with hh
  · rw [abs_of_neg hh, neg_neg]
  · rw [abs_of_nonneg (not_lt.mp hh)]

private lemma dir_and_subderiv_zero_of_abs_le_sq {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hsq : ∀ x : ℝ, |f x| ≤ x ^ 2) (h : ℝ) :
    HasDirDerivAt f 0 0 h ∧
      rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h = 0 := by
  have htend :
      Tendsto (fun p : ℝ × ℝ ↦ (f (0 + p.2 • p.1) - f 0) / p.2)
        (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds h zero_lt_one)
      (Ioo_mem_nhdsGT (lt_min zero_lt_one
        (div_pos hε (by positivity : 0 < (|h| + 1) ^ 2 + 1))))] with p ⟨hu, ht_pos, ht_lt⟩
    rw [Real.dist_eq, sub_zero, zero_add, hf0, sub_zero, smul_eq_mul, abs_div, abs_of_pos ht_pos]
    have hu_abs : |p.1| < |h| + 1 := by
      have hd : |p.1 - h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      linarith [abs_sub_abs_le_abs_sub p.1 h]
    have hbd : |f (p.2 * p.1)| ≤ p.2 ^ 2 * p.1 ^ 2 := by simpa [mul_pow] using hsq (p.2 * p.1)
    have hdiv : |f (p.2 * p.1)| / p.2 ≤ p.2 * p.1 ^ 2 :=
      (div_le_iff₀ ht_pos).mpr (by linarith [show p.2 * p.1 ^ 2 * p.2 = p.2 ^ 2 * p.1 ^ 2 by ring])
    have hp1_sq : p.1 ^ 2 ≤ (|h| + 1) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg p.1]) hu_abs.le
    calc |f (p.2 * p.1)| / p.2 ≤ p.2 * p.1 ^ 2 := hdiv
      _ ≤ p.2 * ((|h| + 1) ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ < (ε / ((|h| + 1) ^ 2 + 1)) * ((|h| + 1) ^ 2 + 1) :=
          mul_lt_mul_of_pos_right (ht_lt.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hsub : rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h = 0 := by
    rw [rockafellarSubderiv_coe]
    exact ((continuous_coe_real_ereal.tendsto 0).comp htend).liminf_eq
  exact ⟨by rw [hasDirDerivAt_iff]; exact htend.comp (tendsto_const_nhds.prodMk tendsto_id), hsub⟩

private lemma abs_sub_le_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {δ K : ℝ}
    (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Metric.ball (0 : ℝ) δ, x ≠ 0 → HasDerivAt f (f' x) x ∧ |f' x| ≤ K)
    (h0 : ∀ x ∈ Metric.ball (0 : ℝ) δ, |f x| ≤ K * |x|) :
    ∀ y ∈ Metric.ball (0 : ℝ) δ, ∀ z ∈ Metric.ball (0 : ℝ) δ,
      |f y - f z| ≤ K * |y - z| := by
  have hinterval : ∀ a b : ℝ, a < b →
      (∀ x ∈ Icc a b, x ∈ Metric.ball (0 : ℝ) δ ∧ x ≠ 0) → |f b - f a| ≤ K * (b - a) := by
    intro a b hab_lt hab_mem
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab_lt
      (fun x hx ↦ (hd x (hab_mem x hx).1 (hab_mem x hx).2).1.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (hab_mem x ⟨hx.1.le, hx.2.le⟩).1 (hab_mem x ⟨hx.1.le, hx.2.le⟩).2).1)
    have hfc := (hd c (hab_mem c ⟨hc.1.le, hc.2.le⟩).1 (hab_mem c ⟨hc.1.le, hc.2.le⟩).2).2
    rwa [hslope, abs_div, abs_of_pos (sub_pos.mpr hab_lt), div_le_iff₀ (sub_pos.mpr hab_lt)] at hfc
  have hordered : ∀ a ∈ Metric.ball (0 : ℝ) δ, ∀ b ∈ Metric.ball (0 : ℝ) δ,
      a ≤ b → |f b - f a| ≤ K * (b - a) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · have ha' : -a < δ := by
          simpa [Metric.mem_ball, dist_zero_right, abs_of_neg (hab_lt.trans hb_neg)] using ha
        refine hinterval a b hab_lt fun x hx ↦ ⟨Metric.mem_ball.mpr ?_, (hx.2.trans_lt hb_neg).ne⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonpos (hx.2.trans hb_neg.le)]
        linarith [hx.1, ha']
      · have hfa := h0 a ha
        rw [hf0, zero_sub, abs_neg]; rw [abs_of_neg hab_lt] at hfa; linarith
      · rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
        · have htri := abs_sub_le (f b) (f 0) (f a)
          have hfb := h0 b hb; rw [abs_of_pos hb_pos] at hfb
          have hfa := h0 a ha; rw [abs_of_neg ha_neg] at hfa
          rw [hf0, sub_zero, zero_sub, abs_neg] at htri
          linarith
        · have hfb := h0 b hb; rw [abs_of_pos hb_pos] at hfb
          simpa [hf0] using hfb
        · have hb' : b < δ := by
            simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hb_pos] using hb
          refine hinterval a b hab_lt fun x hx ↦
            ⟨Metric.mem_ball.mpr ?_, (ha_pos.trans_le hx.1).ne'⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos.trans_le hx.1)]
          linarith [hx.2, hb']
  intro y hy z hz
  rcases le_total y z with hyz | hzy
  · rw [abs_sub_comm y z, abs_of_nonneg (sub_nonneg.mpr hyz), abs_sub_comm (f y) (f z)]
    exact hordered y hy z hz hyz
  · rw [abs_of_nonneg (sub_nonneg.mpr hzy)]
    exact hordered z hz y hy hzy

private lemma clarkeDirDeriv_zero_le_of_ball_lip {f : ℝ → ℝ} {δ K : ℝ} (hδ : 0 < δ)
    (hlip : ∀ y ∈ Metric.ball (0 : ℝ) δ, ∀ z ∈ Metric.ball (0 : ℝ) δ,
      |f y - f z| ≤ K * |y - z|) (h : ℝ) :
    clarkeDirDeriv f 0 h ≤ ((K * |h| : ℝ) : EReal) := by
  rw [clarkeDirDeriv_def]
  refine ereal_limsup_le_of_eventually_le ?_
  let η : ℝ := δ / (2 * (|h| + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))
    (Ioo_mem_nhdsGT hη)] with p ⟨hy, ht_pos, ht_lt⟩
  have hy_ball : p.1 ∈ Metric.ball (0 : ℝ) δ :=
    Metric.ball_subset_ball (half_le_self hδ.le) hy
  have hyth_ball : p.1 + p.2 * h ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy ⊢
    have hprod : p.2 * |h| < δ / 2 := by
      have h1 : p.2 * |h| ≤ p.2 * (|h| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have h2 : p.2 * (|h| + 1) < (δ / (2 * (|h| + 1))) * (|h| + 1) :=
        mul_lt_mul_of_pos_right ht_lt (by positivity)
      rw [show (δ / (2 * (|h| + 1))) * (|h| + 1) = δ / 2 by field_simp] at h2
      linarith
    calc |p.1 + p.2 * h| ≤ |p.1| + |p.2 * h| := abs_add_le _ _
      _ = |p.1| + p.2 * |h| := by rw [abs_mul, abs_of_pos ht_pos]
      _ < δ / 2 + δ / 2 := add_lt_add hy hprod
      _ = δ := add_halves δ
  rw [EReal.coe_le_coe_iff, smul_eq_mul, div_le_iff₀ ht_pos]
  have hbd := hlip (p.1 + p.2 * h) hyth_ball p.1 hy_ball
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_pos] at hbd
  linarith [(abs_le.mp hbd).2]

private lemma clarkeDirDeriv_zero_ge_of_mvt {f f' : ℝ → ℝ} {h L : ℝ} (hh : h ≠ 0)
    {a b : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (ha_lim : Tendsto a atTop (𝓝 0)) (hb_lim : Tendsto b atTop (𝓝 0))
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hmvt : ∀ c : ℕ → ℝ, (∀ n, c n ∈ Ioo (a n) (b n)) →
      Tendsto (fun n ↦ h * f' (c n)) atTop (𝓝 L)) :
    (L : EReal) ≤ clarkeDirDeriv f 0 h := by
  let y : ℕ → ℝ := fun n ↦ if 0 < h then a n else b n
  let t : ℕ → ℝ := fun n ↦ (b n - a n) / |h|
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    by_cases hh_pos : 0 < h
    · simpa [y, hh_pos] using ha_lim
    · simpa [y, hh_pos] using hb_lim
  have ht_pos : ∀ n, 0 < t n := fun n ↦ div_pos (sub_pos.mpr (hab n)) (abs_pos.mpr hh)
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa [sub_self, zero_div] using (hb_lim.sub ha_lim).div_const |h|
  have hseq : Tendsto (fun n : ℕ ↦ (y n, t n)) atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Tendsto.prodMk hy_lim (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩)
  have hex_c : ∀ n, ∃ c ∈ Ioo (a n) (b n), f' c = (f (b n) - f (a n)) / (b n - a n) := fun n ↦
    exists_hasDerivAt_eq_slope f f' (hab n)
      (fun x hx ↦ (hderiv x ((ha_pos n).trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ((ha_pos n).trans hx.1))
  choose c hc_mem hc_eq using hex_c
  have hq_eq : ∀ n, (f (y n + t n * h) - f (y n)) / t n = h * f' (c n) := fun n ↦ by
    have hba : b n - a n ≠ 0 := (sub_pos.mpr (hab n)).ne'
    rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
    · have hy_eq : y n = b n := ite_eq_right (not_lt.mpr hh_neg.le)
      have harg : y n + t n * h = a n := by
        rw [hy_eq]; dsimp only [t]; rw [abs_of_neg hh_neg]; field_simp [hh]; ring
      rw [harg, hy_eq, hc_eq n]
      dsimp only [t]; rw [abs_of_neg hh_neg]; field_simp [hh, hba]; ring
    · have hy_eq : y n = a n := ite_eq_left hh_pos
      have harg : y n + t n * h = b n := by
        rw [hy_eq]; dsimp only [t]; rw [abs_of_pos hh_pos]; field_simp [hh]; ring
      rw [harg, hy_eq, hc_eq n]
      dsimp only [t]; rw [abs_of_pos hh_pos]; field_simp [hh, hba]
  have htend :
      Tendsto (fun n : ℕ ↦ (((f (y n + t n • h) - f (y n)) / t n : ℝ) : EReal))
        atTop (𝓝 (L : EReal)) :=
    ((continuous_coe_real_ereal.tendsto L).comp (hmvt c hc_mem)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [smul_eq_mul, hq_eq n]
  rw [clarkeDirDeriv_def]
  have hcomp := limsup_comp_le_of_tendsto hseq
    (fun p : ℝ × ℝ ↦ (((f (p.1 + p.2 • h) - f p.1) / p.2 : ℝ) : EReal))
  exact htend.limsup_eq.symm.trans_le hcomp

private lemma clarkeDirDeriv_zero_le_of_ball_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (f' x) x)
    (hderiv_bd : ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
      (∀ x ∈ Metric.ball (0 : ℝ) δ, x ≠ 0 → |f' x| ≤ 1 + ε) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) δ, |f x| ≤ (1 + ε) * |x|)) (h : ℝ) :
    clarkeDirDeriv f 0 h ≤ ((|h| : ℝ) : EReal) := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro r hr
  rw [EReal.coe_lt_coe_iff] at hr
  let ε : ℝ := (r - |h|) / (2 * (|h| + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by positivity)
  obtain ⟨δ, hδ, hbd_deriv, hbd_val⟩ := hderiv_bd ε hε
  have hlip := abs_sub_le_of_hasDerivAt_ne_zero hf0
    (fun x hx hne ↦ ⟨hderiv x hne, hbd_deriv x hx hne⟩) hbd_val
  have hcl := clarkeDirDeriv_zero_le_of_ball_lip hδ hlip h
  have hlt_fin : (1 + ε) * |h| < r := by
    have hmul : ε * |h| < (r - |h|) / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [sub_pos.mpr hr, abs_nonneg h]
    linarith
  exact (hcl.trans_lt (EReal.coe_lt_coe_iff.mpr hlt_fin)).le

private lemma clarkeDirDeriv_zero_ge_of_rec_mvt {f f' : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (M : ℕ → ℝ) (hM_pos : ∀ n, 0 < M n) (hM_tend : Tendsto M atTop atTop)
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hmvt : ∀ c : ℕ → ℝ, (∀ n, M n < 1 / c n ∧ 1 / c n < M n + 1 / ((n : ℝ) + 1)) →
      Tendsto (fun n ↦ h * f' (c n)) atTop (𝓝 |h|)) :
    ((|h| : ℝ) : EReal) ≤ clarkeDirDeriv f 0 h := by
  let a : ℕ → ℝ := fun n ↦ 1 / (M n + 1 / ((n : ℝ) + 1))
  let b : ℕ → ℝ := fun n ↦ 1 / M n
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos zero_lt_one (add_pos (hM_pos n) (by positivity))
  have hab : ∀ n, a n < b n := fun n ↦
    one_div_lt_one_div_of_lt (hM_pos n) (lt_add_of_pos_right _ (by positivity))
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hM_tend.atTop_add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hb_lim : Tendsto b atTop (𝓝 0) := tendsto_const_nhds.div_atTop hM_tend
  refine clarkeDirDeriv_zero_ge_of_mvt hh ha_pos hab ha_lim hb_lim hderiv fun c hc ↦ ?_
  refine hmvt c fun n ↦ ?_
  have hc_pos : 0 < c n := (ha_pos n).trans (hc n).1
  have h1 : M n < 1 / c n := by
    have hb' : c n < 1 / M n := (hc n).2
    rwa [lt_one_div (hM_pos n) hc_pos]
  have h2 : 1 / c n < M n + 1 / ((n : ℝ) + 1) := by
    have ha' : 1 / (M n + 1 / ((n : ℝ) + 1)) < c n := (hc n).1
    rwa [one_div_lt hc_pos (add_pos (hM_pos n) (by positivity))]
  exact ⟨h1, h2⟩

private lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ a * ((n : ℝ) + 1) + c) atTop atTop :=
  ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop ha).atTop_add
    tendsto_const_nhds

private lemma tendsto_div_mul_add_nhdsGT (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ 1 / (a * (b * ((n : ℝ) + 1) + c))) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ by
    have hpos : 0 < b * ((n : ℝ) + 1) + c := by positivity
    exact div_pos one_pos (mul_pos ha hpos)⟩
  exact tendsto_const_nhds.div_atTop ((tendsto_mul_add_atTop hb c).const_mul_atTop ha)

private lemma tendsto_one_add_inv_nat :
    Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma not_upperSemicontinuousAt_dirDeriv_zero_one {f : ℝ → ℝ}
    (hd0 : HasDirDerivAt f 0 0 1)
    (hjump : ∀ δ : ℝ, 0 < δ → ∃ x ∈ Metric.ball (0 : ℝ) δ, 1 ≤ dirDeriv f x 1) :
    ¬ UpperSemicontinuousAt (fun x : ℝ ↦ dirDeriv f x 1) 0 := by
  intro husc
  have hlt : dirDeriv f 0 1 < (1 / 2 : ℝ) := by rw [hd0.dirDeriv_eq]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (husc (1 / 2) hlt)
  obtain ⟨x, hx_ball, hx_ge⟩ := hjump δ hδ
  have hbad : dirDeriv f x 1 < 1 / 2 := hball hx_ball
  linarith

private lemma not_hasDirDerivAt_zero_of_two_seqs {f : ℝ → ℝ} {h d₁ d₂ : ℝ} (hne : d₁ ≠ d₂)
    {t₁ t₂ : ℕ → ℝ} (ht₁ : Tendsto t₁ atTop (𝓝[>] (0 : ℝ)))
    (ht₂ : Tendsto t₂ atTop (𝓝[>] (0 : ℝ)))
    (hv₁ : ∀ n, (f (0 + t₁ n • h) - f 0) / t₁ n = d₁)
    (hv₂ : ∀ n, (f (0 + t₂ n • h) - f 0) / t₂ n = d₂) :
    ¬ ∃ d : ℝ, HasDirDerivAt f d 0 h := by
  rintro ⟨d, hd⟩
  have hd₁ : Tendsto (fun _ : ℕ ↦ d₁) atTop (𝓝 d) := (hd.comp ht₁).congr fun n ↦ hv₁ n
  have hd₂ : Tendsto (fun _ : ℕ ↦ d₂) atTop (𝓝 d) := (hd.comp ht₂).congr fun n ↦ hv₂ n
  exact hne ((tendsto_nhds_unique tendsto_const_nhds hd₁).trans
    (tendsto_nhds_unique hd₂ tendsto_const_nhds))

private lemma clarkeDirDeriv_zero_le_one_of_sq {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hsq : ∀ x : ℝ, |f x| ≤ x ^ 2)
    (hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (f' x) x)
    (hderiv_bd : ∀ x : ℝ, x ≠ 0 → |f' x| ≤ 2 * |x| + 1) (h : ℝ) :
    clarkeDirDeriv f 0 h ≤ ((|h| : ℝ) : EReal) := by
  refine clarkeDirDeriv_zero_le_of_ball_deriv hf0 hderiv
    (fun ε hε ↦ ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε),
      fun x hx hne ↦ ?_, fun x hx ↦ ?_⟩) h
  · have hx_lt : |x| < ε / 2 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hx : |x| < min 1 (ε / 2)).trans_le
        (min_le_right _ _)
    linarith [hderiv_bd x hne]
  · have hx_lt : |x| < 1 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hx : |x| < min 1 (ε / 2)).trans_le
        (min_le_left _ _)
    have hle1 : x ^ 2 ≤ |x| := by
      rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg x) hx_lt.le
    exact (hsq x).trans (hle1.trans (le_mul_of_one_le_left (abs_nonneg x) (by linarith)))

private lemma tendsto_rec_delta_c {M c : ℕ → ℝ} (hM_tend : Tendsto M atTop atTop)
    (hc : ∀ n, M n < 1 / c n ∧ 1 / c n < M n + 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n ↦ 1 / c n - M n) atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) := by
  refine ⟨squeeze_zero (fun n ↦ (sub_pos.mpr (hc n).1).le)
    (fun n ↦ (sub_lt_iff_lt_add'.mpr (hc n).2).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)), ?_⟩
  have h1div : Tendsto (fun n ↦ 1 / c n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc n).1.le) hM_tend
  exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1div).congr fun n ↦ one_div_one_div (c n)

private lemma tendsto_mul_sub_cos_if {h : ℝ} (hh : h ≠ 0) {g u : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ h * (g n - if 0 < h then -Real.cos (u n) else Real.cos (u n)))
      atTop (𝓝 |h|) := by
  have hcos : Tendsto (fun n ↦ Real.cos (u n)) atTop (𝓝 1) := by
    have h1 := (Real.continuous_cos.tendsto 0).comp hu
    rw [Real.cos_zero] at h1
    exact h1
  rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
  · have hneg : ¬ (0 < h) := not_lt.mpr hh_neg.le
    simp only [hneg, ↓reduceIte]
    simpa [abs_of_neg hh_neg] using tendsto_const_nhds.mul (hg.sub hcos)
  · simp only [hh_pos, ↓reduceIte]
    simpa [abs_of_pos hh_pos] using tendsto_const_nhds.mul (hg.sub hcos.neg)

/-! ### Example 4: `x ↦ x * sin (1 / x)` -/

section Example4

/-- Function `ex4Fun x = if x = 0 then 0 else x * Real.sin (1 / x)`. -/
noncomputable def ex4Fun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (1 / x)

/-- Definitional unfolding of `Papers.arxiv_2209_02118.ex4Fun`. -/
theorem ex4Fun_def (x : ℝ) :
    ex4Fun x = if x = 0 then 0 else x * Real.sin (1 / x) := rfl

/-- Evaluation of `ex4Fun` at `0`. -/
@[simp]
theorem ex4Fun_zero : ex4Fun 0 = 0 := by simp [ex4Fun_def]

/-- Evaluation of `ex4Fun` for `x ≠ 0`. -/
@[simp]
theorem ex4Fun_ne_zero {x : ℝ} (hx : x ≠ 0) : ex4Fun x = x * Real.sin (1 / x) := by
  simp [ex4Fun_def, hx]

private lemma ex4_seq_quot {h c v : ℝ} (hh : h ≠ 0) (hc : 0 ≤ c)
    (hsin : ∀ k : ℕ, Real.sin (2 * π * ((k : ℝ) + 1) + c) = v) (n : ℕ) :
    (ex4Fun (0 + (1 / (|h| * (2 * π * ((n : ℝ) + 1) + c))) • h) - ex4Fun 0) /
      (1 / (|h| * (2 * π * ((n : ℝ) + 1) + c))) =
      if 0 < h then v * h else -(v * h) := by
  let θ : ℝ := 2 * π * ((n : ℝ) + 1) + c
  let t : ℝ := 1 / (|h| * θ)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have ht_ne : t ≠ 0 := (div_pos one_pos (mul_pos (abs_pos.mpr hh) hθ_pos)).ne'
  have hth_ne : t * h ≠ 0 := mul_ne_zero ht_ne hh
  rw [zero_add, ex4Fun_zero, sub_zero, smul_eq_mul, ex4Fun_ne_zero hth_ne]
  rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
  · have hneg : ¬ (0 < h) := not_lt.mpr hh_neg.le
    have hinv : 1 / (t * h) = -θ := by
      dsimp only [t]; rw [abs_of_neg hh_neg]; field_simp [hh, hθ_pos.ne']
    rw [hinv, Real.sin_neg, hsin n, ite_eq_right hneg, mul_assoc, mul_div_cancel_left₀ _ ht_ne]
    ring
  · have hinv : 1 / (t * h) = θ := by
      dsimp only [t]; rw [abs_of_pos hh_pos]; field_simp [hh, hθ_pos.ne']
    rw [hinv, hsin n, ite_eq_left hh_pos, mul_assoc, mul_div_cancel_left₀ _ ht_ne]; ring

private lemma abs_ex4Fun_le (x : ℝ) : |ex4Fun x| ≤ |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ex4Fun_ne_zero hx, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)

/-- Exact Rockafellar subderivative of `ex4Fun` at `0`: `df_4(0; h) = -|h|` (i.e. `h` for `h < 0`,
`-h` for `h ≥ 0`). -/
theorem rockafellarSubderiv_ex4Fun_zero (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex4Fun z : EReal)) 0 h = ((-|h| : ℝ) : EReal) := by
  refine rockafellarSubderiv_zero_eq_neg_abs ex4Fun_zero abs_ex4Fun_le (fun h hh ↦ ?_) h
  let t : ℕ → ℝ := fun n ↦ 1 / (|h| * (2 * π * ((n : ℝ) + 1) + 3 * π / 2))
  have ht_tend := tendsto_div_mul_add_nhdsGT |h| (2 * π) (3 * π / 2)
    (abs_pos.mpr hh) (by positivity) (by positivity)
  refine ⟨t, fun n ↦ div_pos one_pos (mul_pos (abs_pos.mpr hh) (by positivity)),
    (tendsto_nhdsWithin_iff.mp ht_tend).1, fun n ↦ ?_⟩
  have hq := ex4_seq_quot hh (c := 3 * π / 2) (v := -1) (by positivity)
    (fun k ↦ by rw [sin_two_pi_succ_add, sin_three_pi_div_two]) n
  rw [zero_add, ex4Fun_zero, sub_zero, smul_eq_mul] at hq
  dsimp only [t]; rw [hq]
  rcases lt_or_gt_of_ne hh with hn | hp
  · simp [not_lt.mpr hn.le, abs_of_neg hn]
  · simp [hp, abs_of_pos hp]

/-- `ex4Fun` satisfies `df_4(0; x - 0) ≤ f_4(x) - f_4(0)` everywhere and hence is radially
epidifferentiable at `0` with `f_4^r(0; h) = df_4(0; h) = -|h|`. -/
theorem isRadiallyEpidifferentiableAt_ex4Fun_zero :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex4Fun z : EReal)) 0 :=
  (radialEpideriv_zero_of_rockafellarSubderiv_neg_abs ex4Fun_zero abs_ex4Fun_le
    rockafellarSubderiv_ex4Fun_zero).1

/-- Exact radial epiderivative of `ex4Fun` at `0`: `f_4^r(0; h) = df_4(0; h) = -|h|` (`h` if
`h < 0`, `-h` if `h > 0`, `0` if `h = 0`). -/
theorem radialEpideriv_ex4Fun_zero (h : ℝ) :
    radialEpideriv (fun z ↦ (ex4Fun z : EReal)) 0 h = ((-|h| : ℝ) : EReal) ∧
      radialEpideriv (fun z ↦ (ex4Fun z : EReal)) 0 h =
        (if h < 0 then (h : EReal) else ((-h : ℝ) : EReal)) :=
  (radialEpideriv_zero_of_rockafellarSubderiv_neg_abs ex4Fun_zero abs_ex4Fun_le
    rockafellarSubderiv_ex4Fun_zero).2 h

/-- For `h ≠ 0`, `ex4Fun` has no finite directional derivative at `0`. -/
theorem not_hasDirDerivAt_ex4Fun_zero {h : ℝ} (hh : h ≠ 0) :
    ¬ ∃ d : ℝ, HasDirDerivAt ex4Fun d 0 h := by
  let s₁ : ℕ → ℝ := fun n ↦ 1 / (|h| * (2 * π * ((n : ℝ) + 1) + π / 2))
  let s₂ : ℕ → ℝ := fun n ↦ 1 / (|h| * (2 * π * ((n : ℝ) + 1) + 3 * π / 2))
  have hne : (if 0 < h then h else -h) ≠ (if 0 < h then -h else h) := by
    intro heq; split_ifs at heq <;> exact hh (by linarith)
  refine not_hasDirDerivAt_zero_of_two_seqs hne (t₁ := s₁) (t₂ := s₂)
    (tendsto_div_mul_add_nhdsGT |h| (2 * π) (π / 2)
      (abs_pos.mpr hh) (by positivity) (by positivity))
    (tendsto_div_mul_add_nhdsGT |h| (2 * π) (3 * π / 2)
      (abs_pos.mpr hh) (by positivity) (by positivity))
    (fun n ↦ ?_) (fun n ↦ ?_)
  · simpa [s₁] using ex4_seq_quot hh (c := π / 2) (v := 1) (by positivity)
      (fun k ↦ by rw [sin_two_pi_succ_add, Real.sin_pi_div_two]) n
  · simpa [s₂] using ex4_seq_quot hh (c := 3 * π / 2) (v := -1) (by positivity)
      (fun k ↦ by rw [sin_two_pi_succ_add, sin_three_pi_div_two]) n

/-- For `h ≠ 0`, the Clarke directional derivative `clarkeDirDeriv ex4Fun 0 h` equals `⊤` (no
finite Clarke directional derivative exists). -/
theorem clarkeDirDeriv_ex4Fun_zero {h : ℝ} (hh : h ≠ 0) :
    clarkeDirDeriv ex4Fun 0 h = ⊤ := by
  rw [clarkeDirDeriv_def, EReal.eq_top_iff_forall_lt]
  intro r
  let A : ℕ → ℝ := fun n ↦ 2 * π * ((n : ℝ) + 1)
  let B : ℕ → ℝ := fun n ↦ 2 * π * ((n : ℝ) + 1) + π
  let C : ℕ → ℝ := fun n ↦ 2 * π * ((n : ℝ) + 1) + π / 2
  let Y : ℕ → ℝ := fun n ↦ if 0 < h then B n else A n
  let y : ℕ → ℝ := fun n ↦ 1 / Y n
  let z : ℕ → ℝ := fun n ↦ 1 / C n
  let t : ℕ → ℝ := fun n ↦ (z n - y n) / h
  have hA_tend : Tendsto A atTop atTop :=
    (tendsto_mul_add_atTop (by positivity : (0 : ℝ) < 2 * π) 0).congr fun _ ↦ by
      dsimp [A]; ring
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    by_cases hh_pos : 0 < h
    · simpa [Y, hh_pos] using hA_tend.atTop_add tendsto_const_nhds
    · simpa [Y, hh_pos] using hA_tend
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hA_tend.atTop_add tendsto_const_nhds)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    dsimp only [t, z, y, Y]
    rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
    · rw [ite_eq_right (not_lt.mpr hh_neg.le)]
      exact div_pos_of_neg_of_neg (sub_neg.mpr (one_div_lt_one_div_of_lt (by dsimp [A]; positivity)
        (by dsimp [A, C]; linarith [Real.pi_pos]))) hh_neg
    · rw [ite_eq_left hh_pos]
      exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by dsimp [C]; positivity)
        (by dsimp [C, B]; linarith [Real.pi_pos]))) hh_pos
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa [sub_self, zero_div] using (hz_lim.sub hy_lim).div_const h
  have hseq : Tendsto (fun n : ℕ ↦ (y n, t n)) atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Tendsto.prodMk hy_lim (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩)
  have hcomp := limsup_comp_le_of_tendsto hseq
    (fun p : ℝ × ℝ ↦ (((ex4Fun (p.1 + p.2 • h) - ex4Fun p.1) / p.2 : ℝ) : EReal))
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one r)) (le_trans ?_ hcomp)
  refine ereal_le_limsup_of_eventually_le ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((r + 1) / (4 * |h|))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [EReal.coe_le_coe_iff, smul_eq_mul,
    show y n + t n * h = z n by dsimp [t]; field_simp [hh]; ring]
  have hz_ne : z n ≠ 0 := by dsimp [z, C]; positivity
  have hy_ne : y n ≠ 0 := by
    dsimp [y, Y]; by_cases hp : 0 < h <;> [rw [ite_eq_left hp]; rw [ite_eq_right hp]] <;> positivity
  have hsinC : Real.sin (C n) = 1 := by
    dsimp only [C]; rw [sin_two_pi_succ_add, Real.sin_pi_div_two]
  have hsinY : Real.sin (Y n) = 0 := by
    dsimp only [Y]; by_cases hp : 0 < h
    · rw [ite_eq_left hp]; dsimp only [B]; rw [sin_two_pi_succ_add, Real.sin_pi]
    · rw [ite_eq_right hp]; dsimp only [A]; rw [← add_zero (2 * π * _), sin_two_pi_succ_add,
        Real.sin_zero]
  have hz_val : ex4Fun (z n) = 1 / C n := by
    rw [ex4Fun_ne_zero hz_ne]; dsimp [z]; rw [one_div_one_div, hsinC, mul_one]
  have hy_val : ex4Fun (y n) = 0 := by
    rw [ex4Fun_ne_zero hy_ne]; dsimp [y]; rw [one_div_one_div, hsinY, mul_zero]
  rw [hz_val, hy_val, sub_zero]
  have ht_eq : t n = (π / 2) / (C n * Y n * |h|) := by
    have hCn : C n ≠ 0 := by dsimp [C]; positivity
    rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
    · have hAn : A n ≠ 0 := by dsimp [A]; positivity
      have hY : Y n = A n := by dsimp [Y]; exact ite_eq_right (not_lt.mpr hh_neg.le)
      have hsub : 1 / C n - 1 / A n = -(π / 2) / (C n * A n) := by
        have hdiff : A n - C n = -(π / 2) := by dsimp [C, A]; ring
        rw [← hdiff]; field_simp [hCn, hAn]
      dsimp only [t, z, y]; rw [hY, hsub, abs_of_neg hh_neg]
      field_simp [hh, hCn, hAn, Real.pi_pos.ne']
    · have hBn : B n ≠ 0 := by dsimp [B]; positivity
      have hY : Y n = B n := by dsimp [Y]; exact ite_eq_left hh_pos
      have hsub : 1 / C n - 1 / B n = (π / 2) / (C n * B n) := by
        have hdiff : B n - C n = π / 2 := by dsimp [B, C]; ring
        rw [← hdiff]; field_simp [hCn, hBn]
      dsimp only [t, z, y]; rw [hY, hsub, abs_of_pos hh_pos]
      field_simp [hh, hCn, hBn, Real.pi_pos.ne']
  have hq : (1 / C n) / t n = |h| * Y n / (π / 2) := by
    have hCn : C n ≠ 0 := by dsimp [C]; positivity
    have hYn : Y n ≠ 0 := by
      dsimp [Y]; by_cases hp : 0 < h <;> [rw [ite_eq_left hp]; rw [ite_eq_right hp]] <;> positivity
    rw [ht_eq]; field_simp [hCn, hYn, abs_ne_zero.mpr hh, Real.pi_pos.ne']
  have hAY : A n ≤ Y n := by
    dsimp [Y, A, B]; by_cases hp : 0 < h <;> simp [hp, Real.pi_pos.le]
  have hAn_ge : 4 * (n + 1 : ℝ) ≤ Y n / (π / 2) := by
    have h1 : 4 * (n + 1 : ℝ) ≤ A n / (π / 2) := by
      dsimp [A]; field_simp [Real.pi_pos.ne']; ring_nf; rfl
    exact h1.trans (div_le_div_of_nonneg_right hAY (by positivity))
  have hmul : 4 * |h| * ((n : ℝ) + 1) ≤ |h| * Y n / (π / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hAn_ge (abs_nonneg h)
    linarith [show |h| * (Y n / (π / 2)) = |h| * Y n / (π / 2) by ring]
  have hr1 : r + 1 ≤ 4 * |h| * ((n : ℝ) + 1) := by
    have hn_ge : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h1 : (r + 1) / (4 * |h|) < (n : ℝ) + 1 := hN.trans_le (by linarith)
    linarith [(div_lt_iff₀ (by positivity : 0 < 4 * |h|)).mp h1]
  rw [hq]; linarith

/-- `ex4Fun` is not locally Lipschitz at `0`. -/
theorem not_isLocallyLipschitzAt_ex4Fun_zero : ¬ IsLocallyLipschitzAt ex4Fun 0 := by
  rintro ⟨K, hK⟩
  exact hK.clarkeDirDeriv_ne_top 1 (clarkeDirDeriv_ex4Fun_zero one_ne_zero)

end Example4

/-! ### Example 5: `x ↦ x * sin (log |x|)` -/

section Example5

/-- Function `ex5Fun x = if x = 0 then 0 else x * Real.sin (Real.log |x|)`. -/
noncomputable def ex5Fun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (Real.log |x|)

/-- Definitional unfolding of `Papers.arxiv_2209_02118.ex5Fun`. -/
theorem ex5Fun_def (x : ℝ) :
    ex5Fun x = if x = 0 then 0 else x * Real.sin (Real.log |x|) := rfl

/-- Evaluation of `ex5Fun` at `0`. -/
@[simp]
theorem ex5Fun_zero : ex5Fun 0 = 0 := by simp [ex5Fun_def]

/-- Evaluation of `ex5Fun` for `x ≠ 0`. -/
@[simp]
theorem ex5Fun_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ex5Fun x = x * Real.sin (Real.log |x|) := by
  simp [ex5Fun_def, hx]

private lemma ex5_seq_quot {h c v : ℝ} (hh : h ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (-(2 * π * ((k : ℝ) + 1) + c)) = v) (n : ℕ) :
    (ex5Fun (0 + (|h|⁻¹ * Real.exp (-(2 * π * ((n : ℝ) + 1) + c))) • h) - ex5Fun 0) /
      (|h|⁻¹ * Real.exp (-(2 * π * ((n : ℝ) + 1) + c))) = v * h := by
  let t : ℝ := |h|⁻¹ * Real.exp (-(2 * π * ((n : ℝ) + 1) + c))
  have ht_pos : 0 < t := mul_pos (inv_pos.mpr (abs_pos.mpr hh)) (Real.exp_pos _)
  have hth_ne : t * h ≠ 0 := mul_ne_zero ht_pos.ne' hh
  have hth_abs : |t * h| = Real.exp (-(2 * π * ((n : ℝ) + 1) + c)) := by
    dsimp only [t]
    rw [abs_mul, abs_of_pos ht_pos, mul_assoc, mul_comm (Real.exp _), ← mul_assoc,
      inv_mul_cancel₀ (abs_pos.mpr hh).ne', one_mul]
  rw [zero_add, ex5Fun_zero, sub_zero, smul_eq_mul, ex5Fun_ne_zero hth_ne,
    hth_abs, Real.log_exp, hsin n, mul_assoc, mul_div_cancel_left₀ _ ht_pos.ne']; ring

private lemma abs_ex5Fun_le (x : ℝ) : |ex5Fun x| ≤ |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ex5Fun_ne_zero hx, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)

private lemma ex5Fun_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ex5Fun (Real.sin (Real.log |x|) + Real.cos (Real.log |x|)) x := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log |t|) x⁻¹ x := by
    simpa only [Real.log_abs] using Real.hasDerivAt_log hx
  have hmul := (hasDerivAt_id' x).mul hlog.sin
  refine (hmul.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp [hx]
  · filter_upwards [eventually_ne_nhds hx] with y hy
    exact ex5Fun_ne_zero hy

/-- Exact Rockafellar subderivative of `ex5Fun` at `0`: `df_5(0; h) = -|h|`. -/
theorem rockafellarSubderiv_ex5Fun_zero (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex5Fun z : EReal)) 0 h = ((-|h| : ℝ) : EReal) := by
  refine rockafellarSubderiv_zero_eq_neg_abs ex5Fun_zero abs_ex5Fun_le (fun h hh ↦ ?_) h
  let c : ℝ := if 0 < h then π / 2 else 3 * π / 2
  let t : ℕ → ℝ := fun n ↦ |h|⁻¹ * Real.exp (-(2 * π * ((n : ℝ) + 1) + c))
  refine ⟨t, fun n ↦ mul_pos (inv_pos.mpr (abs_pos.mpr hh)) (Real.exp_pos _), ?_, fun n ↦ ?_⟩
  · simpa [t, mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (tendsto_mul_add_atTop (by positivity : (0 : ℝ) < 2 * π) c)))
  · rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
    · have hc : c = 3 * π / 2 := ite_eq_right (not_lt.mpr hh_neg.le)
      have hq := ex5_seq_quot hh (c := 3 * π / 2) (v := 1)
        (fun k ↦ by rw [Real.sin_neg, sin_two_pi_succ_add, sin_three_pi_div_two, neg_neg]) n
      simpa [t, hc, abs_of_neg hh_neg] using hq
    · have hc : c = π / 2 := ite_eq_left hh_pos
      have hq := ex5_seq_quot hh (c := π / 2) (v := -1)
        (fun k ↦ by rw [Real.sin_neg, sin_two_pi_succ_add, Real.sin_pi_div_two]) n
      simpa [t, hc, abs_of_pos hh_pos] using hq

/-- `ex5Fun` is radially epidifferentiable at `0`. -/
theorem isRadiallyEpidifferentiableAt_ex5Fun_zero :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex5Fun z : EReal)) 0 :=
  (radialEpideriv_zero_of_rockafellarSubderiv_neg_abs ex5Fun_zero abs_ex5Fun_le
    rockafellarSubderiv_ex5Fun_zero).1

/-- Exact radial epiderivative of `ex5Fun` at `0`: `f_5^r(0; h) = df_5(0; h) = -|h|`. -/
theorem radialEpideriv_ex5Fun_zero (h : ℝ) :
    radialEpideriv (fun z ↦ (ex5Fun z : EReal)) 0 h = ((-|h| : ℝ) : EReal) ∧
      radialEpideriv (fun z ↦ (ex5Fun z : EReal)) 0 h =
        (if h < 0 then (h : EReal) else ((-h : ℝ) : EReal)) :=
  (radialEpideriv_zero_of_rockafellarSubderiv_neg_abs ex5Fun_zero abs_ex5Fun_le
    rockafellarSubderiv_ex5Fun_zero).2 h

/-- For `h ≠ 0`, `ex5Fun` has no finite directional derivative at `0`. -/
theorem not_hasDirDerivAt_ex5Fun_zero {h : ℝ} (hh : h ≠ 0) :
    ¬ ∃ d : ℝ, HasDirDerivAt ex5Fun d 0 h := by
  have ht_tend : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ |h|⁻¹ * Real.exp (-(2 * π * ((n : ℝ) + 1) + c)))
        atTop (𝓝[>] (0 : ℝ)) := fun c ↦ by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
      mul_pos (inv_pos.mpr (abs_pos.mpr hh)) (Real.exp_pos _)⟩
    simpa [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (tendsto_mul_add_atTop (by positivity : (0 : ℝ) < 2 * π) c)))
  refine not_hasDirDerivAt_zero_of_two_seqs (by intro heq; exact hh (by linarith) : -h ≠ h)
    (ht_tend (π / 2)) (ht_tend (3 * π / 2)) (fun n ↦ ?_) (fun n ↦ ?_)
  · exact (ex5_seq_quot hh (c := π / 2) (v := -1)
      (fun k ↦ by rw [Real.sin_neg, sin_two_pi_succ_add, Real.sin_pi_div_two]) n).trans
      (neg_one_mul h)
  · exact (ex5_seq_quot hh (c := 3 * π / 2) (v := 1)
      (fun k ↦ by rw [Real.sin_neg, sin_two_pi_succ_add, sin_three_pi_div_two, neg_neg]) n).trans
      (one_mul h)

/-- Exact Clarke directional derivative of `ex5Fun` at `0`:
`clarkeDirDeriv ex5Fun 0 h = √2 * |h|`. -/
theorem clarkeDirDeriv_ex5Fun_zero (h : ℝ) :
    clarkeDirDeriv ex5Fun 0 h = ((Real.sqrt 2 * |h| : ℝ) : EReal) := by
  have hlip : ∀ y ∈ Metric.ball (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : ℝ) 1,
      |ex5Fun y - ex5Fun z| ≤ Real.sqrt 2 * |y - z| := by
    refine abs_sub_le_of_hasDerivAt_ne_zero ex5Fun_zero
      (fun x _ hx ↦ ⟨ex5Fun_hasDerivAt hx, ?_⟩) (fun x _ ↦ ?_)
    · have hsq : (Real.sin (Real.log |x|) + Real.cos (Real.log |x|)) ^ 2 ≤ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (Real.log |x|),
          sq_nonneg (Real.sin (Real.log |x|) - Real.cos (Real.log |x|))]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    · exact (abs_ex5Fun_le x).trans (le_mul_of_one_le_left (abs_nonneg x)
        (by rw [Real.one_le_sqrt]; norm_num))
  have hle := clarkeDirDeriv_zero_le_of_ball_lip zero_lt_one hlip h
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · refine le_antisymm hle ?_
    let θ₀ : ℝ := if 0 < h then π / 4 else 5 * π / 4
    let a : ℕ → ℝ := fun n ↦ Real.exp (-(2 * π * ((n : ℝ) + 1)) + θ₀)
    let b : ℕ → ℝ := fun n ↦ a n * (1 + 1 / ((n : ℝ) + 1))
    have ha_pos : ∀ n, 0 < a n := fun n ↦ Real.exp_pos _
    have hab : ∀ n, a n < b n := fun n ↦
      lt_mul_of_one_lt_right (ha_pos n) (lt_add_of_pos_right 1 (by positivity))
    have ha_lim : Tendsto a atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_mul_add_atTop (by positivity : (0 : ℝ) < 2 * π) 0)).congr'
          (Eventually.of_forall fun n ↦ by dsimp [Function.comp_apply]; ring)
        |>.atBot_add tendsto_const_nhds)
    have hb_lim : Tendsto b atTop (𝓝 0) := by
      simpa [b, mul_one] using ha_lim.mul tendsto_one_add_inv_nat
    refine clarkeDirDeriv_zero_ge_of_mvt
      (f' := fun x : ℝ ↦ Real.sin (Real.log x) + Real.cos (Real.log x))
      hh ha_pos hab ha_lim hb_lim (fun x hx ↦ ?_) (fun c hc ↦ ?_)
    · have hd := ex5Fun_hasDerivAt hx.ne'
      rwa [abs_of_pos hx] at hd
    · let δ : ℕ → ℝ := fun n ↦ Real.log (c n) - Real.log (a n)
      have hδ_pos : ∀ n, 0 < δ n := fun n ↦
        sub_pos.mpr (Real.log_lt_log (ha_pos n) (hc n).1)
      have hδ_lt : ∀ n, δ n < Real.log (1 + 1 / ((n : ℝ) + 1)) := fun n ↦ by
        dsimp only [δ]
        rw [← Real.log_div ((ha_pos n).trans (hc n).1).ne' (ha_pos n).ne']
        refine Real.log_lt_log (div_pos ((ha_pos n).trans (hc n).1) (ha_pos n)) ?_
        exact (div_lt_iff₀ (ha_pos n)).mpr ((hc n).2.trans_eq (mul_comm _ _))
      have hδ_lim : Tendsto δ atTop (𝓝 0) := by
        have hup : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.log_one] using
            (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_one_add_inv_nat
        exact squeeze_zero (fun n ↦ (hδ_pos n).le) (fun n ↦ (hδ_lt n).le) hup
      have hsc : ∀ n, Real.sin (Real.log (c n)) + Real.cos (Real.log (c n)) =
          Real.sin (θ₀ + δ n) + Real.cos (θ₀ + δ n) := fun n ↦ by
        have hlog : Real.log (c n) = θ₀ + δ n - (n + 1 : ℕ) * (2 * π) := by
          dsimp only [δ, a]; rw [Real.log_exp]; push_cast; ring
        rw [hlog, Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi]
      have hcont : Continuous (fun d : ℝ ↦ h * (Real.sin (θ₀ + d) + Real.cos (θ₀ + d))) :=
        by fun_prop
      have hlim0 := (hcont.tendsto 0).comp hδ_lim
      have hlim_eq : h * (Real.sin (θ₀ + 0) + Real.cos (θ₀ + 0)) = Real.sqrt 2 * |h| := by
        rw [add_zero]
        rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
        · have hneg : ¬ (0 < h) := not_lt.mpr hh_neg.le
          have h5sin : Real.sin (5 * π / 4) = -(Real.sqrt 2 / 2) := by
            rw [show 5 * π / 4 = π / 4 + π by ring, Real.sin_add_pi, Real.sin_pi_div_four]
          have h5cos : Real.cos (5 * π / 4) = -(Real.sqrt 2 / 2) := by
            rw [show 5 * π / 4 = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four]
          dsimp only [θ₀]; rw [ite_eq_right hneg, h5sin, h5cos, abs_of_neg hh_neg]; ring
        · dsimp only [θ₀]; rw [ite_eq_left hh_pos, Real.sin_pi_div_four, Real.cos_pi_div_four,
            abs_of_pos hh_pos]; ring
      rw [hlim_eq] at hlim0
      exact hlim0.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [hsc n]

/-- Counterexample showing `clarkeDirDeriv ex5Fun 0 1 = √2 ≠ |1|`. -/
theorem clarkeDirDeriv_ex5Fun_zero_discrepancy :
    clarkeDirDeriv ex5Fun 0 1 = ((Real.sqrt 2 : ℝ) : EReal) ∧
      clarkeDirDeriv ex5Fun 0 1 ≠ ((|1| : ℝ) : EReal) := by
  have hval : clarkeDirDeriv ex5Fun 0 1 = ((Real.sqrt 2 : ℝ) : EReal) := by
    simpa [abs_one, mul_one] using clarkeDirDeriv_ex5Fun_zero 1
  refine ⟨hval, ?_⟩
  rw [hval, abs_one, EReal.coe_one, ne_eq, ← EReal.coe_one, EReal.coe_eq_coe_iff]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact h1.ne'

end Example5

/-! ### Example 6: `x ↦ x^2 * sin (1 / x)` -/

section Example6

/-- Function `ex6Fun x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)`. -/
noncomputable def ex6Fun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

/-- Definitional unfolding of `Papers.arxiv_2209_02118.ex6Fun`. -/
theorem ex6Fun_def (x : ℝ) :
    ex6Fun x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x) := rfl

/-- Evaluation of `ex6Fun` at `0`. -/
@[simp]
theorem ex6Fun_zero : ex6Fun 0 = 0 := by simp [ex6Fun_def]

/-- Evaluation of `ex6Fun` for `x ≠ 0`. -/
@[simp]
theorem ex6Fun_ne_zero {x : ℝ} (hx : x ≠ 0) : ex6Fun x = x ^ 2 * Real.sin (1 / x) := by
  simp [ex6Fun_def, hx]

private lemma abs_ex6Fun_le_sq (x : ℝ) : |ex6Fun x| ≤ x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ex6Fun_ne_zero hx, abs_mul, abs_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

private lemma ex6Fun_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ex6Fun (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t)) (Real.cos (1 / x) * -(x ^ 2)⁻¹) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hmul := (hasDerivAt_pow 2 x).mul hsin
  refine (hmul.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    push_cast
    field_simp [hx2]
    ring
  · filter_upwards [eventually_ne_nhds hx] with y hy
    exact ex6Fun_ne_zero hy

/-- Exact infimum slope `-α = inf_{t > 0} t * sin (1 / t)` governing `f_6^r(0; h)` for `h ≥ 0`.
-/
noncomputable def ex6NegAlpha : ℝ :=
  sInf (Set.range (fun t : {t : ℝ // 0 < t} ↦ t.1 * Real.sin (1 / t.1)))

/-- Definitional unfolding of `Papers.arxiv_2209_02118.ex6NegAlpha`. -/
theorem ex6NegAlpha_def :
    ex6NegAlpha = sInf (Set.range (fun t : {t : ℝ // 0 < t} ↦ t.1 * Real.sin (1 / t.1))) := rfl

private lemma neg_le_mul_sin_one_div {t : ℝ} (ht : 0 ≤ t) : -t ≤ t * Real.sin (1 / t) := by
  have h1 : |t * Real.sin (1 / t)| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]; exact mul_le_of_le_one_right ht (Real.abs_sin_le_one _)
  linarith [(abs_le.mp h1).1]

private lemma mul_sin_one_div_nonneg {t : ℝ} (ht : 1 / π < t) :
    0 ≤ t * Real.sin (1 / t) := by
  have ht_pos : 0 < t := (by positivity : (0 : ℝ) < 1 / π).trans ht
  have hinv_lt : 1 / t < π := (div_lt_iff₀ ht_pos).mpr
    (by have h1 := (div_lt_iff₀ Real.pi_pos).mp ht; linarith)
  exact mul_nonneg ht_pos.le (Real.sin_pos_of_pos_of_lt_pi (div_pos one_pos ht_pos) hinv_lt).le

private lemma ex6_ratio_ge_neg_half (t : {t : ℝ // 0 < t}) :
    -1 / 2 ≤ t.1 * Real.sin (1 / t.1) := by
  by_cases htl : t.1 ≤ 1 / 2
  · linarith [neg_le_mul_sin_one_div t.2.le]
  · have ht_pi : 1 / π < t.1 :=
      (one_div_lt_one_div_of_lt two_pos (by linarith [Real.pi_gt_three])).trans (not_le.mp htl)
    linarith [mul_sin_one_div_nonneg ht_pi]

private lemma ex6_ratio_bddBelow :
    BddBelow (Set.range (fun t : {t : ℝ // 0 < t} ↦ t.1 * Real.sin (1 / t.1))) := by
  refine ⟨-1 / 2, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ex6_ratio_ge_neg_half t

/-- Strict bounds `-1 < ex6NegAlpha < -1 / 9 < 0`. -/
theorem ex6NegAlpha_bounds : -1 < ex6NegAlpha ∧ ex6NegAlpha < -1 / 9 ∧ ex6NegAlpha < 0 := by
  have hge : -1 / 2 ≤ ex6NegAlpha := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact ex6_ratio_ge_neg_half t
  let t₀ : {t : ℝ // 0 < t} := ⟨2 / (3 * π), by positivity⟩
  have ht₀_val : t₀.1 * Real.sin (1 / t₀.1) = -(2 / (3 * π)) := by
    have hinv : 1 / t₀.1 = 3 * π / 2 := by dsimp [t₀]; field_simp [Real.pi_pos.ne']
    rw [hinv, sin_three_pi_div_two]
    dsimp [t₀]; ring
  have hle : ex6NegAlpha ≤ -(2 / (3 * π)) := by
    rw [← ht₀_val, ex6NegAlpha_def]
    exact csInf_le ex6_ratio_bddBelow ⟨t₀, rfl⟩
  have h23 : -(2 / (3 * π)) < -1 / 9 := by
    have hlt := Real.pi_lt_d2
    rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact ⟨by linarith, hle.trans_lt h23, by linarith⟩

/-- The infimum `ex6NegAlpha` is attained by `x ↦ x * sin (1 / x)` at a point
`x₀ ∈ (0.2, 0.3)` (`Ioo (1 / 5) (3 / 10)`). -/
theorem ex6NegAlpha_exists_min_Ioo :
    ∃ x₀ ∈ Ioo ((1 / 5 : ℝ)) (3 / 10), ex6NegAlpha = x₀ * Real.sin (1 / x₀) := by
  let a : ℝ := 1 / (2 * π)
  let b : ℝ := 1 / π
  have ha : 0 < a := by positivity
  have hab : a ≤ b := one_div_le_one_div_of_le Real.pi_pos (by linarith [Real.pi_pos])
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.sin (1 / x)) (Icc a b) := fun x hx ↦
    (by fun_prop (disch := exact (ha.trans_le hx.1).ne') :
      ContinuousAt (fun t : ℝ ↦ t * Real.sin (1 / t)) x).continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  have hx₀_pos : 0 < x₀ := ha.trans_le hx₀_mem.1
  have ht₀_mem : 2 / (3 * π) ∈ Icc a b := ⟨by
    dsimp only [a]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos],
    by dsimp only [b]; rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; linarith [Real.pi_pos]⟩
  have ht₀_val : (2 / (3 * π)) * Real.sin (1 / (2 / (3 * π))) = -(2 / (3 * π)) := by
    rw [show 1 / (2 / (3 * π)) = 3 * π / 2 by field_simp [Real.pi_pos.ne'],
      sin_three_pi_div_two]; ring
  have hx₀_le_t₀ : x₀ * Real.sin (1 / x₀) ≤ -(2 / (3 * π)) :=
    (hx₀_min ht₀_mem).trans_eq ht₀_val
  have hmin_eq : ex6NegAlpha = x₀ * Real.sin (1 / x₀) := by
    refine le_antisymm
      (by rw [ex6NegAlpha_def]; exact csInf_le ex6_ratio_bddBelow ⟨⟨x₀, hx₀_pos⟩, rfl⟩)
      (by rw [ex6NegAlpha_def]; refine le_csInf (Set.range_nonempty _) ?_
          rintro _ ⟨⟨t, ht⟩, rfl⟩
          rcases lt_or_ge t a with hta | hat
          · have hlt_comp : -(2 / (3 * π)) < -(1 / (2 * π)) := by
              rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
              linarith [Real.pi_pos]
            linarith [neg_le_mul_sin_one_div ht.le]
          · rcases le_or_gt t b with htb | hbt
            · exact hx₀_min ⟨hat, htb⟩
            · have hneg_t₀ : -(2 / (3 * π)) < 0 := neg_neg_of_pos (by positivity)
              linarith [mul_sin_one_div_nonneg hbt])
  have hx₀_gt : 1 / 5 < x₀ := by
    by_contra hnot; push Not at hnot
    have hlt_5 : -(2 / (3 * π)) < -(1 / 5 : ℝ) := by
      rw [neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith [Real.pi_lt_d2]
    linarith [neg_le_mul_sin_one_div hx₀_pos.le]
  have hx₀_lt : x₀ < 3 / 10 := by
    by_contra hnot; push Not at hnot
    have hinv_le : 1 / x₀ ≤ 10 / 3 := (div_le_iff₀ hx₀_pos).mpr (by linarith)
    have hinv_ge : π ≤ 1 / x₀ := (le_div_iff₀ hx₀_pos).mpr
      (by have h1 := (le_div_iff₀ Real.pi_pos).mp hx₀_mem.2; linarith)
    have hsin_eq : Real.sin (1 / x₀) = -Real.sin (1 / x₀ - π) := by rw [Real.sin_sub_pi, neg_neg]
    have hsin_bound : -(10 / 3 - π) ≤ Real.sin (1 / x₀) := by
      rw [hsin_eq, neg_le_neg_iff]
      exact (Real.sin_le (sub_nonneg.mpr hinv_ge)).trans (by linarith)
    have h13 : -(1 / 3 : ℝ) < Real.sin (1 / x₀) := by linarith [Real.pi_gt_three]
    have hx₀_lt_third : x₀ < 1 / 3 :=
      hx₀_mem.2.trans_lt (one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three)
    have hfin : -(1 / 9 : ℝ) < x₀ * Real.sin (1 / x₀) := by nlinarith
    linarith [hmin_eq ▸ ex6NegAlpha_bounds.2.1]
  exact ⟨x₀, ⟨hx₀_gt, hx₀_lt⟩, hmin_eq⟩

/-- At `0`, `ex6Fun` has directional derivative `0` and Rockafellar subderivative `0` in every
direction `h : ℝ`. -/
theorem hasDirDerivAt_ex6Fun_zero (h : ℝ) : HasDirDerivAt ex6Fun 0 0 h :=
  (dir_and_subderiv_zero_of_abs_le_sq ex6Fun_zero abs_ex6Fun_le_sq h).1

/-- At `0`, `rockafellarSubderiv (fun z ↦ (ex6Fun z : EReal)) 0 h = 0` for every `h : ℝ`. -/
theorem rockafellarSubderiv_ex6Fun_zero (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex6Fun z : EReal)) 0 h = 0 :=
  (dir_and_subderiv_zero_of_abs_le_sq ex6Fun_zero abs_ex6Fun_le_sq h).2

/-- Exact Clarke directional derivative of `ex6Fun` at `0`: `f_6^\circ(0; h) = |h|`. -/
theorem clarkeDirDeriv_ex6Fun_zero (h : ℝ) :
    clarkeDirDeriv ex6Fun 0 h = ((|h| : ℝ) : EReal) := by
  have hupper : clarkeDirDeriv ex6Fun 0 h ≤ ((|h| : ℝ) : EReal) := by
    refine clarkeDirDeriv_zero_le_one_of_sq ex6Fun_zero abs_ex6Fun_le_sq
      (fun _ hx ↦ ex6Fun_hasDerivAt hx) (fun x _ ↦ ?_) h
    have htri := abs_sub_le (2 * x * Real.sin (1 / x)) 0 (Real.cos (1 / x))
    have h1 : |2 * x * Real.sin (1 / x)| ≤ 2 * |x| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    rw [sub_zero, zero_sub, abs_neg] at htri
    linarith [Real.abs_cos_le_one (1 / x)]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · refine le_antisymm hupper ?_
    let θ₀ : ℝ := if 0 < h then π else 0
    let M : ℕ → ℝ := fun n ↦ 2 * π * ((n : ℝ) + 1) + θ₀
    have hM_pos : ∀ n, 0 < M n := fun n ↦ by
      have hθ₀ : 0 ≤ θ₀ := by dsimp [θ₀]; split_ifs <;> positivity
      positivity
    refine clarkeDirDeriv_zero_ge_of_rec_mvt hh M hM_pos
      (tendsto_mul_add_atTop (by positivity : (0 : ℝ) < 2 * π) θ₀)
      (fun x hx ↦ ex6Fun_hasDerivAt hx.ne') fun c hc ↦ ?_
    let δ : ℕ → ℝ := fun n ↦ 1 / c n - M n
    obtain ⟨hδ_lim, hc_lim⟩ := tendsto_rec_delta_c
      (tendsto_mul_add_atTop (by positivity : (0 : ℝ) < 2 * π) θ₀) hc
    have hcos : ∀ n, Real.cos (1 / c n) =
        if 0 < h then -(Real.cos (δ n)) else Real.cos (δ n) := fun n ↦ by
      have harg : 1 / c n = θ₀ + δ n + (n + 1 : ℕ) * (2 * π) := by
        dsimp only [δ, M]; push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      by_cases hh_pos : 0 < h
      · simp only [θ₀, hh_pos, ↓reduceIte, add_comm π _, Real.cos_add_pi]
      · simp only [θ₀, hh_pos, ↓reduceIte, zero_add]
    have hsin_bd : Tendsto (fun n ↦ 2 * c n * Real.sin (1 / c n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hc_lim.norm.const_mul 2))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    exact (tendsto_mul_sub_cos_if hh hsin_bd hδ_lim).congr fun n ↦ by rw [hcos n]

/-- Upper semicontinuity of `x ↦ dirDeriv ex6Fun x 1` fails at `0`: the value jumps from `0`
at `0` to `1` along `1 / (2π(n + 1) + π)`. -/
theorem not_upperSemicontinuousAt_dirDeriv_ex6Fun_zero :
    ¬ UpperSemicontinuousAt (fun x : ℝ ↦ dirDeriv ex6Fun x 1) 0 := by
  refine not_upperSemicontinuousAt_dirDeriv_zero_one (hasDirDerivAt_ex6Fun_zero 1) fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let x : ℝ := 1 / (2 * π * ((N : ℝ) + 1) + π)
  have hx_pos : 0 < x := by positivity
  refine ⟨x, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (one_div_lt hδ (by positivity)).mp (hN.trans (by nlinarith [Real.pi_gt_three]))
  · have hd := hasDirDerivAt_of_hasFDerivAt (ex6Fun_hasDerivAt hx_pos.ne').hasFDerivAt 1
    rw [hd.dirDeriv_eq, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
      show 1 / x = 2 * π * ((N : ℝ) + 1) + π by dsimp [x]; rw [one_div_one_div],
      sin_two_pi_succ_add, cos_two_pi_succ_add, Real.sin_pi, Real.cos_pi]
    ring_nf; exact le_rfl

/-- Global directional-derivative domination fails for `ex6Fun` at `0`: at `x = 2 / (3π)`,
`ex6Fun x - ex6Fun 0 = -(2 / (3π))^2 < 0 = dirDeriv ex6Fun 0 (x - 0)`. -/
theorem not_forall_dirDeriv_le_sub_ex6Fun_zero :
    ¬ (∀ x : ℝ, dirDeriv ex6Fun 0 (x - 0) ≤ ex6Fun x - ex6Fun 0) := by
  intro hall
  let x : ℝ := 2 / (3 * π)
  have hx_ne : x ≠ 0 := by positivity
  have hle := hall x
  rw [sub_zero, (hasDirDerivAt_ex6Fun_zero x).dirDeriv_eq, ex6Fun_zero, sub_zero,
    ex6Fun_ne_zero hx_ne, show 1 / x = 3 * π / 2 by dsimp [x]; field_simp [Real.pi_pos.ne'],
    sin_three_pi_div_two, mul_neg_one] at hle
  have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
  linarith

private lemma continuous_ex6Fun : Continuous ex6Fun := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, ex6Fun_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.mpr hε)] with v hv
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
    rw [Real.dist_eq, sub_zero]
    refine (abs_ex6Fun_le_sq v).trans_lt ?_
    rw [← sq_abs]
    have hlt := pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hε.le] at hlt
  · exact (by fun_prop (disch := exact hx) :
        ContinuousAt (fun t ↦ t ^ 2 * Real.sin (1 / t)) x).congr
      ((eventually_ne_nhds hx).mono fun _ hy ↦ (ex6Fun_ne_zero hy).symm)

/-- Exact formula for `radialEpideriv (fun z ↦ (ex6Fun z : EReal)) 0 h`: `h` for `h < 0` and
`ex6NegAlpha * h` for `0 ≤ h`. -/
theorem radialEpideriv_ex6Fun_zero (h : ℝ) :
    radialEpideriv (fun z ↦ (ex6Fun z : EReal)) 0 h =
      (if h < 0 then (h : EReal) else ((ex6NegAlpha * h : ℝ) : EReal)) := by
  have hlip : ∀ x : ℝ, ex6Fun x - ex6Fun 0 ≥ -1 * |x - 0| := fun x ↦ by
    rw [ex6Fun_zero, sub_zero, sub_zero, neg_one_mul]
    by_cases hx1 : |x| ≤ 1
    · have hsq : x ^ 2 ≤ |x| := by rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg x) hx1
      linarith [(abs_le.mp (abs_ex6Fun_le_sq x)).1]
    · have hx_ne : x ≠ 0 := fun hz ↦ by simp [hz] at hx1
      have h1 : |x * Real.sin (1 / x)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg x)).trans_eq
          (by rw [← abs_mul, mul_one_div_cancel hx_ne, abs_one])
      have h2 : |ex6Fun x| ≤ |x| := by
        rw [ex6Fun_ne_zero hx_ne,
          show x ^ 2 * Real.sin (1 / x) = x * (x * Real.sin (1 / x)) by ring, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x) h1
      linarith [(abs_le.mp h2).1]
  have hrad : IsRadiallyEpidifferentiableAt (fun z ↦ (ex6Fun z : EReal)) 0 :=
    isRadiallyEpidifferentiableAt_of_isLowerLipschitzAt
      (IsLowerLipschitzAt.coe_iff.mpr ⟨1, zero_lt_one, fun x ↦ by
        have hx := hlip x; rw [Real.norm_eq_abs]; linarith⟩)
  rw [radialEpideriv_eq_iInf_liminf_of_real hrad h]
  have hterm : ∀ t : {t : ℝ // 0 < t},
      Filter.liminf (fun u ↦ (((ex6Fun (0 + t.1 • u) - ex6Fun 0) / t.1 : ℝ) : EReal)) (𝓝 h) =
        (((ex6Fun (t.1 * h) / t.1 : ℝ) : EReal)) := fun ⟨t, ht⟩ ↦ by
    have hcont : Continuous (fun u : ℝ ↦ (((ex6Fun (t * u) / t : ℝ) : EReal))) :=
      continuous_coe_real_ereal.comp
        ((continuous_ex6Fun.comp (continuous_const.mul continuous_id)).div_const t)
    simpa [ex6Fun_zero, smul_eq_mul] using (hcont.tendsto h).liminf_eq
  simp_rw [hterm]
  split_ifs with hh
  · refine le_antisymm ?_ ?_
    · rw [← EReal.le_of_forall_lt_iff_le]
      intro r hr
      rw [EReal.coe_lt_coe_iff] at hr
      have hinv_t : Tendsto (fun t : ℝ ↦ 1 / (t * h)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [zero_mul] using (tendsto_inv_atTop_zero.mul_const h⁻¹).congr
            fun t ↦ mul_comm _ _
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
          exact div_ne_zero one_ne_zero (mul_ne_zero ht.ne' hh.ne)
      have hsin_lim : Tendsto (fun t : ℝ ↦ h * (Real.sin (1 / (t * h)) / (1 / (t * h))))
          atTop (𝓝 h) := by
        simpa [mul_one] using tendsto_const_nhds.mul (Real.tendsto_sin_div_nhdsNE_zero.comp hinv_t)
      have hev_lt : ∀ᶠ t : ℝ in atTop, 0 < t ∧ ex6Fun (t * h) / t < r := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hsin_lim.eventually (gt_mem_nhds hr)]
          with t (ht : 0 < t) hlt
        have heq : ex6Fun (t * h) / t = h * (Real.sin (1 / (t * h)) / (1 / (t * h))) := by
          rw [ex6Fun_ne_zero (mul_ne_zero ht.ne' hh.ne)]; field_simp [ht.ne', hh.ne]
        exact ⟨ht, heq ▸ hlt⟩
      obtain ⟨t, ht_pos, ht_lt⟩ := hev_lt.exists
      exact (iInf_le (fun s : {s : ℝ // 0 < s} ↦ (((ex6Fun (s.1 * h) / s.1 : ℝ) : EReal)))
        ⟨t, ht_pos⟩).trans (EReal.coe_le_coe_iff.mpr ht_lt.le)
    · refine le_iInf fun ⟨t, ht⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hth : t * h < 0 := mul_neg_of_pos_of_neg ht hh
      rw [ex6Fun_ne_zero hth.ne]
      have hu : 0 ≤ -(1 / (t * h)) :=
        neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one hth.le)
      have hsin_ge : 1 / (t * h) ≤ Real.sin (1 / (t * h)) := by
        have h1 := Real.sin_le hu; rw [Real.sin_neg] at h1; linarith
      have hval : (t * h) ^ 2 * Real.sin (1 / (t * h)) ≥ t * h :=
        (mul_le_mul_of_nonneg_left hsin_ge (sq_nonneg _)).trans_eq' (by field_simp [hth.ne])
      exact (le_div_iff₀ ht).mpr (by linarith)
  · rcases eq_or_lt_of_le (not_lt.mp hh) with rfl | hh_pos
    · simp [ex6Fun_zero]
    · refine le_antisymm ?_ ?_
      · rw [← EReal.le_of_forall_lt_iff_le]
        intro r hr
        rw [EReal.coe_lt_coe_iff] at hr
        obtain ⟨_, ⟨⟨s, hs⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
          ((lt_div_iff₀ hh_pos).mpr hr)
        refine le_trans (iInf_le (fun t : {t : ℝ // 0 < t} ↦
          (((ex6Fun (t.1 * h) / t.1 : ℝ) : EReal))) ⟨s / h, div_pos hs hh_pos⟩)
          (EReal.coe_le_coe_iff.mpr ?_)
        have harg : s / h * h = s := div_mul_cancel₀ s hh_pos.ne'
        rw [harg, ex6Fun_ne_zero hs.ne',
          show s ^ 2 * Real.sin (1 / s) / (s / h) = s * Real.sin (1 / s) * h by
            field_simp [hs.ne', hh_pos.ne']]
        exact (mul_lt_mul_of_pos_right (by simpa using hlt : s * Real.sin (1 / s) < r / h)
          hh_pos).le.trans_eq (div_mul_cancel₀ r hh_pos.ne')
      · refine le_iInf fun ⟨t, ht⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
        have hth : 0 < t * h := mul_pos ht hh_pos
        rw [ex6Fun_ne_zero hth.ne']
        have hq : (t * h) ^ 2 * Real.sin (1 / (t * h)) / t =
            (t * h * Real.sin (1 / (t * h))) * h := by
          field_simp [ht.ne']
        rw [hq]
        refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
        rw [ex6NegAlpha_def]
        exact csInf_le ex6_ratio_bddBelow ⟨⟨t * h, hth⟩, rfl⟩

/-- Refutation of the quadratic slope formula `x₀^2 * sin (1 / x₀)` for `ex6Fun`: for every
`x₀ ∈ (0.2, 0.3)`, `ex6NegAlpha < -1 / 9 < -(0.3)^2 ≤ x₀^2 * sin (1 / x₀)`, so
`radialEpideriv ... 0 1 = ex6NegAlpha ≠ x₀^2 * sin (1 / x₀)`. -/
theorem disproof_ex6Fun_sq_formula {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo ((1 / 5 : ℝ)) (3 / 10)) :
    ex6NegAlpha < x₀ ^ 2 * Real.sin (1 / x₀) ∧
      radialEpideriv (fun z ↦ (ex6Fun z : EReal)) 0 1 ≠
        ((x₀ ^ 2 * Real.sin (1 / x₀) : ℝ) : EReal) := by
  have h1 : -(3 / 10 : ℝ) ^ 2 ≤ x₀ ^ 2 * Real.sin (1 / x₀) := by
    have hx_pos : 0 < x₀ := (by norm_num : (0 : ℝ) < 1 / 5).trans hx₀.1
    have hsq : x₀ ^ 2 < (3 / 10 : ℝ) ^ 2 := by nlinarith [hx₀.2]
    have hsin : -1 ≤ Real.sin (1 / x₀) := Real.neg_one_le_sin _
    nlinarith [sq_nonneg x₀]
  have hlt : ex6NegAlpha < x₀ ^ 2 * Real.sin (1 / x₀) :=
    ex6NegAlpha_bounds.2.1.trans_le (by norm_num at h1 ⊢; linarith)
  refine ⟨hlt, ?_⟩
  rw [radialEpideriv_ex6Fun_zero 1, ite_eq_right (not_lt.mpr zero_le_one), mul_one,
    ne_eq, EReal.coe_eq_coe_iff]
  exact hlt.ne

end Example6

/-! ### Example 7: `x ↦ x^2 * sin^2 (1 / x)` -/

section Example7

/-- Function `ex7Fun x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x) ^ 2`. -/
noncomputable def ex7Fun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2209_02118.ex7Fun`. -/
theorem ex7Fun_def (x : ℝ) :
    ex7Fun x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x) ^ 2 := rfl

/-- Evaluation of `ex7Fun` at `0`. -/
@[simp]
theorem ex7Fun_zero : ex7Fun 0 = 0 := by simp [ex7Fun_def]

/-- Evaluation of `ex7Fun` for `x ≠ 0`. -/
@[simp]
theorem ex7Fun_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ex7Fun x = x ^ 2 * Real.sin (1 / x) ^ 2 := by
  simp [ex7Fun_def, hx]

private lemma abs_ex7Fun_le_sq (x : ℝ) : |ex7Fun x| ≤ x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ex7Fun_ne_zero hx, abs_mul, abs_pow, abs_pow, sq_abs]
    have hsin2 : |Real.sin (1 / x)| ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_le_one (1 / x), sq_abs (Real.sin (1 / x))]
    exact mul_le_of_le_one_right (sq_nonneg x) hsin2

private lemma ex7Fun_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ex7Fun (2 * x * Real.sin (1 / x) ^ 2 - Real.sin (2 / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t)) (Real.cos (1 / x) * -(x ^ 2)⁻¹) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t) ^ 2)
      (2 * Real.sin (1 / x) ^ 1 * (Real.cos (1 / x) * -(x ^ 2)⁻¹)) x := hsin.pow 2
  have hmul := (hasDerivAt_pow 2 x).mul hsin2
  refine (hmul.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have h2 : Real.sin (2 / x) = 2 * Real.sin (1 / x) * Real.cos (1 / x) := by
      rw [show 2 / x = 2 * (1 / x) by ring, Real.sin_two_mul]
    rw [h2]; push_cast; field_simp [hx2]; ring
  · filter_upwards [eventually_ne_nhds hx] with y hy
    exact ex7Fun_ne_zero hy

/-- At `0`, `ex7Fun` has directional derivative `0` in every direction `h : ℝ`. -/
theorem hasDirDerivAt_ex7Fun_zero (h : ℝ) : HasDirDerivAt ex7Fun 0 0 h :=
  (dir_and_subderiv_zero_of_abs_le_sq ex7Fun_zero abs_ex7Fun_le_sq h).1

/-- At `0`, `rockafellarSubderiv (fun z ↦ (ex7Fun z : EReal)) 0 h = 0` for every `h : ℝ`. -/
theorem rockafellarSubderiv_ex7Fun_zero (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex7Fun z : EReal)) 0 h = 0 :=
  (dir_and_subderiv_zero_of_abs_le_sq ex7Fun_zero abs_ex7Fun_le_sq h).2

private lemma ex7Fun_rad_iff :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex7Fun z : EReal)) 0 ∧
      ∀ h : ℝ,
        radialEpideriv (fun z ↦ (ex7Fun z : EReal)) 0 (h - 0) =
          rockafellarSubderiv (fun z ↦ (ex7Fun z : EReal)) 0 (h - 0) ∧
        rockafellarSubderiv (fun z ↦ (ex7Fun z : EReal)) 0 (h - 0) =
          ((dirDeriv ex7Fun 0 (h - 0) : ℝ) : EReal) := by
  refine (radialEpideriv_eq_dirDeriv_iff_real
    (fun h ↦ ⟨0, hasDirDerivAt_ex7Fun_zero h⟩)).mpr fun x ↦ ?_
  rw [sub_zero, (hasDirDerivAt_ex7Fun_zero x).dirDeriv_eq, ex7Fun_zero, sub_zero]
  by_cases hx : x = 0
  · simp [hx]
  · rw [ex7Fun_ne_zero hx]; positivity

/-- `ex7Fun` is radially epidifferentiable at `0`. -/
theorem isRadiallyEpidifferentiableAt_ex7Fun_zero :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex7Fun z : EReal)) 0 :=
  ex7Fun_rad_iff.1

/-- Exact equality `f_7^r(0; h) = df_7(0; h) = f_7'(0; h) = 0` for all `h : ℝ`. -/
theorem radialEpideriv_ex7Fun_zero (h : ℝ) :
    radialEpideriv (fun z ↦ (ex7Fun z : EReal)) 0 h = 0 ∧
      rockafellarSubderiv (fun z ↦ (ex7Fun z : EReal)) 0 h = 0 ∧
      (dirDeriv ex7Fun 0 h : EReal) = 0 := by
  have hx := ex7Fun_rad_iff.2 h
  rw [sub_zero] at hx
  have hdir0 : (dirDeriv ex7Fun 0 h : EReal) = 0 := by
    rw [(hasDirDerivAt_ex7Fun_zero h).dirDeriv_eq, EReal.coe_zero]
  exact ⟨hx.1.trans (hx.2.trans hdir0), hx.2.trans hdir0, hdir0⟩

/-- Upper semicontinuity of `x ↦ dirDeriv ex7Fun x 1` fails at `0`: the value jumps from `0`
at `0` to `≥ 1` along `1 / (π(n + 1) + 3π / 4)`. -/
theorem not_upperSemicontinuousAt_dirDeriv_ex7Fun_zero :
    ¬ UpperSemicontinuousAt (fun x : ℝ ↦ dirDeriv ex7Fun x 1) 0 := by
  refine not_upperSemicontinuousAt_dirDeriv_zero_one (hasDirDerivAt_ex7Fun_zero 1) fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let x : ℝ := 1 / (π * ((N : ℝ) + 1) + 3 * π / 4)
  have hx_pos : 0 < x := by positivity
  refine ⟨x, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (one_div_lt hδ (by positivity)).mp (hN.trans (by nlinarith [Real.pi_gt_three]))
  · have hd := hasDirDerivAt_of_hasFDerivAt (ex7Fun_hasDerivAt hx_pos.ne').hasFDerivAt 1
    rw [hd.dirDeriv_eq, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    have h2x : 2 / x = 3 * π / 2 + ((N + 1 : ℕ) : ℝ) * (2 * π) := by
      dsimp only [x]; rw [div_eq_mul_inv, one_div, inv_inv]; push_cast; ring
    rw [h2x, Real.sin_add_nat_mul_two_pi, sin_three_pi_div_two]
    nlinarith [sq_nonneg (Real.sin (1 / x)), hx_pos]

private lemma ex7Fun_deriv_abs_le (x : ℝ) :
    |2 * x * Real.sin (1 / x) ^ 2 - Real.sin (2 / x)| ≤ 2 * |x| + 1 := by
  have h1 : |2 * x * Real.sin (1 / x) ^ 2| ≤ 2 * |x| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
    have hsq1 : |Real.sin (1 / x)| ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_le_one (1 / x), sq_abs (Real.sin (1 / x))]
    exact mul_le_of_le_one_right (by positivity) hsq1
  have htri := abs_sub_le (2 * x * Real.sin (1 / x) ^ 2) 0 (Real.sin (2 / x))
  rw [sub_zero, zero_sub, abs_neg] at htri
  linarith [Real.abs_sin_le_one (2 / x)]

/-- `ex7Fun` is locally Lipschitz at `0` (hence Clarke directionally differentiable there). -/
theorem isLocallyLipschitzAt_ex7Fun_zero : IsLocallyLipschitzAt ex7Fun 0 := by
  refine ⟨3, by norm_num, Metric.ball (0 : ℝ) 1, Metric.ball_mem_nhds 0 zero_lt_one, ?_⟩
  refine abs_sub_le_of_hasDerivAt_ne_zero
    (f' := fun x : ℝ ↦ 2 * x * Real.sin (1 / x) ^ 2 - Real.sin (2 / x))
    ex7Fun_zero (fun x hx hne ↦ ⟨ex7Fun_hasDerivAt hne, ?_⟩) (fun x hx ↦ ?_)
  · have hx_lt : |x| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    linarith [ex7Fun_deriv_abs_le x]
  · have hx_lt : |x| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hsq : x ^ 2 ≤ 3 * |x| := by rw [← sq_abs, sq]; nlinarith [abs_nonneg x]
    exact (abs_ex7Fun_le_sq x).trans hsq

/-- Exact Clarke directional derivative of `ex7Fun` at `0`: `f_7^\circ(0; h) = |h|` (and not
undefined / infinite). -/
theorem clarkeDirDeriv_ex7Fun_zero (h : ℝ) :
    clarkeDirDeriv ex7Fun 0 h = ((|h| : ℝ) : EReal) := by
  have hupper : clarkeDirDeriv ex7Fun 0 h ≤ ((|h| : ℝ) : EReal) :=
    clarkeDirDeriv_zero_le_one_of_sq ex7Fun_zero abs_ex7Fun_le_sq
      (fun _ hx ↦ ex7Fun_hasDerivAt hx) (fun x _ ↦ ex7Fun_deriv_abs_le x) h
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · refine le_antisymm hupper ?_
    let θ₀ : ℝ := if 0 < h then 3 * π / 4 else π / 4
    let M : ℕ → ℝ := fun n ↦ π * ((n : ℝ) + 1) + θ₀
    have hM_pos : ∀ n, 0 < M n := fun n ↦ by
      have hθ₀ : 0 ≤ θ₀ := by dsimp [θ₀]; split_ifs <;> positivity
      positivity
    refine clarkeDirDeriv_zero_ge_of_rec_mvt hh M hM_pos (tendsto_mul_add_atTop Real.pi_pos θ₀)
      (fun x hx ↦ ex7Fun_hasDerivAt hx.ne') fun c hc ↦ ?_
    let δ : ℕ → ℝ := fun n ↦ 1 / c n - M n
    obtain ⟨hδ_lim, hc_lim⟩ := tendsto_rec_delta_c (tendsto_mul_add_atTop Real.pi_pos θ₀) hc
    have hsin_eq : ∀ n, Real.sin (2 / c n) =
        if 0 < h then -(Real.cos (2 * δ n)) else Real.cos (2 * δ n) := fun n ↦ by
      have harg : 2 / c n = 2 * θ₀ + 2 * δ n + (n + 1 : ℕ) * (2 * π) := by
        dsimp only [δ, M]; push_cast; ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
      by_cases hh_pos : 0 < h
      · simp only [θ₀, hh_pos, ↓reduceIte]
        rw [show 2 * (3 * π / 4) + 2 * δ n = 2 * δ n + 3 * π / 2 by ring,
          show 2 * δ n + 3 * π / 2 = (2 * δ n + π / 2) + π by ring, Real.sin_add_pi,
          Real.sin_add_pi_div_two]
      · simp only [θ₀, hh_pos, ↓reduceIte]
        rw [show 2 * (π / 4) + 2 * δ n = 2 * δ n + π / 2 by ring, Real.sin_add_pi_div_two]
    have hsin_bd : Tendsto (fun n ↦ 2 * c n * Real.sin (1 / c n) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hc_lim.norm.const_mul 2))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      have hsq1 : |Real.sin (1 / c n)| ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_le_one (1 / c n), sq_abs (Real.sin (1 / c n))]
      exact mul_le_of_le_one_right (by positivity) hsq1
    have h2d : Tendsto (fun n ↦ 2 * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_lim.const_mul 2
    exact (tendsto_mul_sub_cos_if hh hsin_bd h2d).congr fun n ↦ by rw [hsin_eq n]

/-- `ex7Fun` is not Clarke regular at `0`: `f_7^\circ(0; 1) = 1 ≠ 0 = f_7'(0; 1)`. -/
theorem not_isClarkeRegularAt_ex7Fun_zero : ¬ IsClarkeRegularAt ex7Fun 0 := by
  intro hreg
  have hcl :=
    clarkeDirDeriv_eq_dirDeriv_of_isClarkeRegularAt hreg isLocallyLipschitzAt_ex7Fun_zero 1
  rw [clarkeDirDeriv_ex7Fun_zero 1, (hasDirDerivAt_ex7Fun_zero 1).dirDeriv_eq, abs_one,
    EReal.coe_one, EReal.coe_zero] at hcl
  exact one_ne_zero hcl

end Example7

end Papers.arxiv_2209_02118
