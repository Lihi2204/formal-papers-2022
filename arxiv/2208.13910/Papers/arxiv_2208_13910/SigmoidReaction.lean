module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13910.ReactionTerms
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sigmoid-Limited Phase Field Reaction Term and Exact Partial Derivatives

Formalization of the $C^1$ piecewise-cubic sigmoid limiter `Σ`, the sigmoid-limited Allen–Cahn
reaction term, physicality under arbitrary undercooling, and exact partial derivatives for Section 3
of Wodecki et al. (`PF-Adjoint1.tex`, `arXiv:2208.13910v1`):

- Differentiable sigmoid limiter `sigmoidLimiter ε₀ ε₁ p` and its
  continuous derivative `sigmoidLimiterDeriv ε₀ ε₁ p`.
- Global $C^1$ regularity (`contDiff_one_sigmoidLimiter`) and monotonicity on `ℝ`.
- Sigmoid-limited reaction term `sigmoidReaction β ξ y_mt ε₀ ε₁ y ytilde`, three-root
  physicality for arbitrary undercooling
  `y ≤ y_mt`, and exact partial derivatives in `y` and
  `ytilde`.
- Comparison with the paper's stated `ytilde`-coefficient in
  (`paperSigmoidReactionTildeNegDeriv_ne_exact`).

## Main declarations

* `Papers.arxiv_2208_13910.sigmoidLimiter`,
  `Papers.arxiv_2208_13910.sigmoidLimiterDeriv`: piecewise-cubic Hermite sigmoid limiter `Σ`
  and its explicit derivative `Σ'`.
* `Papers.arxiv_2208_13910.hasDerivAt_sigmoidLimiter`,
  `Papers.arxiv_2208_13910.contDiff_one_sigmoidLimiter`: global $C^1$ regularity of `Σ`.
* `Papers.arxiv_2208_13910.sigmoidReaction`: alternative reaction term.
* `Papers.arxiv_2208_13910.sigmoidReaction_three_roots_of_undercooling`: persistence of three
  roots `0 < r < 1` under arbitrary undercooling `y ≤ y_mt`.
* `Papers.arxiv_2208_13910.hasDerivAt_neg_sigmoidReaction_y`,
  `Papers.arxiv_2208_13910.sigmoidReactionTildeNegDeriv`,
  `Papers.arxiv_2208_13910.hasDerivAt_neg_sigmoidReaction_ytilde`: exact partial derivatives of
  `-sigmoidReaction`.
* `Papers.arxiv_2208_13910.paperSigmoidReactionTildeNegDeriv`,
  `Papers.arxiv_2208_13910.paperSigmoidReactionTildeNegDeriv_ne_exact`: explicit witness for
  the missing factors of `2` and `ξ` in .

## Source correspondence

* , :
  `Papers.arxiv_2208_13910.sigmoidReaction`, `Papers.arxiv_2208_13910.sigmoidLimiter`,
  `Papers.arxiv_2208_13910.sigmoidReaction_three_roots_of_undercooling`.
* , :
  `Papers.arxiv_2208_13910.hasDerivAt_neg_sigmoidReaction_y`,
  `Papers.arxiv_2208_13910.hasDerivAt_neg_sigmoidReaction_ytilde`,
  `Papers.arxiv_2208_13910.paperSigmoidReactionTildeNegDeriv_ne_exact`.

## Formalization Notes

In `PF-Adjoint1.tex` (Section 3, eq.  and the definition of
`h(ztilde, z)`), the coefficient of `q` omits a factor of `2` on the cubic derivative
(`-3 ztilde² + 3 ztilde - 1/2` instead of `-6 ztilde² + 6 ztilde - 1`) and omits the interface
thickness factor `ξ` inside `h(ztilde, z)`. See
`Papers.arxiv_2208_13910.sigmoidReactionTildeNegDeriv` and
`Papers.arxiv_2208_13910.paperSigmoidReactionTildeNegDeriv_ne_exact`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2208_13910

section SigmoidLimiter

/-- Differentiable piecewise-cubic sigmoid limiter `Σ(p; ε₀, ε₁)`:
`0` for `p ≤ ε₀`, `1` for `p ≥ ε₁`, and `3((p - ε₀)/(ε₁ - ε₀))² - 2((p - ε₀)/(ε₁ - ε₀))³` on
`(ε₀, ε₁)`. -/
def sigmoidLimiter (ε₀ ε₁ p : ℝ) : ℝ :=
  if p ≤ ε₀ then 0
  else if ε₁ ≤ p then 1
  else 3 * ((p - ε₀) / (ε₁ - ε₀)) ^ 2 - 2 * ((p - ε₀) / (ε₁ - ε₀)) ^ 3

lemma sigmoidLimiter_def (ε₀ ε₁ : ℝ) :
    sigmoidLimiter ε₀ ε₁ = fun p ↦
      if p ≤ ε₀ then 0
      else if ε₁ ≤ p then 1
      else 3 * ((p - ε₀) / (ε₁ - ε₀)) ^ 2 - 2 * ((p - ε₀) / (ε₁ - ε₀)) ^ 3 := by rfl

lemma sigmoidLimiter_of_le {ε₀ ε₁ p : ℝ} (hp : p ≤ ε₀) :
    sigmoidLimiter ε₀ ε₁ p = 0 := by
  simp [sigmoidLimiter, hp]

lemma sigmoidLimiter_of_ge {ε₀ ε₁ p : ℝ} (hε : ε₀ < ε₁) (hp : ε₁ ≤ p) :
    sigmoidLimiter ε₀ ε₁ p = 1 := by
  have hnot : ¬ p ≤ ε₀ := not_le.mpr (hε.trans_le hp)
  simp [sigmoidLimiter, hnot, hp]

lemma sigmoidLimiter_of_mem_Ioo {ε₀ ε₁ p : ℝ} (hp0 : ε₀ < p) (hp1 : p < ε₁) :
    sigmoidLimiter ε₀ ε₁ p =
      3 * (p - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2 - 2 * (p - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3 := by
  have h1 : ¬ p ≤ ε₀ := not_le.mpr hp0
  have h2 : ¬ ε₁ ≤ p := not_le.mpr hp1
  simp only [sigmoidLimiter, h1, ↓reduceIte, h2]
  have hne : ε₁ - ε₀ ≠ 0 := (sub_pos.mpr (hp0.trans hp1)).ne'
  field_simp [hne]

@[simp]
lemma sigmoidLimiter_left (ε₀ ε₁ : ℝ) : sigmoidLimiter ε₀ ε₁ ε₀ = 0 :=
  sigmoidLimiter_of_le le_rfl

@[simp]
lemma sigmoidLimiter_right {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) : sigmoidLimiter ε₀ ε₁ ε₁ = 1 :=
  sigmoidLimiter_of_ge hε le_rfl

/-- Values of `sigmoidLimiter ε₀ ε₁` lie in `[0, 1]` whenever `ε₀ < ε₁`. -/
theorem sigmoidLimiter_mem_Icc {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) (p : ℝ) :
    sigmoidLimiter ε₀ ε₁ p ∈ Icc 0 1 := by
  by_cases h0 : p ≤ ε₀
  · rw [sigmoidLimiter_of_le h0]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases h1 : ε₁ ≤ p
    · rw [sigmoidLimiter_of_ge hε h1]; exact ⟨zero_le_one, le_rfl⟩
    · have hp0 : ε₀ < p := not_le.mp h0
      have hp1 : p < ε₁ := not_le.mp h1
      rw [sigmoidLimiter_of_mem_Ioo hp0 hp1]
      set t := (p - ε₀) / (ε₁ - ε₀)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hp0) (sub_pos.mpr hε)
      have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hε)).mpr (sub_lt_sub_right hp1 ε₀)
      have hne : ε₁ - ε₀ ≠ 0 := (sub_pos.mpr hε).ne'
      have hpoly : 3 * (p - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2 - 2 * (p - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3 =
          t ^ 2 * (3 - 2 * t) := by
        simp only [t]
        field_simp [hne]
      rw [hpoly]
      constructor
      · nlinarith [sq_nonneg t]
      · have hdiff : 1 - t ^ 2 * (3 - 2 * t) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
        nlinarith [sq_nonneg (1 - t)]

/-- Explicit derivative `Σ'(p; ε₀, ε₁)` of the sigmoid limiter `sigmoidLimiter ε₀ ε₁`. -/
def sigmoidLimiterDeriv (ε₀ ε₁ p : ℝ) : ℝ :=
  if ε₀ < p ∧ p < ε₁ then 6 * (p - ε₀) * (ε₁ - p) / (ε₁ - ε₀) ^ 3 else 0

lemma sigmoidLimiterDeriv_def (ε₀ ε₁ : ℝ) :
    sigmoidLimiterDeriv ε₀ ε₁ = fun p ↦
      if ε₀ < p ∧ p < ε₁ then 6 * (p - ε₀) * (ε₁ - p) / (ε₁ - ε₀) ^ 3 else 0 := by rfl

lemma sigmoidLimiterDeriv_of_le {ε₀ ε₁ p : ℝ} (hp : p ≤ ε₀) :
    sigmoidLimiterDeriv ε₀ ε₁ p = 0 := by
  have hnot : ¬ (ε₀ < p ∧ p < ε₁) := fun h ↦ (not_le.mpr h.1) hp
  simp [sigmoidLimiterDeriv, hnot]

lemma sigmoidLimiterDeriv_of_ge {ε₀ ε₁ p : ℝ} (hp : ε₁ ≤ p) :
    sigmoidLimiterDeriv ε₀ ε₁ p = 0 := by
  have hnot : ¬ (ε₀ < p ∧ p < ε₁) := fun h ↦ (not_le.mpr h.2) hp
  simp [sigmoidLimiterDeriv, hnot]

lemma sigmoidLimiterDeriv_of_mem_Ioo {ε₀ ε₁ p : ℝ} (hp0 : ε₀ < p) (hp1 : p < ε₁) :
    sigmoidLimiterDeriv ε₀ ε₁ p = 6 * (p - ε₀) * (ε₁ - p) / (ε₁ - ε₀) ^ 3 := by
  simp [sigmoidLimiterDeriv, hp0, hp1]

lemma sigmoidLimiterDeriv_nonneg {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) (p : ℝ) :
    0 ≤ sigmoidLimiterDeriv ε₀ ε₁ p := by
  by_cases hp : ε₀ < p ∧ p < ε₁
  · rw [sigmoidLimiterDeriv_of_mem_Ioo hp.1 hp.2]
    have h1 : 0 < p - ε₀ := sub_pos.mpr hp.1
    have h2 : 0 < ε₁ - p := sub_pos.mpr hp.2
    have h3 : 0 < ε₁ - ε₀ := sub_pos.mpr hε
    positivity
  · simp [sigmoidLimiterDeriv, hp]

private lemma sigmoidCubic_eq_zero_at_left (ε₀ ε₁ : ℝ) :
    (3 * (ε₀ - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2 - 2 * (ε₀ - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3 : ℝ) = 0 := by
  ring

private lemma sigmoidCubic_eq_one_at_right {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) :
    (3 * (ε₁ - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2 - 2 * (ε₁ - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3 : ℝ) = 1 := by
  have hne : ε₁ - ε₀ ≠ 0 := (sub_pos.mpr hε).ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_sigmoidCubic {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) (p : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ 3 * (x - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2 - 2 * (x - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3)
      (6 * (p - ε₀) * (ε₁ - p) / (ε₁ - ε₀) ^ 3) p := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - ε₀) 1 p := (hasDerivAt_id' p).sub_const ε₀
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * (x - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2)
      ((3 * (2 * (p - ε₀) ^ 1 * 1)) / (ε₁ - ε₀) ^ 2) p :=
    (((hsub.pow 2).const_mul 3).div_const _)
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * (x - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3)
      ((2 * (3 * (p - ε₀) ^ 2 * 1)) / (ε₁ - ε₀) ^ 3) p :=
    (((hsub.pow 3).const_mul 2).div_const _)
  refine (h2.fun_sub h3).congr_deriv ?_
  have hne : ε₁ - ε₀ ≠ 0 := (sub_pos.mpr hε).ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hL : HasDerivWithinAt f f' (Iic x) x) (hR : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact hL.union hR

/-- `sigmoidLimiter ε₀ ε₁` is everywhere differentiable on `ℝ` whenever `ε₀ < ε₁`, with
continuous derivative `sigmoidLimiterDeriv ε₀ ε₁`. -/
theorem hasDerivAt_sigmoidLimiter {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) (p : ℝ) :
    HasDerivAt (sigmoidLimiter ε₀ ε₁) (sigmoidLimiterDeriv ε₀ ε₁ p) p := by
  let g : ℝ → ℝ := fun x ↦
    3 * (x - ε₀) ^ 2 / (ε₁ - ε₀) ^ 2 - 2 * (x - ε₀) ^ 3 / (ε₁ - ε₀) ^ 3
  have hg_left : HasDerivWithinAt g 0 (Ici ε₀) ε₀ := by
    simpa [sub_self] using (hasDerivAt_sigmoidCubic hε ε₀).hasDerivWithinAt
  have hg_right : HasDerivWithinAt g 0 (Iic ε₁) ε₁ := by
    simpa [sub_self] using (hasDerivAt_sigmoidCubic hε ε₁).hasDerivWithinAt
  rcases lt_trichotomy p ε₀ with hp_lt | hp_eq | hp_gt
  · rw [sigmoidLimiterDeriv_of_le hp_lt.le]
    have hev : sigmoidLimiter ε₀ ε₁ =ᶠ[nhds p] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hp_lt] with x hx
      exact sigmoidLimiter_of_le hx.le
    exact (hasDerivAt_const p 0).congr_of_eventuallyEq hev
  · rw [hp_eq, sigmoidLimiterDeriv_of_le le_rfl]
    have hL : HasDerivWithinAt (sigmoidLimiter ε₀ ε₁) 0 (Iic ε₀) ε₀ := by
      have hev : EqOn (sigmoidLimiter ε₀ ε₁) (fun _ ↦ 0) (Iic ε₀) := fun x hx ↦
        sigmoidLimiter_of_le hx
      exact (hasDerivWithinAt_const ε₀ _ 0).congr hev (sigmoidLimiter_of_le le_rfl)
    have hR : HasDerivWithinAt (sigmoidLimiter ε₀ ε₁) 0 (Ici ε₀) ε₀ := by
      have hev : ∀ᶠ x in nhdsWithin ε₀ (Ici ε₀), sigmoidLimiter ε₀ ε₁ x = g x := by
        filter_upwards [inter_mem_nhdsWithin (Ici ε₀) (Iio_mem_nhds hε)] with x hx
        rcases hx.1.eq_or_lt with rfl | hgt
        · dsimp only [g]; rw [sigmoidLimiter_left, sigmoidCubic_eq_zero_at_left]
        · exact sigmoidLimiter_of_mem_Ioo hgt hx.2
      exact hg_left.congr_of_eventuallyEq hev
        (by dsimp only [g]; rw [sigmoidLimiter_left, sigmoidCubic_eq_zero_at_left])
    exact hasDerivAt_of_Iic_Ici hL hR
  · rcases lt_trichotomy p ε₁ with hp_lt1 | hp_eq1 | hp_gt1
    · rw [sigmoidLimiterDeriv_of_mem_Ioo hp_gt hp_lt1]
      have hev : sigmoidLimiter ε₀ ε₁ =ᶠ[nhds p] g := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨hp_gt, hp_lt1⟩)] with x hx
        exact sigmoidLimiter_of_mem_Ioo hx.1 hx.2
      exact (hasDerivAt_sigmoidCubic hε p).congr_of_eventuallyEq hev
    · rw [hp_eq1, sigmoidLimiterDeriv_of_ge le_rfl]
      have hL : HasDerivWithinAt (sigmoidLimiter ε₀ ε₁) 0 (Iic ε₁) ε₁ := by
        have hev : ∀ᶠ x in nhdsWithin ε₁ (Iic ε₁), sigmoidLimiter ε₀ ε₁ x = g x := by
          filter_upwards [inter_mem_nhdsWithin (Iic ε₁) (Ioi_mem_nhds hε)] with x hx
          rcases hx.1.eq_or_lt with rfl | hlt
          · dsimp only [g]; rw [sigmoidLimiter_right hε, sigmoidCubic_eq_one_at_right hε]
          · exact sigmoidLimiter_of_mem_Ioo hx.2 hlt
        exact hg_right.congr_of_eventuallyEq hev
          (by dsimp only [g]; rw [sigmoidLimiter_right hε, sigmoidCubic_eq_one_at_right hε])
      have hR : HasDerivWithinAt (sigmoidLimiter ε₀ ε₁) 0 (Ici ε₁) ε₁ := by
        have hev : EqOn (sigmoidLimiter ε₀ ε₁) (fun _ ↦ 1) (Ici ε₁) := fun x hx ↦
          sigmoidLimiter_of_ge hε hx
        exact (hasDerivWithinAt_const ε₁ _ 1).congr hev (sigmoidLimiter_of_ge hε le_rfl)
      exact hasDerivAt_of_Iic_Ici hL hR
    · rw [sigmoidLimiterDeriv_of_ge hp_gt1.le]
      have hev : sigmoidLimiter ε₀ ε₁ =ᶠ[nhds p] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hp_gt1] with x hx
        exact sigmoidLimiter_of_ge hε hx.le
      exact (hasDerivAt_const p 1).congr_of_eventuallyEq hev

/-- Continuity of the derivative `sigmoidLimiterDeriv ε₀ ε₁`. -/
theorem continuous_sigmoidLimiterDeriv (ε₀ ε₁ : ℝ) :
    Continuous (sigmoidLimiterDeriv ε₀ ε₁) := by
  have heq : sigmoidLimiterDeriv ε₀ ε₁ =
      fun p ↦ 6 * max 0 (p - ε₀) * max 0 (ε₁ - p) / (ε₁ - ε₀) ^ 3 := by
    ext p
    by_cases hp : ε₀ < p ∧ p < ε₁
    · rw [sigmoidLimiterDeriv_of_mem_Ioo hp.1 hp.2, max_eq_right (sub_pos.mpr hp.1).le,
        max_eq_right (sub_pos.mpr hp.2).le]
    · rw [sigmoidLimiterDeriv]
      simp only [hp, ↓reduceIte]
      by_cases hp0 : p ≤ ε₀
      · rw [max_eq_left (sub_nonpos.mpr hp0)]
        ring
      · have hp1 : ε₁ ≤ p := not_lt.mp fun hlt ↦ hp ⟨not_le.mp hp0, hlt⟩
        rw [max_eq_left (sub_nonpos.mpr hp1)]
        ring
  rw [heq]
  exact (((continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))).mul
    (continuous_const.max (continuous_const.sub continuous_id))).div_const _)

/-- `sigmoidLimiter ε₀ ε₁` is continuously differentiable (`C¹`) on `ℝ` whenever `ε₀ < ε₁`. -/
theorem contDiff_one_sigmoidLimiter {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) :
    ContDiff ℝ 1 (sigmoidLimiter ε₀ ε₁) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun p ↦ (hasDerivAt_sigmoidLimiter hε p).differentiableAt, ?_⟩
  have hderiv : deriv (sigmoidLimiter ε₀ ε₁) = sigmoidLimiterDeriv ε₀ ε₁ := by
    ext p
    exact (hasDerivAt_sigmoidLimiter hε p).deriv
  rw [hderiv]
  exact continuous_sigmoidLimiterDeriv ε₀ ε₁

/-- `sigmoidLimiter ε₀ ε₁` is monotone nondecreasing on `ℝ` whenever `ε₀ < ε₁`. -/
theorem monotone_sigmoidLimiter {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁) :
    Monotone (sigmoidLimiter ε₀ ε₁) := by
  refine monotone_of_deriv_nonneg (fun p ↦ (hasDerivAt_sigmoidLimiter hε p).differentiableAt)
    fun p ↦ ?_
  rw [(hasDerivAt_sigmoidLimiter hε p).deriv]
  exact sigmoidLimiterDeriv_nonneg hε p

end SigmoidLimiter

section SigmoidReaction

/-- Alternative phase field reaction term with sigmoid limiter:
`2 * ytilde * (1 - ytilde) *`
`(ytilde - 1/2 + ξ * β * (1/2) * Σ(ytilde; ε₀, ε₁) * (y_mt - y))`. -/
def sigmoidReaction (β ξ y_mt ε₀ ε₁ y ytilde : ℝ) : ℝ :=
  2 * ytilde * (1 - ytilde) *
    (ytilde - 1 / 2 + ξ * β * (1 / 2) * sigmoidLimiter ε₀ ε₁ ytilde * (y_mt - y))

lemma sigmoidReaction_def (β ξ y_mt ε₀ ε₁ : ℝ) :
    sigmoidReaction β ξ y_mt ε₀ ε₁ = fun y ytilde ↦
      2 * ytilde * (1 - ytilde) *
        (ytilde - 1 / 2 + ξ * β * (1 / 2) * sigmoidLimiter ε₀ ε₁ ytilde * (y_mt - y)) := by rfl

@[simp, grind =]
lemma sigmoidReaction_apply (β ξ y_mt ε₀ ε₁ y ytilde : ℝ) :
    sigmoidReaction β ξ y_mt ε₀ ε₁ y ytilde =
      2 * ytilde * (1 - ytilde) *
        (ytilde - 1 / 2 + ξ * β * (1 / 2) * sigmoidLimiter ε₀ ε₁ ytilde * (y_mt - y)) := by rfl

/-- Expanded polynomial-plus-limiter form of `sigmoidReaction`. -/
lemma sigmoidReaction_eq_expanded (β ξ y_mt ε₀ ε₁ y ytilde : ℝ) :
    sigmoidReaction β ξ y_mt ε₀ ε₁ y ytilde =
      2 * doubleWellCubic ytilde +
        β * ξ * (ytilde - ytilde ^ 2) * sigmoidLimiter ε₀ ε₁ ytilde * (y_mt - y) := by
  simp only [sigmoidReaction_apply, doubleWellCubic_apply]
  ring

/-- `0` and `1` are always zeros of `sigmoidReaction β ξ y_mt ε₀ ε₁ y ·` for every temperature `y`.
-/
lemma sigmoidReaction_zero (β ξ y_mt ε₀ ε₁ y : ℝ) :
    sigmoidReaction β ξ y_mt ε₀ ε₁ y 0 = 0 := by
  simp

/-- `1` is always a zero of `sigmoidReaction β ξ y_mt ε₀ ε₁ y ·` for every temperature `y`. -/
lemma sigmoidReaction_one (β ξ y_mt ε₀ ε₁ y : ℝ) :
    sigmoidReaction β ξ y_mt ε₀ ε₁ y 1 = 0 := by
  simp

/-- For any undercooling `y ≤ y_mt` (and `0 ≤ β`, `0 ≤ ξ`, `0 ≤ ε₀ < ε₁`), `sigmoidReaction`
always vanishes at `0`, `1`, and at least one interior point in `(0, 1)`. -/
theorem sigmoidReaction_three_roots_of_undercooling (β ξ y_mt ε₀ ε₁ y : ℝ)
    (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (hε₀ : 0 ≤ ε₀) (hε : ε₀ < ε₁) (hy : y ≤ y_mt) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      sigmoidReaction β ξ y_mt ε₀ ε₁ y 0 = 0 ∧
      sigmoidReaction β ξ y_mt ε₀ ε₁ y r = 0 ∧
      sigmoidReaction β ξ y_mt ε₀ ε₁ y 1 = 0 := by
  let g : ℝ → ℝ := fun z ↦ z - 1 / 2 + ξ * β * (1 / 2) * sigmoidLimiter ε₀ ε₁ z * (y_mt - y)
  have hg_cont : Continuous g :=
    (continuous_id.sub continuous_const).add
      ((continuous_const.mul (contDiff_one_sigmoidLimiter hε).continuous).mul continuous_const)
  have hg_half : 0 ≤ g (1 / 2) := by
    have hsig : 0 ≤ sigmoidLimiter ε₀ ε₁ (1 / 2) := (sigmoidLimiter_mem_Icc hε (1 / 2)).1
    have hymt : 0 ≤ y_mt - y := sub_nonneg.mpr hy
    simp only [g, sub_self, zero_add]
    positivity
  have hneg : ∃ a ∈ Ioo (0 : ℝ) (1 / 2), g a < 0 := by
    have hsig0 : sigmoidLimiter ε₀ ε₁ 0 = 0 := sigmoidLimiter_of_le hε₀
    have hga : g 0 = -(1 / 2 : ℝ) := by simp [g, hsig0]
    have hlim : ContinuousAt g 0 := hg_cont.continuousAt
    have hev : ∀ᶠ z in nhds (0 : ℝ), g z < 0 :=
      hlim.eventually (Iio_mem_nhds (by linarith : g 0 < 0))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let a := min (δ / 2) (1 / 4 : ℝ)
    refine ⟨a, ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, hδ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  obtain ⟨a, ha_mem, ha_neg⟩ := hneg
  have h0_mem : (0 : ℝ) ∈ Icc (g a) (g (1 / 2)) := ⟨ha_neg.le, hg_half⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ha_mem.2.le hg_cont.continuousOn h0_mem
  refine ⟨r, ⟨ha_mem.1.trans_le hr_mem.1, hr_mem.2.trans_lt (by norm_num)⟩,
    sigmoidReaction_zero _ _ _ _ _ _, ?_, sigmoidReaction_one _ _ _ _ _ _⟩
  simp only [sigmoidReaction_apply]
  change 2 * r * (1 - r) * g r = 0
  rw [hr_eq, mul_zero]

/-- Exact derivative of `y ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y ytilde` with respect to `y`,
matching `β * ξ * (ytilde - ytilde²) * Σ(ytilde; ε₀, ε₁)`.
-/
theorem hasDerivAt_neg_sigmoidReaction_y (β ξ y_mt ε₀ ε₁ y ytilde : ℝ) :
    HasDerivAt (fun y' ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y' ytilde)
      (β * ξ * (ytilde - ytilde ^ 2) * sigmoidLimiter ε₀ ε₁ ytilde) y := by
  have heq : (fun y' ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y' ytilde) =
      fun y' ↦ -(2 * doubleWellCubic ytilde) +
        (β * ξ * (ytilde - ytilde ^ 2) * sigmoidLimiter ε₀ ε₁ ytilde) * (y' - y_mt) := by
    ext y'
    rw [sigmoidReaction_eq_expanded]
    ring
  rw [heq]
  have hd : HasDerivAt (fun y' : ℝ ↦ y' - y_mt) 1 y := (hasDerivAt_id' y).sub_const y_mt
  have hc := (hd.const_mul (β * ξ * (ytilde - ytilde ^ 2) * sigmoidLimiter ε₀ ε₁ ytilde)).const_add
    (-(2 * doubleWellCubic ytilde))
  exact hc.congr_deriv (by ring)

/-- Exact partial derivative of `(y, ytilde) ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y ytilde` with
respect to `ytilde`:
`(6 ytilde² - 6 ytilde + 1) + β ξ (y - y_mt) (Σ + ytilde Σ' - 2 ytilde Σ - ytilde² Σ')`. -/
def sigmoidReactionTildeNegDeriv (β ξ y_mt ε₀ ε₁ y ytilde : ℝ) : ℝ :=
  (6 * ytilde ^ 2 - 6 * ytilde + 1) +
    β * ξ * (y - y_mt) *
      (sigmoidLimiter ε₀ ε₁ ytilde + ytilde * sigmoidLimiterDeriv ε₀ ε₁ ytilde -
        2 * ytilde * sigmoidLimiter ε₀ ε₁ ytilde - ytilde ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ ytilde)

lemma sigmoidReactionTildeNegDeriv_def (β ξ y_mt ε₀ ε₁ : ℝ) :
    sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ = fun y ytilde ↦
      (6 * ytilde ^ 2 - 6 * ytilde + 1) +
        β * ξ * (y - y_mt) *
          (sigmoidLimiter ε₀ ε₁ ytilde + ytilde * sigmoidLimiterDeriv ε₀ ε₁ ytilde -
            2 * ytilde * sigmoidLimiter ε₀ ε₁ ytilde -
            ytilde ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ ytilde) := by rfl

@[simp, grind =]
lemma sigmoidReactionTildeNegDeriv_apply (β ξ y_mt ε₀ ε₁ y ytilde : ℝ) :
    sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ y ytilde =
      (6 * ytilde ^ 2 - 6 * ytilde + 1) +
        β * ξ * (y - y_mt) *
          (sigmoidLimiter ε₀ ε₁ ytilde + ytilde * sigmoidLimiterDeriv ε₀ ε₁ ytilde -
            2 * ytilde * sigmoidLimiter ε₀ ε₁ ytilde -
            ytilde ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ ytilde) := by rfl

/-- Exact `ytilde`-derivative of `ytilde ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y ytilde` when
`ε₀ < ε₁`. -/
theorem hasDerivAt_neg_sigmoidReaction_ytilde {ε₀ ε₁ : ℝ} (hε : ε₀ < ε₁)
    (β ξ y_mt y ytilde : ℝ) :
    HasDerivAt (fun z ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y z)
      (sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ y ytilde) ytilde := by
  have heq : (fun z ↦ -sigmoidReaction β ξ y_mt ε₀ ε₁ y z) =
      fun z ↦ -(2 * doubleWellCubic z) +
        β * ξ * (y - y_mt) * ((z - z ^ 2) * sigmoidLimiter ε₀ ε₁ z) := by
    ext z
    rw [sigmoidReaction_eq_expanded]
    ring
  rw [heq]
  have hcub : HasDerivAt (fun z ↦ -(2 * doubleWellCubic z))
      (6 * ytilde ^ 2 - 6 * ytilde + 1) ytilde := by
    have hc := ((hasDerivAt_doubleWellCubic ytilde).const_mul 2).neg
    refine hc.congr_deriv ?_
    ring
  have hpoly : HasDerivAt (fun z : ℝ ↦ z - z ^ 2) (1 - 2 * ytilde) ytilde := by
    simpa using (hasDerivAt_id' ytilde).fun_sub ((hasDerivAt_pow 2 ytilde).congr_deriv (by ring))
  have hprod : HasDerivAt (fun z ↦ (z - z ^ 2) * sigmoidLimiter ε₀ ε₁ z)
      ((1 - 2 * ytilde) * sigmoidLimiter ε₀ ε₁ ytilde +
        (ytilde - ytilde ^ 2) * sigmoidLimiterDeriv ε₀ ε₁ ytilde) ytilde :=
    hpoly.mul (hasDerivAt_sigmoidLimiter hε ytilde)
  refine (hcub.fun_add (hprod.const_mul (β * ξ * (y - y_mt)))).congr_deriv ?_
  simp only [sigmoidReactionTildeNegDeriv_apply]
  ring

/-- The paper's stated `ytilde`-coefficient in eq.
(negated to match `-∂f₀/∂ytilde`), which omits a factor of `2` on the cubic derivative and
omits `ξ` inside `h(ztilde, z)`. -/
def paperSigmoidReactionTildeNegDeriv (β y_mt ε₀ ε₁ y ytilde : ℝ) : ℝ :=
  (3 * ytilde ^ 2 - 3 * ytilde + 1 / 2) +
    β * (y - y_mt) *
      (sigmoidLimiter ε₀ ε₁ ytilde + ytilde * sigmoidLimiterDeriv ε₀ ε₁ ytilde -
        2 * ytilde * sigmoidLimiter ε₀ ε₁ ytilde - ytilde ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ ytilde)

/-- Discrepancy witness showing that `paperSigmoidReactionTildeNegDeriv` does not match the exact
derivative `sigmoidReactionTildeNegDeriv` of `ytilde ↦ -sigmoidReaction` at physical parameter
values (`β = 2, ξ = 1/2, y_mt = 1/2, ε₀ = 0, ε₁ = 1/5, y = 1, ytilde = 1`), and even when `ξ = 1`
(`y = y_mt`) due to the missing factor of `2`. -/
theorem paperSigmoidReactionTildeNegDeriv_ne_exact :
    paperSigmoidReactionTildeNegDeriv 2 (1 / 2) 0 (1 / 5) 1 1 ≠
      sigmoidReactionTildeNegDeriv 2 (1 / 2) (1 / 2) 0 (1 / 5) 1 1 ∧
    paperSigmoidReactionTildeNegDeriv 2 (1 / 2) 0 (1 / 5) (1 / 2) 1 ≠
      sigmoidReactionTildeNegDeriv 2 1 (1 / 2) 0 (1 / 5) (1 / 2) 1 := by
  have hsig1 : sigmoidLimiter 0 (1 / 5) 1 = 1 :=
    sigmoidLimiter_of_ge (by norm_num) (by norm_num)
  have hdsig1 : sigmoidLimiterDeriv 0 (1 / 5) 1 = 0 :=
    sigmoidLimiterDeriv_of_ge (by norm_num)
  simp only [paperSigmoidReactionTildeNegDeriv, sigmoidReactionTildeNegDeriv_apply,
    hsig1, hdsig1]
  exact ⟨by norm_num, by norm_num⟩

end SigmoidReaction

end Papers.arxiv_2208_13910
