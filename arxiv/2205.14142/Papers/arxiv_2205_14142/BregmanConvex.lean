module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14142.Defs
import Papers.arxiv_2205_14142.Bregman
import Papers.arxiv_2205_14142.DistinguishingEstimator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact

/-!
# Admissible Distinguishing Estimators on Closed Convex Domains (Lemma D.2)

This module complements `Papers.arxiv_2205_14142.DistinguishingEstimator` by extending
Lemma D.2 (`lem:non-const_estim`) for general Bregman divergences from open convex domains to
closed convex domains in finite dimensions (and unifying open and closed domains):

* `exists_admissible_ne_of_nonproportional_closed`: Lemma D.2 holds on every **closed** convex
  domain `Θ ⊆ E` in finite dimensions (`[FiniteDimensional ℝ E]`).
* `exists_admissible_ne_of_nonproportional`: unified statement for open or closed convex `Θ ⊆ E`
  (`IsOpen Θ ∨ IsClosed Θ`).

The arbitrary 1D convex case (`Θ ⊆ ℝ`) and the 2D non-open, non-closed convex counterexample are
formalized in `Papers.arxiv_2205_14142.BregmanReal`.
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Continuity, sublevel compactness, and perturbation helpers -/

/-- Rescaling identity converting a normalized two-point objective to an unnormalized sum. -/
theorem mul_twoPoint_obj_eq {c₁ c₂ d₁ d₂ : ℝ} (hc : c₁ + c₂ ≠ 0) :
    (c₁ + c₂) * ((1 - c₂ / (c₁ + c₂)) * d₁ + (c₂ / (c₁ + c₂)) * d₂) =
      c₁ * d₁ + c₂ * d₂ := by
  field_simp [hc]
  ring

/-- Inverse rescaling identity converting an unnormalized two-point sum to normalized form. -/
theorem inv_mul_twoPoint_obj_eq {c₁ c₂ d₁ d₂ : ℝ} (hc : c₁ + c₂ ≠ 0) :
    (c₁ + c₂)⁻¹ * (c₁ * d₁ + c₂ * d₂) =
      (1 - c₂ / (c₁ + c₂)) * d₁ + (c₂ / (c₁ + c₂)) * d₂ := by
  field_simp [hc]
  ring

/-- Left-continuity of `x ↦ B_g(x, y)` on `Θ` for any Bregman generator `g` on `Θ`. -/
theorem bregmanDiv_continuousOn_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (y : E) :
    ContinuousOn (fun x => bregmanDiv g gradg x y) Θ := by
  have hcont_g : ContinuousOn g Θ := fun x hx =>
    (hg.hasGradientAt x hx).continuousAt.continuousWithinAt
  unfold bregmanDiv
  refine (hcont_g.sub continuousOn_const).sub ?_
  exact (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn

/-- Generic admissibility criterion for a finite-support prior: if `est` is the unique minimizer on
`Θ` of the posterior expected loss `x ↦ ∑ j, (W j * p (pts j) a) * L x (pts j)` for every active
outcome `a`, then `est` is admissible. -/
theorem admissible_of_unique_active_min' {E A : Type*} [Fintype A] {k : ℕ}
    {Θ : Set E} {L : E → E → ℝ} {p : E → A → ℝ}
    (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {pts : Fin k → E} (hpts : ∀ j, pts j ∈ Θ)
    {W : Fin k → ℝ} (hW_pos : ∀ j, 0 < W j)
    {est : A → E} (hest_mem : ∀ a, est a ∈ Θ)
    (hmin : ∀ a, (∃ θ ∈ Θ, 0 < p θ a) →
      ∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * L y (pts j))
    (huniq : ∀ a, (∃ θ ∈ Θ, 0 < p θ a) →
      ∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * L y (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) → y = est a) :
    IsAdmissibleEstimator p Θ L est := by
  refine ⟨hest_mem, fun est' hest' hdom => ?_⟩
  have htot : ∑ a : A, ∑ j : Fin k, (W j * p (pts j) a) * L (est' a) (pts j) ≤
      ∑ a : A, ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a j =>
      (W j * p (pts j) a) * L (est a) (pts j))]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := mul_le_mul_of_nonneg_left (hdom.1 (pts j) (hpts j)) (hW_pos j).le
    simpa only [classicalRisk_eq_sum, Finset.mul_sum, mul_assoc] using hj
  have heach_le : ∀ a : A,
      ∑ j : Fin k, (W j * p (pts j) a) * L (est a) (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * L (est' a) (pts j) := fun a => by
    by_cases ha : ∃ θ ∈ Θ, 0 < p θ a
    · exact hmin a ha (est' a) (hest' a)
    · have hp0 : ∀ j : Fin k, p (pts j) a = 0 := fun j => by
        by_contra hne0
        exact ha ⟨pts j, hpts j, lt_of_le_of_ne (hp_nn (pts j) (hpts j) a) (Ne.symm hne0)⟩
      simp [hp0]
  have heach_eq : ∀ a, (∃ θ ∈ Θ, 0 < p θ a) → est' a = est a := fun a ha => by
    have hdiff_nn : ∀ b : A,
        0 ≤ ∑ j : Fin k, (W j * p (pts j) b) * L (est' b) (pts j) -
          ∑ j : Fin k, (W j * p (pts j) b) * L (est b) (pts j) := fun b =>
      sub_nonneg.mpr (heach_le b)
    have hsum0 : ∑ b : A,
        (∑ j : Fin k, (W j * p (pts j) b) * L (est' b) (pts j) -
          ∑ j : Fin k, (W j * p (pts j) b) * L (est b) (pts j)) = 0 :=
      le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
        (Finset.sum_nonneg fun b _ => hdiff_nn b)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hdiff_nn b).mp hsum0 a
      (Finset.mem_univ a)
    exact huniq a ha (est' a) (hest' a) (by linarith)
  obtain ⟨θ₀, hθ₀, hlt⟩ := hdom.2
  have hsame : classicalRisk p L est' θ₀ = classicalRisk p L est θ₀ := by
    simp only [classicalRisk_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp0 : p θ₀ a = 0
    · simp [hp0]
    · rw [heach_eq a ⟨θ₀, hθ₀, lt_of_le_of_ne (hp_nn θ₀ hθ₀ a) (Ne.symm hp0)⟩]
  linarith

/-- Perturbation stability of unique minimizers on a compact set `K`: if `x₀ ∈ K` is the unique
minimizer of `f₀` on `K` and `f_tail ≥ 0` on `K`, then any minimizer of `f₀ + δ f_tail` on `K`
lies within `ε` of `x₀` for all sufficiently small `δ > 0`. -/
theorem argmin_close_of_perturbation {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK_cpt : IsCompact K)
    {f₀ f_tail : E → ℝ} (hf₀_cont : ContinuousOn f₀ K) (hf_tail_nn : ∀ x ∈ K, 0 ≤ f_tail x)
    {x₀ : E} (hx₀ : x₀ ∈ K) (hmin₀ : ∀ y ∈ K, f₀ x₀ ≤ f₀ y)
    (huniq₀ : ∀ y ∈ K, f₀ y ≤ f₀ x₀ → y = x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ x ∈ K,
      (∀ y ∈ K, f₀ x + δ * f_tail x ≤ f₀ y + δ * f_tail y) → dist x x₀ < ε := by
  let K' : Set E := K \ Metric.ball x₀ ε
  have hK'_cpt : IsCompact K' := hK_cpt.diff Metric.isOpen_ball
  by_cases hne : K'.Nonempty
  · obtain ⟨y₀, hy₀_K', hy₀_min⟩ := hK'_cpt.exists_isMinOn hne (hf₀_cont.mono Set.sdiff_subset)
    have hy₀_K : y₀ ∈ K := hy₀_K'.1
    have hy₀_ne : y₀ ≠ x₀ := fun h => hy₀_K'.2 (by rw [h]; exact Metric.mem_ball_self hε)
    have hgap : 0 < f₀ y₀ - f₀ x₀ := by
      have hle := hmin₀ y₀ hy₀_K
      have hlt : f₀ x₀ < f₀ y₀ :=
        lt_of_le_of_ne hle (fun heq => hy₀_ne (huniq₀ y₀ hy₀_K heq.symm.le))
      linarith
    let δ₀ : ℝ := (f₀ y₀ - f₀ x₀) / (2 * (f_tail x₀ + 1))
    have hf1 : f_tail x₀ + 1 ≠ 0 := by linarith [hf_tail_nn x₀ hx₀]
    have hden_pos : 0 < 2 * (f_tail x₀ + 1) := by linarith [hf_tail_nn x₀ hx₀]
    have hδ₀_pos : 0 < δ₀ := div_pos hgap hden_pos
    refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_le x hx_K hmin_x => ?_⟩
    by_contra hnot
    have hx_K' : x ∈ K' := ⟨hx_K, hnot⟩
    have h1 : f₀ y₀ ≤ f₀ x := hy₀_min hx_K'
    have h2 : f₀ x + δ * f_tail x ≤ f₀ x₀ + δ * f_tail x₀ := hmin_x x₀ hx₀
    have h3 : 0 ≤ δ * f_tail x := mul_nonneg hδ_pos.le (hf_tail_nn x hx_K)
    have h4 : δ * f_tail x₀ < f₀ y₀ - f₀ x₀ := by
      have hmul : δ * (f_tail x₀ + 1) ≤ (f₀ y₀ - f₀ x₀) / 2 := by
        have := mul_le_mul_of_nonneg_right hδ_le
          (by linarith [hf_tail_nn x₀ hx₀] : 0 ≤ f_tail x₀ + 1)
        have hcalc : δ₀ * (f_tail x₀ + 1) = (f₀ y₀ - f₀ x₀) / 2 := by
          dsimp only [δ₀]; field_simp [hf1]
        linarith
      linarith
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun _ _ _ x hx_K _ => ?_⟩
    by_contra hnot
    have hmem : x ∈ K' := ⟨hx_K, hnot⟩
    rw [hne] at hmem
    exact hmem

/-- Directional derivative along `[u₁, u₂]` shows that for any `t ∈ (0, 1)` and `u₁ ≠ u₂`, the
minimizer of `(1 - t) B_g(x, u₁) + t B_g(x, u₂)` on `Θ` cannot equal `u₁`. -/
theorem twoPoint_min_ne_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ Θ) (hu₂ : u₂ ∈ Θ) (hne : u₁ ≠ u₂)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {xstar : E}
    (hmin : ∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg xstar u₁ + t * bregmanDiv g gradg xstar u₂ ≤
      (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂) :
    xstar ≠ u₁ := by
  intro heq
  subst xstar
  let γ : ℝ → E := fun s => (1 - s) • u₁ + s • u₂
  let F : ℝ → ℝ := fun s => (1 - t) * bregmanDiv g gradg (γ s) u₁ +
    t * bregmanDiv g gradg (γ s) u₂
  have hγ_deriv : HasDerivAt γ (u₂ - u₁) 0 := by
    have hs1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) 0 := by
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv
        (by norm_num)
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • u₁) ((-1 : ℝ) • u₁) 0 := hs1.smul_const u₁
    have h2 : HasDerivAt (fun s : ℝ => s • u₂) ((1 : ℝ) • u₂) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const u₂
    have hadd := h1.add h2
    convert hadd using 1
    rw [neg_one_smul, one_smul, add_comm, sub_eq_add_neg]
  have hB_deriv : ∀ y ∈ Θ, HasDerivAt (fun s => bregmanDiv g gradg (γ s) y)
      ⟪gradg u₁ - gradg y, u₂ - u₁⟫ 0 := fun y _ => by
    have hγ0 : γ 0 = u₁ := by simp [γ]
    have hBg : HasGradientAt (fun x => bregmanDiv g gradg x y) (gradg u₁ - gradg y) u₁ := by
      have hdecomp : (fun x => bregmanDiv g gradg x y) =
          fun x => g x - ⟪gradg y, x⟫ + (-g y + ⟪gradg y, y⟫) := by
        ext x; simp only [bregmanDiv, inner_sub_right]; ring
      rw [hdecomp]
      have hlin : HasGradientAt (fun x => ⟪gradg y, x⟫) (gradg y) u₁ := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (InnerProductSpace.toDual ℝ E (gradg y)).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact ((hg.hasGradientAt u₁ hu₁).hasFDerivAt.sub hlin.hasFDerivAt).add_const _
    have hcomp := (hγ0 ▸ hBg.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_deriv
    exact hcomp.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply, hγ0, inner_sub_left])
  have hF_deriv : HasDerivAt F (-t * ⟪gradg u₂ - gradg u₁, u₂ - u₁⟫) 0 := by
    have hd1 := (hB_deriv u₁ hu₁).const_mul (1 - t)
    have hd2 := (hB_deriv u₂ hu₂).const_mul t
    convert hd1.add hd2 using 1
    rw [sub_self, inner_zero_left, mul_zero, zero_add]
    have : gradg u₁ - gradg u₂ = -(gradg u₂ - gradg u₁) := by abel
    rw [this, inner_neg_left]; ring
  have hd_neg : -t * ⟪gradg u₂ - gradg u₁, u₂ - u₁⟫ < 0 := by
    have hpos := bregmanGenerator_grad_strictMono hg hu₂ hu₁ hne.symm
    nlinarith [ht.1]
  have htend : Tendsto (fun s : ℝ => s⁻¹ * (F s - F 0)) (𝓝[>] 0)
      (𝓝 (-t * ⟪gradg u₂ - gradg u₁, u₂ - u₁⟫)) := by
    simpa [F] using hF_deriv.tendsto_slope_zero_right
  have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (F s - F 0) < 0 :=
    htend.eventually (Iio_mem_nhds hd_neg)
  have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
  have hev3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < s := self_mem_nhdsWithin
  obtain ⟨s, hs_neg, hs_lt1, hs_pos⟩ := (hev1.and (hev2.and hev3)).exists
  have hγs_mem : γ s ∈ Θ := by
    dsimp only [γ]
    exact hg.convex hu₁ hu₂ (sub_pos.mpr hs_lt1).le hs_pos.le (by ring)
  have hFs_lt : F s < F 0 := by
    have := mul_neg_of_pos_of_neg hs_pos hs_neg
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
    linarith
  have hγ0 : γ 0 = u₁ := by simp [γ]
  have hmin_s := hmin (γ s) hγs_mem
  have hF0 : F 0 = (1 - t) * bregmanDiv g gradg u₁ u₁ + t * bregmanDiv g gradg u₁ u₂ := by
    simp [F, hγ0]
  have hFs : F s = (1 - t) * bregmanDiv g gradg (γ s) u₁ + t * bregmanDiv g gradg (γ s) u₂ := rfl
  linarith

/-- Scaling-invariance contradiction lemma for two-point Bregman minimizers on `[0, tmax]`:
if `0 < tmax ≤ 1/2`, `ψ` gives the unique minimizer of `(1 - t) B_g(·, u₁) + t B_g(·, u₂)` on `Θ`
for `t ∈ [0, tmax]`, and `0 < r₁ ≠ r₂`, then for some `s > 0` we have
`r₁ * s / (1 + r₁ * s) ∈ [0, tmax]`, `r₂ * s / (1 + r₂ * s) ∈ [0, tmax]`, and the two minimizers
differ. -/
theorem exists_twoPoint_scale_ne_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ Θ) (hu₂ : u₂ ∈ Θ) (hne : u₁ ≠ u₂)
    {K : Set E} (hK_cpt : IsCompact K) (hK_sub : K ⊆ Θ) (hu₁_K : u₁ ∈ K)
    {tmax : ℝ} (htmax_pos : 0 < tmax) (htmax_le : tmax ≤ 1 / 2)
    (ψ : ℝ → E)
    (hψ_K : ∀ t ∈ Set.Icc (0 : ℝ) tmax, ψ t ∈ K)
    (hψ_min : ∀ t ∈ Set.Icc (0 : ℝ) tmax, ∀ y ∈ Θ,
      (1 - t) * bregmanDiv g gradg (ψ t) u₁ + t * bregmanDiv g gradg (ψ t) u₂ ≤
        (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr_ne : r₁ ≠ r₂) :
    ∃ s : ℝ, 0 < s ∧
      r₁ * s / (1 + r₁ * s) ∈ Set.Icc (0 : ℝ) tmax ∧
      r₂ * s / (1 + r₂ * s) ∈ Set.Icc (0 : ℝ) tmax ∧
      ψ (r₁ * s / (1 + r₁ * s)) ≠ ψ (r₂ * s / (1 + r₂ * s)) := by
  suffices hmain : ∀ a b : ℝ, 0 < a → a < b →
      ∃ s : ℝ, 0 < s ∧
        a * s / (1 + a * s) ∈ Set.Icc (0 : ℝ) tmax ∧
        b * s / (1 + b * s) ∈ Set.Icc (0 : ℝ) tmax ∧
        ψ (a * s / (1 + a * s)) ≠ ψ (b * s / (1 + b * s)) by
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact hmain r₁ r₂ hr₁ hlt
    · obtain ⟨s, hs, ha, hb, hne'⟩ := hmain r₂ r₁ hr₂ hgt
      exact ⟨s, hs, hb, ha, hne'.symm⟩
  intro a b ha hab
  have hb : 0 < b := lt_trans ha hab
  have h1_sub_tmax : 0 < 1 - tmax := by linarith
  let c₀ : ℝ := tmax / (1 - tmax)
  have hc₀_pos : 0 < c₀ := div_pos htmax_pos h1_sub_tmax
  have hc₀_le1 : c₀ ≤ 1 := by
    dsimp only [c₀]; rw [div_le_one h1_sub_tmax]; linarith
  let s₀ : ℝ := c₀ / b
  have hs₀ : 0 < s₀ := div_pos hc₀_pos hb
  let t₀ : ℝ := b * s₀ / (1 + b * s₀)
  have ht₀_eq : t₀ = tmax := by
    dsimp only [t₀, s₀, c₀]
    have hden : 1 + tmax / (1 - tmax) ≠ 0 := by
      have : 0 < tmax / (1 - tmax) := div_pos htmax_pos h1_sub_tmax
      linarith
    field_simp [hb.ne', h1_sub_tmax.ne']
    ring
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) tmax := by rw [ht₀_eq]; exact ⟨htmax_pos.le, le_rfl⟩
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by rw [ht₀_eq]; exact ⟨htmax_pos, by linarith⟩
  have hψt₀_ne : ψ t₀ ≠ u₁ :=
    twoPoint_min_ne_left hg hu₁ hu₂ hne ht₀_Ioo (hψ_min t₀ ht₀_Icc)
  have hε : 0 < dist (ψ t₀) u₁ := dist_pos.mpr hψt₀_ne
  have hf₀_cont : ContinuousOn (fun x => bregmanDiv g gradg x u₁) K :=
    (bregmanDiv_continuousOn_left hg u₁).mono hK_sub
  have htail_nn : ∀ x ∈ K, 0 ≤ bregmanDiv g gradg x u₂ := fun x hx =>
    bregmanDiv_nonneg hg (hK_sub hx) hu₂
  obtain ⟨δ₀, hδ₀_pos, hclose⟩ := argmin_close_of_perturbation hK_cpt hf₀_cont htail_nn hu₁_K
    (fun y hy => by
      rw [bregmanDiv_self]
      exact bregmanDiv_nonneg hg (hK_sub hy) hu₁)
    (fun y hy hle => (bregmanDiv_eq_zero_iff hg (hK_sub hy) hu₁).mp
      (le_antisymm (by simpa [bregmanDiv_self] using hle)
        (bregmanDiv_nonneg hg (hK_sub hy) hu₁)))
    hε
  let α : ℝ := a / b
  have hα_pos : 0 < α := div_pos ha hb
  have hα_lt1 : α < 1 := (div_lt_one hb).mpr hab
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ₀_pos hα_lt1
  have hmem_of_le_c₀ : ∀ z : ℝ, 0 ≤ z → z ≤ c₀ → z / (1 + z) ∈ Set.Icc (0 : ℝ) tmax :=
    fun z hz hzc => by
      refine ⟨div_nonneg hz (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]
      have hz1 : z * (1 - tmax) ≤ tmax :=
        (le_div_iff₀ h1_sub_tmax).mp (show z ≤ tmax / (1 - tmax) from hzc)
      linarith
  by_contra hnone
  push Not at hnone
  have hstep : ∀ n : ℕ, ψ (c₀ * α ^ n / (1 + c₀ * α ^ n)) = ψ t₀ := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one]
      have h0 : c₀ / (1 + c₀) = t₀ := by
        rw [ht₀_eq]; dsimp only [c₀]; field_simp [h1_sub_tmax.ne']; ring
      rw [h0]
    | succ k ih =>
      let sk : ℝ := c₀ * α ^ k / b
      have hsk_pos : 0 < sk := div_pos (mul_pos hc₀_pos (pow_pos hα_pos k)) hb
      have h1 : a * sk = c₀ * α ^ (k + 1) := by
        dsimp only [sk, α]; rw [pow_succ]; field_simp [hb.ne']
      have h2 : b * sk = c₀ * α ^ k := by
        dsimp only [sk]; field_simp [hb.ne']
      have ha_mem : a * sk / (1 + a * sk) ∈ Set.Icc (0 : ℝ) tmax := by
        rw [h1]
        exact hmem_of_le_c₀ _ (mul_nonneg hc₀_pos.le (pow_nonneg hα_pos.le _))
          (mul_le_of_le_one_right hc₀_pos.le (pow_le_one₀ hα_pos.le hα_lt1.le))
      have hb_mem : b * sk / (1 + b * sk) ∈ Set.Icc (0 : ℝ) tmax := by
        rw [h2]
        exact hmem_of_le_c₀ _ (mul_nonneg hc₀_pos.le (pow_nonneg hα_pos.le _))
          (mul_le_of_le_one_right hc₀_pos.le (pow_le_one₀ hα_pos.le hα_lt1.le))
      have heq_step := hnone sk hsk_pos ha_mem hb_mem
      rw [h1, h2] at heq_step
      exact heq_step.trans ih
  let tN : ℝ := c₀ * α ^ N / (1 + c₀ * α ^ N)
  have hcN_pos : 0 < c₀ * α ^ N := mul_pos hc₀_pos (pow_pos hα_pos N)
  have htN_Icc : tN ∈ Set.Icc (0 : ℝ) tmax :=
    hmem_of_le_c₀ _ hcN_pos.le (mul_le_of_le_one_right hc₀_pos.le (pow_le_one₀ hα_pos.le hα_lt1.le))
  have h1_sub : 0 < 1 - tN := by linarith [htN_Icc.2]
  have hdiv_eq : tN / (1 - tN) = c₀ * α ^ N := by
    dsimp only [tN]
    field_simp [show 1 + c₀ * α ^ N ≠ 0 by linarith]
    ring
  have hmin_N : ∀ y ∈ K,
      bregmanDiv g gradg (ψ tN) u₁ + (c₀ * α ^ N) * bregmanDiv g gradg (ψ tN) u₂ ≤
        bregmanDiv g gradg y u₁ + (c₀ * α ^ N) * bregmanDiv g gradg y u₂ := fun y hy => by
    have hm := hψ_min tN htN_Icc y (hK_sub hy)
    have hdiv := div_le_div_of_nonneg_right hm h1_sub.le
    have hL : ((1 - tN) * bregmanDiv g gradg (ψ tN) u₁ + tN * bregmanDiv g gradg (ψ tN) u₂) /
        (1 - tN) = bregmanDiv g gradg (ψ tN) u₁ + (c₀ * α ^ N) * bregmanDiv g gradg (ψ tN) u₂ := by
      rw [← hdiv_eq]; field_simp [h1_sub.ne']
    have hR : ((1 - tN) * bregmanDiv g gradg y u₁ + tN * bregmanDiv g gradg y u₂) / (1 - tN) =
        bregmanDiv g gradg y u₁ + (c₀ * α ^ N) * bregmanDiv g gradg y u₂ := by
      rw [← hdiv_eq]; field_simp [h1_sub.ne']
    linarith
  have hcN_le : c₀ * α ^ N ≤ δ₀ :=
    (mul_le_of_le_one_left (pow_nonneg hα_pos.le N) hc₀_le1).trans hN.le
  have hdist := hclose (c₀ * α ^ N) hcN_pos hcN_le (ψ tN) (hψ_K tN htN_Icc) hmin_N
  rw [hstep N] at hdist
  exact lt_irrefl _ hdist

/-- Scaling-invariance contradiction lemma for two-point Bregman minimizers: if `ψ : [0, 1] → E`
gives the unique minimizer of `(1 - t) B_g(·, u₁) + t B_g(·, u₂)` on `Θ` and `0 < r₁ ≠ r₂`, then
for some `s > 0` we have `r₁ * s / (1 + r₁ * s) ≤ 1/2`, `r₂ * s / (1 + r₂ * s) ≤ 1/2`, and
the two minimizers differ. -/
theorem exists_twoPoint_scale_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    {u₁ u₂ : E} (hu₁ : u₁ ∈ Θ) (hu₂ : u₂ ∈ Θ) (hne : u₁ ≠ u₂)
    {K : Set E} (hK_cpt : IsCompact K) (hK_sub : K ⊆ Θ) (hu₁_K : u₁ ∈ K)
    (ψ : ℝ → E)
    (hψ_K : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ψ t ∈ K)
    (hψ_min : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ y ∈ Θ,
      (1 - t) * bregmanDiv g gradg (ψ t) u₁ + t * bregmanDiv g gradg (ψ t) u₂ ≤
        (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr_ne : r₁ ≠ r₂) :
    ∃ s : ℝ, 0 < s ∧
      r₁ * s / (1 + r₁ * s) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      r₂ * s / (1 + r₂ * s) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ψ (r₁ * s / (1 + r₁ * s)) ≠ ψ (r₂ * s / (1 + r₂ * s)) :=
  exists_twoPoint_scale_ne_of_pos hg hu₁ hu₂ hne hK_cpt hK_sub hu₁_K
    (by norm_num) le_rfl ψ hψ_K hψ_min hr₁ hr₂ hr_ne


/-! ### Closed convex finite-dimensional case of Lemma D.2 -/

/-- On a closed convex subset `Θ` of a finite-dimensional Euclidean space, every Bregman divergence
sublevel set `{x ∈ Θ | B_g(x, z) ≤ C}` is bounded. -/
private theorem bregman_sublevel_bounded_of_isClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hclosed : IsClosed Θ)
    {z : E} (hz : z ∈ Θ) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Θ, bregmanDiv g gradg x z ≤ C → x ∈ Metric.closedBall z R := by
  let S : Set E := Θ ∩ Metric.sphere z 1
  by_cases hS_ne : S.Nonempty
  · have hS_cpt : IsCompact S := (isCompact_sphere z 1).inter_left hclosed
    have hcont : ContinuousOn (fun x => bregmanDiv g gradg x z) S :=
      (bregmanDiv_continuousOn_left hg z).mono Set.inter_subset_left
    obtain ⟨y₀, hy₀_S, hy₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont
    have hy₀_ne : y₀ ≠ z := by
      intro h0
      have hd : dist y₀ z = 1 := Metric.mem_sphere.mp hy₀_S.2
      rw [h0, dist_self] at hd
      norm_num at hd
    set m : ℝ := bregmanDiv g gradg y₀ z
    have hm_pos : 0 < m := bregmanDiv_pos_of_ne hg hy₀_S.1 hz hy₀_ne
    let R : ℝ := max 1 (|C| / m + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨R, hR_pos, fun x hx hle => ?_⟩
    rw [Metric.mem_closedBall]
    by_contra hgt
    push Not at hgt
    have hdist_ge1 : 1 ≤ dist x z := le_trans (le_max_left _ _) hgt.le
    have hdist_pos : 0 < dist x z := lt_of_lt_of_le zero_lt_one hdist_ge1
    let t : ℝ := (dist x z)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hdist_pos
    have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ hdist_ge1
    let y : E := (1 - t) • z + t • x
    have hy_mem : y ∈ Θ := hg.convex hz hx (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hy_sp : y ∈ Metric.sphere z 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hdiff : y - z = t • (x - z) := by
        dsimp only [y]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm,
        inv_mul_cancel₀ hdist_pos.ne']
    have hm_le_y : m ≤ bregmanDiv g gradg y z := hy₀_min ⟨hy_mem, hy_sp⟩
    have hconv := (bregmanDiv_strictConvexOn_left hg z).convexOn.2 hz hx
      (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    simp only [smul_eq_mul, bregmanDiv_self, mul_zero, zero_add] at hconv
    have hC_lt : C < bregmanDiv g gradg x z := by
      have hmul_ge : m * dist x z ≤ bregmanDiv g gradg x z := by
        have h1 : m ≤ t * bregmanDiv g gradg x z := hm_le_y.trans hconv
        have h2 := mul_le_mul_of_nonneg_right h1 hdist_pos.le
        dsimp only [t] at h2
        rwa [mul_right_comm (dist x z)⁻¹, inv_mul_cancel₀ hdist_pos.ne', one_mul] at h2
      have hR_le : |C| / m + 1 < dist x z := lt_of_le_of_lt (le_max_right _ _) hgt
      have hmul2 : m * (|C| / m + 1) < m * dist x z := mul_lt_mul_of_pos_left hR_le hm_pos
      have hcalc : m * (|C| / m + 1) = |C| + m := by field_simp [hm_pos.ne']
      have hle_abs : C ≤ |C| := le_abs_self C
      linarith
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    refine ⟨1, zero_lt_one, fun x hx _ => ?_⟩
    rw [Metric.mem_closedBall]
    by_contra hgt
    push Not at hgt
    have hdist_pos : 0 < dist x z := lt_trans zero_lt_one hgt
    let t : ℝ := (dist x z)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hdist_pos
    have ht_le1 : t ≤ 1 := (inv_le_one₀ hdist_pos).mpr hgt.le
    let y : E := (1 - t) • z + t • x
    have hy_mem : y ∈ Θ := hg.convex hz hx (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hy_sp : y ∈ Metric.sphere z 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hdiff : y - z = t • (x - z) := by
        dsimp only [y]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm,
        inv_mul_cancel₀ hdist_pos.ne']
    have hmem : y ∈ S := ⟨hy_mem, hy_sp⟩
    rw [hS_ne] at hmem
    exact hmem

/-- On a closed convex subset `Θ` of a finite-dimensional Euclidean space, any nonnegative weighted
sum of Bregman divergences `x ↦ ∑ j, q j * B_g(x, pts j)` with at least one `q j₀ > 0` attains a
unique global minimum on `Θ`. -/
private theorem exists_unique_min_bregman_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hclosed : IsClosed Θ)
    {pts : Fin k → E} (hpts : ∀ j, pts j ∈ Θ)
    {q : Fin k → ℝ} (hq_nn : ∀ j, 0 ≤ q j) {j₀ : Fin k} (hq₀ : 0 < q j₀) :
    ∃ xstar ∈ Θ,
      (∀ y ∈ Θ, ∑ j, q j * bregmanDiv g gradg xstar (pts j) ≤
        ∑ j, q j * bregmanDiv g gradg y (pts j)) ∧
      (∀ y ∈ Θ, ∑ j, q j * bregmanDiv g gradg y (pts j) ≤
        ∑ j, q j * bregmanDiv g gradg xstar (pts j) → y = xstar) := by
  let f : E → ℝ := fun x => ∑ j, q j * bregmanDiv g gradg x (pts j)
  let C : ℝ := f (pts j₀) / q j₀
  obtain ⟨R, hR_pos, hsub⟩ := bregman_sublevel_bounded_of_isClosed hg hclosed (hpts j₀) C
  let K : Set E := Θ ∩ Metric.closedBall (pts j₀) R
  have hK_cpt : IsCompact K := (isCompact_closedBall (pts j₀) R).inter_left hclosed
  have hK_ne : K.Nonempty := ⟨pts j₀, hpts j₀, Metric.mem_closedBall_self hR_pos.le⟩
  have hf_cont : ContinuousOn f Θ := by
    have hsum : ∀ s : Finset (Fin k),
        ContinuousOn (fun x => ∑ j ∈ s, q j * bregmanDiv g gradg x (pts j)) Θ := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (continuousOn_const.mul (bregmanDiv_continuousOn_left hg (pts j))).add ih
    exact hsum Finset.univ
  obtain ⟨xstar, hxstar_K, hxstar_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne (hf_cont.mono Set.inter_subset_left)
  have hxstar_Θ : xstar ∈ Θ := hxstar_K.1
  have hglob : ∀ y ∈ Θ, f xstar ≤ f y := fun y hy => by
    by_cases hyK : y ∈ K
    · exact hxstar_min hyK
    · have hle_z : f xstar ≤ f (pts j₀) :=
        hxstar_min ⟨hpts j₀, Metric.mem_closedBall_self hR_pos.le⟩
      have hBy_gt : C < bregmanDiv g gradg y (pts j₀) := by
        by_contra hleC
        push Not at hleC
        exact hyK ⟨hy, hsub y hy hleC⟩
      have hterm_le : q j₀ * bregmanDiv g gradg y (pts j₀) ≤ f y :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hq_nn j)
          (bregmanDiv_nonneg hg hy (hpts j))) (Finset.mem_univ j₀)
      have hfz_lt : f (pts j₀) < q j₀ * bregmanDiv g gradg y (pts j₀) := by
        have := mul_lt_mul_of_pos_left hBy_gt hq₀
        dsimp only [C] at this
        rwa [mul_div_cancel₀ _ hq₀.ne'] at this
      linarith
  have hf_sc : StrictConvexOn ℝ Θ f := by
    refine ⟨hg.convex, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab => ?_⟩
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hc := (bregmanDiv_strictConvexOn_left hg (pts j)).convexOn.2 hx₁ hx₂ ha.le hb.le hab
      simp only [smul_eq_mul] at hc
      linarith [mul_le_mul_of_nonneg_left hc (hq_nn j)]
    · have hsc := (bregmanDiv_strictConvexOn_left hg (pts j₀)).2 hx₁ hx₂ hne ha hb hab
      simp only [smul_eq_mul] at hsc
      linarith [mul_lt_mul_of_pos_left hsc hq₀]
  have huniq : ∀ y ∈ Θ, f y ≤ f xstar → y = xstar := fun y hy hle => by
    by_contra hne
    let xm := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar
    have hxm : xm ∈ Θ := hg.convex hy hxstar_Θ (by norm_num) (by norm_num) (by norm_num)
    have hlt := hf_sc.2 hy hxstar_Θ hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have hg_xm := hglob xm hxm
    dsimp only [xm] at hg_xm
    linarith
  exact ⟨xstar, hxstar_Θ, hglob, huniq⟩

/-- Positive two-point Bregman separation whenever the Bregman generator extends to `closure Θ`
in a finite-dimensional real inner product space: for distinct `θ₁, θ₂ ∈ Θ`,
`inf_{y ∈ Θ} (B_g(y, θ₁) + B_g(y, θ₂)) > 0`. -/
theorem bregman_sum_pos_of_closure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg_cl : IsBregmanGenerator (closure Θ) g gradg)
    {θ₁ θ₂ : E} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ) (hne : θ₁ ≠ θ₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Θ, c ≤ bregmanDiv g gradg y θ₁ + bregmanDiv g gradg y θ₂ := by
  let pts : Fin 2 → E := ![θ₁, θ₂]
  let q : Fin 2 → ℝ := ![1, 1]
  have hpts : ∀ j : Fin 2, pts j ∈ closure Θ := fun j => by
    fin_cases j
    · exact subset_closure h1
    · exact subset_closure h2
  have hq_nn : ∀ j : Fin 2, 0 ≤ q j := fun j => by fin_cases j <;> norm_num [q]
  have hq0 : 0 < q 0 := by norm_num [q]
  obtain ⟨xstar, hxstar_cl, hmin, _⟩ :=
    exists_unique_min_bregman_closed hg_cl isClosed_closure hpts hq_nn hq0
  have hsum_eq : ∀ y : E,
      ∑ j : Fin 2, q j * bregmanDiv g gradg y (pts j) =
        bregmanDiv g gradg y θ₁ + bregmanDiv g gradg y θ₂ := fun y => by
    simp [Fin.sum_univ_two, pts, q]
  refine ⟨bregmanDiv g gradg xstar θ₁ + bregmanDiv g gradg xstar θ₂, ?_, fun y hy => ?_⟩
  · have hnn1 := bregmanDiv_nonneg hg_cl hxstar_cl (subset_closure h1)
    have hnn2 := bregmanDiv_nonneg hg_cl hxstar_cl (subset_closure h2)
    by_cases hx1 : xstar = θ₁
    · subst hx1
      have hpos2 := bregmanDiv_pos_of_ne hg_cl (subset_closure h1) (subset_closure h2) hne
      linarith
    · have hpos1 := bregmanDiv_pos_of_ne hg_cl hxstar_cl (subset_closure h1) hx1
      linarith
  · have hm := hmin y (subset_closure hy)
    rwa [hsum_eq xstar, hsum_eq y] at hm

/-- **Lemma D.2 (`lem:non-const_estim`, closed convex Bregman case)**: on any **closed** convex
domain `Θ ⊆ E` (`[FiniteDimensional ℝ E]`) with a Bregman divergence loss `B_g`, if
`p(θ₁, a₁) p(θ₂, a₂) ≠ p(θ₂, a₁) p(θ₁, a₂)` for some `θ₁, θ₂ ∈ Θ` and outcomes `a₁, a₂`, then
there exists an admissible `Θ`-valued estimator `est` with `est a₁ ≠ est a₂`. -/
theorem exists_admissible_ne_of_nonproportional_closed {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype A]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hclosed : IsClosed Θ)
    {p : E → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {a₁ a₂ : A} {θ₁ θ₂ : E} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hdet : p θ₁ a₁ * p θ₂ a₂ ≠ p θ₂ a₁ * p θ₁ a₂) :
    ∃ est : A → E, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ := by
  classical
  have hθ_ne : θ₁ ≠ θ₂ := fun heq => hdet (by rw [heq, mul_comm])
  -- WLOG `0 < p u₁ a₁`
  suffices hmain : ∀ (u₁ u₂ : E), u₁ ∈ Θ → u₂ ∈ Θ → u₁ ≠ u₂ → 0 < p u₁ a₁ →
      p u₁ a₁ * p u₂ a₂ ≠ p u₂ a₁ * p u₁ a₂ →
      ∃ est : A → E, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ by
    by_cases hp11 : 0 < p θ₁ a₁
    · exact hmain θ₁ θ₂ h1 h2 hθ_ne hp11 hdet
    · have hp11_0 : p θ₁ a₁ = 0 := le_antisymm (not_lt.mp hp11) (hp_nn θ₁ h1 a₁)
      have hp21_ne : p θ₂ a₁ ≠ 0 := fun h0 => by simp [hp11_0, h0] at hdet
      have hp21_pos : 0 < p θ₂ a₁ := lt_of_le_of_ne (hp_nn θ₂ h2 a₁) (Ne.symm hp21_ne)
      exact hmain θ₂ θ₁ h2 h1 hθ_ne.symm hp21_pos (fun h => hdet (by linarith))
  intro u₁ u₂ hu₁ hu₂ hu_ne hp11_pos hdet'
  let active : Finset A := Finset.univ.filter fun a => ∃ θ ∈ Θ, 0 < p θ a
  let extra : Finset A := active.filter fun a => p u₁ a = 0 ∧ p u₂ a = 0
  let eExtra : Fin extra.card ≃ {a : A // a ∈ extra} := (extra.equivFin).symm
  let k : ℕ := 2 + extra.card
  let extraPt : {a : A // a ∈ extra} → E := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose
  have hextraPt_spec : ∀ a : {a : A // a ∈ extra},
      extraPt a ∈ Θ ∧ 0 < p (extraPt a) a.1 := fun a =>
    ((Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2).choose_spec
  let pts : Fin k → E := fun j =>
    if hj0 : j.1 = 0 then u₁
    else if hj1 : j.1 = 1 then u₂
    else extraPt (eExtra ⟨j.1 - 2, by omega⟩)
  have hpts_mem : ∀ j : Fin k, pts j ∈ Θ := fun j => by
    dsimp only [pts]; split_ifs
    · exact hu₁
    · exact hu₂
    · exact (hextraPt_spec _).1
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hpts0 : pts j0 = u₁ := by simp [pts, j0]
  have hpts1 : pts j1 = u₂ := by simp [pts, j1]
  have hact_ex : ∀ a ∈ active, ∃ j : Fin k, 0 < p (pts j) a := by
    intro a ha
    by_cases hp1 : 0 < p u₁ a
    · exact ⟨j0, by simpa [hpts0] using hp1⟩
    · by_cases hp2 : 0 < p u₂ a
      · exact ⟨j1, by simpa [hpts1] using hp2⟩
      · have hex : a ∈ extra := Finset.mem_filter.mpr ⟨ha,
          le_antisymm (not_lt.mp hp1) (hp_nn u₁ hu₁ a),
          le_antisymm (not_lt.mp hp2) (hp_nn u₂ hu₂ a)⟩
        let idx := eExtra.symm ⟨a, hex⟩
        refine ⟨⟨2 + idx.1, by omega⟩, ?_⟩
        have hpt : pts ⟨2 + idx.1, by omega⟩ = extraPt ⟨a, hex⟩ := by
          simp only [pts]
          have hne0 : 2 + idx.1 ≠ 0 := by omega
          have hne1 : 2 + idx.1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have hfin : (⟨2 + idx.1 - 2, by omega⟩ : Fin extra.card) = idx := by ext; simp
          rw [hfin, Equiv.apply_symm_apply]
        rw [hpt]
        exact (hextraPt_spec ⟨a, hex⟩).2
  have ha₁_act : a₁ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hp11_pos⟩
  have ha₂_act : a₂ ∈ active := by
    by_cases hp12 : 0 < p u₁ a₂
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hp12⟩
    · have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_ne : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, hu₂,
        lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hp22_ne)⟩
  -- Two-point minimizer `ψ t` for `t ∈ [0, 1]`
  let twoPts : Fin 2 → E := ![u₁, u₂]
  have htwoPts : ∀ j : Fin 2, twoPts j ∈ Θ := fun j => by fin_cases j <;> simp [twoPts, hu₁, hu₂]
  have hψ_ex : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      ∃ xstar ∈ Θ,
        (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg xstar u₁ + t * bregmanDiv g gradg xstar u₂ ≤
          (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂) ∧
        (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂ ≤
          (1 - t) * bregmanDiv g gradg xstar u₁ + t * bregmanDiv g gradg xstar u₂ →
          y = xstar) := fun t ht => by
    let q : Fin 2 → ℝ := ![1 - t, t]
    have hq_nn : ∀ j : Fin 2, 0 ≤ q j := fun j => by
      fin_cases j
      · exact sub_nonneg.mpr ht.2
      · exact ht.1
    have hpos_j : ∃ j₀ : Fin 2, 0 < q j₀ := by
      by_cases ht0 : t = 0
      · exact ⟨0, by simp [q, ht0]⟩
      · exact ⟨1, by simpa [q] using lt_of_le_of_ne ht.1 (Ne.symm ht0)⟩
    obtain ⟨j₀, hj₀⟩ := hpos_j
    obtain ⟨xstar, hxstar_mem, hmin, huniq⟩ :=
      exists_unique_min_bregman_closed hg hclosed htwoPts hq_nn hj₀
    refine ⟨xstar, hxstar_mem, fun y hy => ?_, fun y hy => ?_⟩
    · simpa [q, twoPts, Fin.sum_univ_two] using hmin y hy
    · simpa [q, twoPts, Fin.sum_univ_two] using huniq y hy
  let ψ : ℝ → E := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hψ_ex t ht).choose else u₁
  have hψ_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ t ∈ Θ ∧
      (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg (ψ t) u₁ + t * bregmanDiv g gradg (ψ t) u₂ ≤
        (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg y u₁ + t * bregmanDiv g gradg y u₂ ≤
        (1 - t) * bregmanDiv g gradg (ψ t) u₁ + t * bregmanDiv g gradg (ψ t) u₂ →
        y = ψ t) := fun t ht => by
    simp only [ψ, ht, ↓reduceDIte]
    exact (hψ_ex t ht).choose_spec
  -- Compact ball `K₁` containing all `ψ t` (`t ∈ [0, 1/2]`) and `x*(a; s, δ)` (`p u₁ a > 0`)
  have hMB_ex : ∃ MB : ℝ, 0 < MB ∧ ∀ i j : Fin k, bregmanDiv g gradg (pts i) (pts j) ≤ MB := by
    refine ⟨(∑ i : Fin k, ∑ j : Fin k, bregmanDiv g gradg (pts i) (pts j)) + 1, ?_, fun i j => ?_⟩
    · have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, bregmanDiv g gradg (pts i) (pts j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          bregmanDiv_nonneg hg (hpts_mem i) (hpts_mem j)
      linarith
    · have h1 := Finset.single_le_sum (f := fun j' => bregmanDiv g gradg (pts i) (pts j'))
        (fun j' _ => bregmanDiv_nonneg hg (hpts_mem i) (hpts_mem j')) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun i' => ∑ j', bregmanDiv g gradg (pts i') (pts j'))
        (fun i' _ => Finset.sum_nonneg fun j' _ =>
          bregmanDiv_nonneg hg (hpts_mem i') (hpts_mem j')) (Finset.mem_univ i)
      linarith
  obtain ⟨MB, hMB_pos, hB_le_MB⟩ := hMB_ex
  have hpmax_ex : ∃ pmax : ℝ, 0 < pmax ∧ ∀ (j : Fin k) (a : A), p (pts j) a ≤ pmax := by
    refine ⟨(∑ j : Fin k, ∑ a : A, p (pts j) a) + 1, ?_, fun j a => ?_⟩
    · have hnn : 0 ≤ ∑ j : Fin k, ∑ a : A, p (pts j) a :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => hp_nn (pts j) (hpts_mem j) a
      linarith
    · have h1 := Finset.single_le_sum (f := fun a' => p (pts j) a')
        (fun a' _ => hp_nn (pts j) (hpts_mem j) a') (Finset.mem_univ a)
      have h2 := Finset.single_le_sum (f := fun j' => ∑ a', p (pts j') a')
        (fun j' _ => Finset.sum_nonneg fun a' _ => hp_nn (pts j') (hpts_mem j') a')
        (Finset.mem_univ j)
      linarith
  obtain ⟨pmax, hpmax_pos, hp_le_pmax⟩ := hpmax_ex
  -- Choose `s : ℝ` (`W₁ = s`) separating the 2-point minimizers `x₁₀ ≠ x₂₀`
  have hs_ex : ∃ s : ℝ, 0 < s ∧
      let x₁₀ := ψ (s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁))
      let x₂₀ := ψ (s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂))
      x₁₀ ∈ Θ ∧ x₂₀ ∈ Θ ∧ x₁₀ ≠ x₂₀ ∧
      (∀ y ∈ Θ, p u₁ a₁ * bregmanDiv g gradg x₁₀ u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x₁₀ u₂ ≤
        p u₁ a₁ * bregmanDiv g gradg y u₁ + (s * p u₂ a₁) * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, p u₁ a₁ * bregmanDiv g gradg y u₁ + (s * p u₂ a₁) * bregmanDiv g gradg y u₂ ≤
        p u₁ a₁ * bregmanDiv g gradg x₁₀ u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x₁₀ u₂ →
        y = x₁₀) ∧
      (∀ y ∈ Θ, p u₁ a₂ * bregmanDiv g gradg x₂₀ u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x₂₀ u₂ ≤
        p u₁ a₂ * bregmanDiv g gradg y u₁ + (s * p u₂ a₂) * bregmanDiv g gradg y u₂) ∧
      (∀ y ∈ Θ, p u₁ a₂ * bregmanDiv g gradg y u₁ + (s * p u₂ a₂) * bregmanDiv g gradg y u₂ ≤
        p u₁ a₂ * bregmanDiv g gradg x₂₀ u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x₂₀ u₂ →
        y = x₂₀) := by
    by_cases hp12 : 0 < p u₁ a₂
    · by_cases hp21 : p u₂ a₁ = 0
      · -- `t₁ = 0`, `p u₂ a₂ > 0`, so `t₂ > 0`
        have hp22_pos : 0 < p u₂ a₂ := by
          have hne0 : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp21, h0] at hdet'
          exact lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hne0)
        refine ⟨1, zero_lt_one, ?_⟩
        have ht1_0 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) = 0 := by simp [hp21]
        have ht2_pos : 0 < (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) :=
          div_pos (by linarith) (by linarith)
        have ht2_lt1 : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        have ht1_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have ht2_Icc : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨ht2_pos.le, ht2_lt1.le⟩
        obtain ⟨hx1_mem, hmin1, huniq1⟩ := hψ_spec 0 ht1_Icc
        obtain ⟨hx2_mem, hmin2, huniq2⟩ := hψ_spec _ ht2_Icc
        have hψ0_eq : ψ 0 = u₁ :=
          (huniq1 u₁ hu₁ (by simp [bregmanDiv_self, bregmanDiv_nonneg hg hx1_mem hu₁])).symm
        have hψ2_ne : ψ ((1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂)) ≠ u₁ :=
          twoPoint_min_ne_left hg hu₁ hu₂ hu_ne ⟨ht2_pos, ht2_lt1⟩ hmin2
        refine ⟨by rw [ht1_0]; exact hx1_mem, hx2_mem, by rw [ht1_0, hψ0_eq]; exact hψ2_ne.symm,
          ?_, ?_, ?_, ?_⟩
        · intro y hy; rw [ht1_0, hψ0_eq]; rw [hp21]
          simp [mul_nonneg hp11_pos.le (bregmanDiv_nonneg hg hy hu₁)]
        · intro y hy hle; rw [ht1_0, hψ0_eq] at hle ⊢; rw [hp21] at hle
          simp only [mul_zero, zero_mul, add_zero] at hle
          have hB0 : bregmanDiv g gradg y u₁ ≤ 0 := by
            have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp11_pos).le
            simpa [bregmanDiv_self, hp11_pos.ne'] using this
          exact (bregmanDiv_eq_zero_iff hg hy hu₁).mp
            (le_antisymm hB0 (bregmanDiv_nonneg hg hy hu₁))
        · intro y hy
          have hS : 0 < p u₁ a₂ + p u₂ a₂ := by linarith
          have hm := mul_le_mul_of_nonneg_left (hmin2 y hy) hS.le
          rw [one_mul, mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
          simpa only [one_mul] using hm
        · intro y hy hle
          have hS : 0 < p u₁ a₂ + p u₂ a₂ := by linarith
          have hle' : p u₁ a₂ * bregmanDiv g gradg y u₁ + p u₂ a₂ * bregmanDiv g gradg y u₂ ≤
              p u₁ a₂ * bregmanDiv g gradg (ψ ((1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂))) u₁ +
                p u₂ a₂ * bregmanDiv g gradg
                  (ψ ((1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂))) u₂ := by
            simpa only [one_mul] using hle
          have hm := mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hS).le
          rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
          exact huniq2 y hy (by simpa only [one_mul] using hm)
      · by_cases hp22 : p u₂ a₂ = 0
        · -- Symmetric: `t₂ = 0`, `p u₂ a₁ > 0`, `t₁ > 0`
          have hp21_pos : 0 < p u₂ a₁ :=
            lt_of_le_of_ne (hp_nn u₂ hu₂ a₁) (Ne.symm hp21)
          refine ⟨1, zero_lt_one, ?_⟩
          have ht2_0 : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) = 0 := by simp [hp22]
          have ht1_pos : 0 < (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) :=
            div_pos (by linarith) (by linarith)
          have ht1_lt1 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) < 1 := by
            rw [div_lt_one (by linarith)]; linarith
          have ht2_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          have ht1_Icc : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨ht1_pos.le, ht1_lt1.le⟩
          obtain ⟨hx1_mem, hmin1, huniq1⟩ := hψ_spec _ ht1_Icc
          obtain ⟨hx2_mem, hmin2, huniq2⟩ := hψ_spec 0 ht2_Icc
          have hψ0_eq : ψ 0 = u₁ :=
            (huniq2 u₁ hu₁ (by simp [bregmanDiv_self, bregmanDiv_nonneg hg hx2_mem hu₁])).symm
          have hψ1_ne : ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁)) ≠ u₁ :=
            twoPoint_min_ne_left hg hu₁ hu₂ hu_ne ⟨ht1_pos, ht1_lt1⟩ hmin1
          refine ⟨hx1_mem, by rw [ht2_0]; exact hx2_mem, by rw [ht2_0, hψ0_eq]; exact hψ1_ne,
            ?_, ?_, ?_, ?_⟩
          · intro y hy
            have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith
            have hm := mul_le_mul_of_nonneg_left (hmin1 y hy) hS.le
            rw [one_mul, mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
            simpa only [one_mul] using hm
          · intro y hy hle
            have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith
            have hle' : p u₁ a₁ * bregmanDiv g gradg y u₁ + p u₂ a₁ * bregmanDiv g gradg y u₂ ≤
                p u₁ a₁ * bregmanDiv g gradg
                  (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₁ +
                  p u₂ a₁ * bregmanDiv g gradg
                    (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₂ := by
              simpa only [one_mul] using hle
            have hm := mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hS).le
            rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
            exact huniq1 y hy (by simpa only [one_mul] using hm)
          · intro y hy; rw [ht2_0, hψ0_eq]; rw [hp22]
            simp [mul_nonneg hp12.le (bregmanDiv_nonneg hg hy hu₁)]
          · intro y hy hle; rw [ht2_0, hψ0_eq] at hle ⊢; rw [hp22] at hle
            simp only [mul_zero, zero_mul, add_zero] at hle
            have hB0 : bregmanDiv g gradg y u₁ ≤ 0 := by
              have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp12).le
              simpa [bregmanDiv_self, hp12.ne'] using this
            exact (bregmanDiv_eq_zero_iff hg hy hu₁).mp
              (le_antisymm hB0 (bregmanDiv_nonneg hg hy hu₁))
        · -- Both `p u₂ a₁ > 0` and `p u₂ a₂ > 0`: use `exists_twoPoint_scale_ne`
          have hp21_pos : 0 < p u₂ a₁ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₁) (Ne.symm hp21)
          have hp22_pos : 0 < p u₂ a₂ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hp22)
          let r₁ : ℝ := p u₂ a₁ / p u₁ a₁
          let r₂ : ℝ := p u₂ a₂ / p u₁ a₂
          have hr₁_pos : 0 < r₁ := div_pos hp21_pos hp11_pos
          have hr₂_pos : 0 < r₂ := div_pos hp22_pos hp12
          have hr_ne : r₁ ≠ r₂ := fun heq => hdet' (by
            dsimp only [r₁, r₂] at heq
            field_simp [hp11_pos.ne', hp12.ne'] at heq
            linarith)
          obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := bregman_sublevel_bounded_of_isClosed hg hclosed hu₁
            (2 * bregmanDiv g gradg u₁ u₂)
          let K₀ : Set E := Θ ∩ Metric.closedBall u₁ R₀
          have hK₀_cpt : IsCompact K₀ := (isCompact_closedBall u₁ R₀).inter_left hclosed
          have hK₀_sub : K₀ ⊆ Θ := Set.inter_subset_left
          have hu₁_K₀ : u₁ ∈ K₀ := ⟨hu₁, Metric.mem_closedBall_self hR₀_pos.le⟩
          have hψ_K₀ : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ψ t ∈ K₀ := fun t ht => by
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
            obtain ⟨hmem, hmin, _⟩ := hψ_spec t ht_Icc
            have hle_u₁ := hmin u₁ hu₁
            rw [bregmanDiv_self, mul_zero, zero_add] at hle_u₁
            have h12 : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
            have hB_le : bregmanDiv g gradg (ψ t) u₁ ≤ 2 * bregmanDiv g gradg u₁ u₂ := by
              have hnn1 := bregmanDiv_nonneg hg hmem hu₁
              have hnn2 := bregmanDiv_nonneg hg hmem hu₂
              have h1' : (1 / 2 : ℝ) * bregmanDiv g gradg (ψ t) u₁ ≤
                  (1 - t) * bregmanDiv g gradg (ψ t) u₁ := mul_le_mul_of_nonneg_right h12 hnn1
              have h2' : 0 ≤ t * bregmanDiv g gradg (ψ t) u₂ := mul_nonneg ht.1 hnn2
              have h3' : t * bregmanDiv g gradg u₁ u₂ ≤ 1 * bregmanDiv g gradg u₁ u₂ :=
                mul_le_mul_of_nonneg_right (ht.2.trans (by norm_num)) (bregmanDiv_nonneg hg hu₁ hu₂)
              linarith
            exact ⟨hmem, hR₀_sub (ψ t) hmem hB_le⟩
          obtain ⟨s, hs_pos, ht1_mem, ht2_mem, hψ_ne⟩ := exists_twoPoint_scale_ne hg hu₁ hu₂ hu_ne
            hK₀_cpt hK₀_sub hu₁_K₀ ψ hψ_K₀
            (fun t ht y hy => (hψ_spec t ⟨ht.1, ht.2.trans (by norm_num)⟩).2.1 y hy)
            hr₁_pos hr₂_pos hr_ne
          have ht1_eq : s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁) = r₁ * s / (1 + r₁ * s) := by
            dsimp only [r₁]; field_simp [hp11_pos.ne']
          have ht2_eq : s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂) = r₂ * s / (1 + r₂ * s) := by
            dsimp only [r₂]; field_simp [hp12.ne']
          rw [← ht1_eq] at ht1_mem hψ_ne
          rw [← ht2_eq] at ht2_mem hψ_ne
          have ht1_Icc : s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨ht1_mem.1, ht1_mem.2.trans (by norm_num)⟩
          have ht2_Icc : s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨ht2_mem.1, ht2_mem.2.trans (by norm_num)⟩
          obtain ⟨hx1_mem, hmin1, huniq1⟩ := hψ_spec _ ht1_Icc
          obtain ⟨hx2_mem, hmin2, huniq2⟩ := hψ_spec _ ht2_Icc
          refine ⟨s, hs_pos, hx1_mem, hx2_mem, hψ_ne, ?_, ?_, ?_, ?_⟩
          · intro y hy
            have hS : 0 < p u₁ a₁ + s * p u₂ a₁ := by positivity
            have hm := mul_le_mul_of_nonneg_left (hmin1 y hy) hS.le
            rwa [mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
          · intro y hy hle
            have hS : 0 < p u₁ a₁ + s * p u₂ a₁ := by positivity
            have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hS).le
            rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
            exact huniq1 y hy hm
          · intro y hy
            have hS : 0 < p u₁ a₂ + s * p u₂ a₂ := by positivity
            have hm := mul_le_mul_of_nonneg_left (hmin2 y hy) hS.le
            rwa [mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
          · intro y hy hle
            have hS : 0 < p u₁ a₂ + s * p u₂ a₂ := by positivity
            have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hS).le
            rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
            exact huniq2 y hy hm
    · -- Case A: `p u₁ a₂ = 0`, so `p u₂ a₂ > 0`; `s = 1` gives `x₂₀ = u₂` and `x₁₀ = ψ(t₁) ≠ u₂`
      have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_pos : 0 < p u₂ a₂ := by
        have hne0 : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
        exact lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hne0)
      refine ⟨1, zero_lt_one, ?_⟩
      have ht1_nn : 0 ≤ (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) :=
        div_nonneg (mul_nonneg zero_le_one (hp_nn u₂ hu₂ a₁))
          (by linarith [hp_nn u₂ hu₂ a₁])
      have ht1_lt1 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) < 1 := by
        rw [div_lt_one (by linarith [hp_nn u₂ hu₂ a₁])]; linarith
      have ht1_Icc : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ht1_nn, ht1_lt1.le⟩
      have ht2_1 : (1 : ℝ) * p u₂ a₂ / (p u₁ a₂ + 1 * p u₂ a₂) = 1 := by
        rw [hp12_0, zero_add, one_mul, div_self hp22_pos.ne']
      have ht2_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      obtain ⟨hx1_mem, hmin1, huniq1⟩ := hψ_spec _ ht1_Icc
      obtain ⟨hx2_mem, hmin2, huniq2⟩ := hψ_spec 1 ht2_Icc
      have hψ1_eq : ψ 1 = u₂ :=
        (huniq2 u₂ hu₂ (by simp [bregmanDiv_self, bregmanDiv_nonneg hg hx2_mem hu₂])).symm
      have hψ1_ne_u₂ : ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁)) ≠ u₂ := by
        by_cases hp21 : p u₂ a₁ = 0
        · have ht1_0 : (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) = 0 := by simp [hp21]
          have h0_mem := (hψ_spec 0 ⟨le_rfl, zero_le_one⟩).1
          have h0_eq : ψ 0 = u₁ := ((hψ_spec 0 ⟨le_rfl, zero_le_one⟩).2.2 u₁ hu₁
            (by simp [bregmanDiv_self, bregmanDiv_nonneg hg h0_mem hu₁])).symm
          rw [ht1_0, h0_eq]; exact hu_ne
        · have hp21_pos : 0 < p u₂ a₁ := lt_of_le_of_ne (hp_nn u₂ hu₂ a₁) (Ne.symm hp21)
          have ht1_pos : 0 < (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) :=
            div_pos (by linarith) (by linarith)
          have h1sub_pos : 0 < 1 - (1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁) := by linarith
          refine twoPoint_min_ne_left hg hu₂ hu₁ hu_ne.symm ⟨h1sub_pos, by linarith⟩ ?_
          intro y hy
          have h := hmin1 y hy
          linarith
      refine ⟨hx1_mem, by rw [ht2_1]; exact hx2_mem, by rw [ht2_1, hψ1_eq]; exact hψ1_ne_u₂,
        ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith [hp_nn u₂ hu₂ a₁]
        have hm := mul_le_mul_of_nonneg_left (hmin1 y hy) hS.le
        rw [one_mul, mul_twoPoint_obj_eq hS.ne', mul_twoPoint_obj_eq hS.ne'] at hm
        simpa only [one_mul] using hm
      · intro y hy hle
        have hS : 0 < p u₁ a₁ + p u₂ a₁ := by linarith [hp_nn u₂ hu₂ a₁]
        have hle' : p u₁ a₁ * bregmanDiv g gradg y u₁ + p u₂ a₁ * bregmanDiv g gradg y u₂ ≤
            p u₁ a₁ * bregmanDiv g gradg
              (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₁ +
              p u₂ a₁ * bregmanDiv g gradg
                (ψ ((1 : ℝ) * p u₂ a₁ / (p u₁ a₁ + 1 * p u₂ a₁))) u₂ := by
          simpa only [one_mul] using hle
        have hm := mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hS).le
        rw [inv_mul_twoPoint_obj_eq hS.ne', inv_mul_twoPoint_obj_eq hS.ne'] at hm
        exact huniq1 y hy (by simpa only [one_mul] using hm)
      · intro y hy; rw [ht2_1, hψ1_eq]; rw [hp12_0]
        simp [mul_nonneg hp22_pos.le (bregmanDiv_nonneg hg hy hu₂)]
      · intro y hy hle; rw [ht2_1, hψ1_eq] at hle ⊢; rw [hp12_0] at hle
        simp only [zero_mul, one_mul, zero_add, bregmanDiv_self, mul_zero] at hle
        have hB0 : bregmanDiv g gradg y u₂ ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hp22_pos).le
          simpa [hp22_pos.ne'] using this
        exact (bregmanDiv_eq_zero_iff hg hy hu₂).mp
          (le_antisymm hB0 (bregmanDiv_nonneg hg hy hu₂))
  obtain ⟨s, hs_pos, hx₁₀_mem, hx₂₀_mem, hx_ne, hmin₁₀, huniq₁₀, hmin₂₀, huniq₂₀⟩ := hs_ex
  let x₁₀ : E := ψ (s * p u₂ a₁ / (p u₁ a₁ + s * p u₂ a₁))
  let x₂₀ : E := ψ (s * p u₂ a₂ / (p u₁ a₂ + s * p u₂ a₂))
  -- Bound the compact domain containing all minimizers for `a₁, a₂` when `δ ∈ (0, 1]`
  let tailFn : A → E → ℝ := fun a x =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), p (pts j) a * bregmanDiv g gradg x (pts j)
  have htail_nn : ∀ a, ∀ x ∈ Θ, 0 ≤ tailFn a x := fun a x hx =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp_nn (pts j) (hpts_mem j) a) (bregmanDiv_nonneg hg hx (hpts_mem j))
  -- Compact box containing `x*(a₁; δ)` and `x*(a₂; δ)` for `δ ∈ (0, 1]`
  have hK_a1_ex : ∃ K₁ : Set E, IsCompact K₁ ∧ K₁ ⊆ Θ ∧ x₁₀ ∈ K₁ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x ∈ Θ,
        (∀ y ∈ Θ, (p u₁ a₁ * bregmanDiv g gradg x u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x u₂) +
            δ * tailFn a₁ x ≤
          (p u₁ a₁ * bregmanDiv g gradg y u₁ + (s * p u₂ a₁) * bregmanDiv g gradg y u₂) +
            δ * tailFn a₁ y) →
        x ∈ K₁ := by
    let C₁ : ℝ := ((s + (k : ℝ)) * pmax * MB) / p u₁ a₁
    obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := bregman_sublevel_bounded_of_isClosed hg hclosed hu₁ C₁
    let K₁ : Set E := Θ ∩ Metric.closedBall u₁ (max R₁ (dist x₁₀ u₁))
    refine ⟨K₁, (isCompact_closedBall _ _).inter_left hclosed, Set.inter_subset_left,
      ⟨hx₁₀_mem, Metric.mem_closedBall.mpr (le_max_right _ _)⟩, fun δ hδ_pos hδ_le1 x hx hmin => ?_⟩
    have hle_u₁ := hmin u₁ hu₁
    have ht1 : (s * p u₂ a₁) * bregmanDiv g gradg u₁ u₂ ≤ s * pmax * MB := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hp_le_pmax j1 a₁) hs_pos.le)
        (hB_le_MB j0 j1) (bregmanDiv_nonneg hg hu₁ hu₂) (mul_nonneg hs_pos.le hpmax_pos.le)
      simpa [hpts0, hpts1] using this
    have ht2 : δ * tailFn a₁ u₁ ≤ (k : ℝ) * pmax * MB := by
      have hsum_le : tailFn a₁ u₁ ≤ (k : ℝ) * pmax * MB := by
        calc tailFn a₁ u₁ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), pmax * MB :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul (hp_le_pmax j a₁) (by simpa [hpts0] using hB_le_MB j0 j)
                  (bregmanDiv_nonneg hg hu₁ (hpts_mem j)) hpmax_pos.le
          _ ≤ ∑ _j : Fin k, pmax * MB :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg hpmax_pos.le hMB_pos.le)
          _ = (k : ℝ) * pmax * MB := by simp [mul_assoc]
      have h1 : δ * tailFn a₁ u₁ ≤ 1 * tailFn a₁ u₁ :=
        mul_le_mul_of_nonneg_right hδ_le1 (htail_nn a₁ u₁ hu₁)
      linarith
    have hlow : p u₁ a₁ * bregmanDiv g gradg x u₁ ≤
        (p u₁ a₁ * bregmanDiv g gradg x u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x u₂) +
          δ * tailFn a₁ x := by
      have h1 := mul_nonneg (mul_nonneg hs_pos.le (hp_nn u₂ hu₂ a₁)) (bregmanDiv_nonneg hg hx hu₂)
      have h2 := mul_nonneg hδ_pos.le (htail_nn a₁ x hx)
      linarith
    have hB_le_C₁ : bregmanDiv g gradg x u₁ ≤ C₁ := by
      have hmul_le : p u₁ a₁ * bregmanDiv g gradg x u₁ ≤ (s + (k : ℝ)) * pmax * MB := by
        simp only [bregmanDiv_self, mul_zero, zero_add] at hle_u₁
        linarith
      have := mul_le_mul_of_nonneg_left hmul_le (inv_pos.mpr hp11_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hp11_pos.ne', one_mul] at this
      simpa [C₁, div_eq_mul_inv, mul_comm] using this
    exact ⟨hx, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR₁_sub x hx hB_le_C₁)).trans
      (le_max_left _ _))⟩
  obtain ⟨K₁, hK₁_cpt, hK₁_sub, hx₁₀_K₁, hx₁_in_K₁⟩ := hK_a1_ex
  have hK_a2_ex : ∃ K₂ : Set E, IsCompact K₂ ∧ K₂ ⊆ Θ ∧ x₂₀ ∈ K₂ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x ∈ Θ,
        (∀ y ∈ Θ, (p u₁ a₂ * bregmanDiv g gradg x u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x u₂) +
            δ * tailFn a₂ x ≤
          (p u₁ a₂ * bregmanDiv g gradg y u₁ + (s * p u₂ a₂) * bregmanDiv g gradg y u₂) +
            δ * tailFn a₂ y) →
        x ∈ K₂ := by
    by_cases hp12 : 0 < p u₁ a₂
    · let C₂ : ℝ := ((s + (k : ℝ)) * pmax * MB) / p u₁ a₂
      obtain ⟨R₂, hR₂_pos, hR₂_sub⟩ := bregman_sublevel_bounded_of_isClosed hg hclosed hu₁ C₂
      let K₂ : Set E := Θ ∩ Metric.closedBall u₁ (max R₂ (dist x₂₀ u₁))
      refine ⟨K₂, (isCompact_closedBall _ _).inter_left hclosed, Set.inter_subset_left,
        ⟨hx₂₀_mem, Metric.mem_closedBall.mpr (le_max_right _ _)⟩,
        fun δ hδ_pos hδ_le1 x hx hmin => ?_⟩
      have hle_u₁ := hmin u₁ hu₁
      have ht1 : (s * p u₂ a₂) * bregmanDiv g gradg u₁ u₂ ≤ s * pmax * MB := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left (hp_le_pmax j1 a₂) hs_pos.le)
          (hB_le_MB j0 j1) (bregmanDiv_nonneg hg hu₁ hu₂) (mul_nonneg hs_pos.le hpmax_pos.le)
        simpa [hpts0, hpts1] using this
      have ht2 : δ * tailFn a₂ u₁ ≤ (k : ℝ) * pmax * MB := by
        have hsum_le : tailFn a₂ u₁ ≤ (k : ℝ) * pmax * MB := by
          calc tailFn a₂ u₁ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), pmax * MB :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul (hp_le_pmax j a₂) (by simpa [hpts0] using hB_le_MB j0 j)
                    (bregmanDiv_nonneg hg hu₁ (hpts_mem j)) hpmax_pos.le
            _ ≤ ∑ _j : Fin k, pmax * MB :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => mul_nonneg hpmax_pos.le hMB_pos.le)
            _ = (k : ℝ) * pmax * MB := by simp [mul_assoc]
        have h1 : δ * tailFn a₂ u₁ ≤ 1 * tailFn a₂ u₁ :=
          mul_le_mul_of_nonneg_right hδ_le1 (htail_nn a₂ u₁ hu₁)
        linarith
      have hlow : p u₁ a₂ * bregmanDiv g gradg x u₁ ≤
          (p u₁ a₂ * bregmanDiv g gradg x u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x u₂) +
            δ * tailFn a₂ x := by
        have h1 := mul_nonneg (mul_nonneg hs_pos.le (hp_nn u₂ hu₂ a₂)) (bregmanDiv_nonneg hg hx hu₂)
        have h2 := mul_nonneg hδ_pos.le (htail_nn a₂ x hx)
        linarith
      have hB_le_C₂ : bregmanDiv g gradg x u₁ ≤ C₂ := by
        have hmul_le : p u₁ a₂ * bregmanDiv g gradg x u₁ ≤ (s + (k : ℝ)) * pmax * MB := by
          simp only [bregmanDiv_self, mul_zero, zero_add] at hle_u₁
          linarith
        have := mul_le_mul_of_nonneg_left hmul_le (inv_pos.mpr hp12).le
        rw [← mul_assoc, inv_mul_cancel₀ hp12.ne', one_mul] at this
        simpa [C₂, div_eq_mul_inv, mul_comm] using this
      exact ⟨hx, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR₂_sub x hx hB_le_C₂)).trans
        (le_max_left _ _))⟩
    · have hp12_0 : p u₁ a₂ = 0 := le_antisymm (not_lt.mp hp12) (hp_nn u₁ hu₁ a₂)
      have hp22_pos : 0 < p u₂ a₂ := by
        have hne0 : p u₂ a₂ ≠ 0 := fun h0 => by simp [hp12_0, h0] at hdet'
        exact lt_of_le_of_ne (hp_nn u₂ hu₂ a₂) (Ne.symm hne0)
      let C₂ : ℝ := ((k : ℝ) * pmax * MB) / (s * p u₂ a₂)
      obtain ⟨R₂, hR₂_pos, hR₂_sub⟩ := bregman_sublevel_bounded_of_isClosed hg hclosed hu₂ C₂
      let K₂ : Set E := Θ ∩ Metric.closedBall u₂ (max R₂ (dist x₂₀ u₂))
      refine ⟨K₂, (isCompact_closedBall _ _).inter_left hclosed, Set.inter_subset_left,
        ⟨hx₂₀_mem, Metric.mem_closedBall.mpr (le_max_right _ _)⟩,
        fun δ hδ_pos hδ_le1 x hx hmin => ?_⟩
      have hle_u₂ := hmin u₂ hu₂
      have ht2 : δ * tailFn a₂ u₂ ≤ (k : ℝ) * pmax * MB := by
        have hsum_le : tailFn a₂ u₂ ≤ (k : ℝ) * pmax * MB := by
          calc tailFn a₂ u₂ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1), pmax * MB :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul (hp_le_pmax j a₂) (by simpa [hpts1] using hB_le_MB j1 j)
                    (bregmanDiv_nonneg hg hu₂ (hpts_mem j)) hpmax_pos.le
            _ ≤ ∑ _j : Fin k, pmax * MB :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => mul_nonneg hpmax_pos.le hMB_pos.le)
            _ = (k : ℝ) * pmax * MB := by simp [mul_assoc]
        have h1 : δ * tailFn a₂ u₂ ≤ 1 * tailFn a₂ u₂ :=
          mul_le_mul_of_nonneg_right hδ_le1 (htail_nn a₂ u₂ hu₂)
        linarith
      have hlow : (s * p u₂ a₂) * bregmanDiv g gradg x u₂ ≤
          (p u₁ a₂ * bregmanDiv g gradg x u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x u₂) +
            δ * tailFn a₂ x := by
        have h1 := mul_nonneg (hp_nn u₁ hu₁ a₂) (bregmanDiv_nonneg hg hx hu₁)
        have h2 := mul_nonneg hδ_pos.le (htail_nn a₂ x hx)
        linarith
      have hs2_pos : 0 < s * p u₂ a₂ := mul_pos hs_pos hp22_pos
      have hB_le_C₂ : bregmanDiv g gradg x u₂ ≤ C₂ := by
        have hmul_le : (s * p u₂ a₂) * bregmanDiv g gradg x u₂ ≤ (k : ℝ) * pmax * MB := by
          simp only [hp12_0, zero_mul, zero_add, bregmanDiv_self, mul_zero] at hle_u₂
          have h2 := mul_nonneg hδ_pos.le (htail_nn a₂ x hx)
          linarith
        have := mul_le_mul_of_nonneg_left hmul_le (inv_pos.mpr hs2_pos).le
        rw [← mul_assoc, inv_mul_cancel₀ hs2_pos.ne', one_mul] at this
        simpa [C₂, div_eq_mul_inv, mul_comm] using this
      exact ⟨hx, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR₂_sub x hx hB_le_C₂)).trans
        (le_max_left _ _))⟩
  obtain ⟨K₂, hK₂_cpt, hK₂_sub, hx₂₀_K₂, hx₂_in_K₂⟩ := hK_a2_ex
  have hε_sep : 0 < dist x₁₀ x₂₀ / 2 := half_pos (dist_pos.mpr hx_ne)
  have hf₀₁_cont : ContinuousOn (fun x =>
      p u₁ a₁ * bregmanDiv g gradg x u₁ + (s * p u₂ a₁) * bregmanDiv g gradg x u₂) K₁ :=
    ((continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₁).mono hK₁_sub)).add
      (continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₂).mono hK₁_sub)))
  have hf₀₂_cont : ContinuousOn (fun x =>
      p u₁ a₂ * bregmanDiv g gradg x u₁ + (s * p u₂ a₂) * bregmanDiv g gradg x u₂) K₂ :=
    ((continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₁).mono hK₂_sub)).add
      (continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u₂).mono hK₂_sub)))
  obtain ⟨δ₁, hδ₁_pos, hclose₁⟩ := argmin_close_of_perturbation hK₁_cpt hf₀₁_cont
    (fun x hx => htail_nn a₁ x (hK₁_sub hx)) hx₁₀_K₁
    (fun y hy => hmin₁₀ y (hK₁_sub hy)) (fun y hy => huniq₁₀ y (hK₁_sub hy)) hε_sep
  obtain ⟨δ₂, hδ₂_pos, hclose₂⟩ := argmin_close_of_perturbation hK₂_cpt hf₀₂_cont
    (fun x hx => htail_nn a₂ x (hK₂_sub hx)) hx₂₀_K₂
    (fun y hy => hmin₂₀ y (hK₂_sub hy)) (fun y hy => huniq₂₀ y (hK₂_sub hy)) hε_sep
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le1' : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le2' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let W : Fin k → ℝ := fun j =>
    if j.1 = 0 then 1 else if j.1 = 1 then s else δ
  have hW_pos : ∀ j : Fin k, 0 < W j := fun j => by
    dsimp only [W]; split_ifs
    · exact zero_lt_one
    · exact hs_pos
    · exact hδ_pos
  have hsum_split : ∀ (a : A) (x : E),
      ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg x (pts j) =
        (p u₁ a * bregmanDiv g gradg x u₁ + (s * p u₂ a) * bregmanDiv g gradg x u₂) +
          δ * tailFn a x := fun a x => by
    have hpart : Finset.univ = ({j0, j1} : Finset (Fin k)) ∪
        Finset.univ.filter (fun j : Fin k => 2 ≤ j.1) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : j.1 = 0
      · left; left; exact Fin.ext h0
      · by_cases h1' : j.1 = 1
        · left; right; exact Fin.ext h1'
        · right; omega
    have hdisj : Disjoint ({j0, j1} : Finset (Fin k))
        (Finset.univ.filter (fun j : Fin k => 2 ≤ j.1)) := by
      rw [Finset.disjoint_left]
      intro j hj h2'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2'
      rcases hj with rfl | rfl <;> simp [j0, j1] at h2'
    have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_pair hj01]
    have hW0 : W j0 = 1 := by simp [W, j0]
    have hW1 : W j1 = s := by simp [W, j1]
    rw [hW0, hW1, hpts0, hpts1, one_mul]
    have htail_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin k => 2 ≤ j.1),
        (W j * p (pts j) a) * bregmanDiv g gradg x (pts j) = δ * tailFn a x := by
      dsimp only [tailFn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hWj : W j = δ := by
        dsimp only [W]; split_ifs <;> first | omega | rfl
      rw [hWj]; ring
    rw [htail_eq]
  have hopt_act : ∀ a ∈ active, ∃ xstar ∈ Θ,
      (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j)) ∧
      (∀ y ∈ Θ, ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg y (pts j) ≤
        ∑ j : Fin k, (W j * p (pts j) a) * bregmanDiv g gradg xstar (pts j) → y = xstar) := by
    intro a ha
    obtain ⟨j₀, hj₀_pos⟩ := hact_ex a ha
    exact exists_unique_min_bregman_closed hg hclosed hpts_mem
      (fun j => mul_nonneg (hW_pos j).le (hp_nn (pts j) (hpts_mem j) a))
      (mul_pos (hW_pos j₀) hj₀_pos)
  let est : A → E := fun a => if ha : a ∈ active then (hopt_act a ha).choose else u₁
  have hest_mem : ∀ a, est a ∈ Θ := fun a => by
    dsimp only [est]; split_ifs with ha
    · exact (hopt_act a ha).choose_spec.1
    · exact hu₁
  have hadm : IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est :=
    admissible_of_unique_active_min' hp_nn hpts_mem hW_pos hest_mem
      (fun a ha y hy => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simpa only [est, ha', ↓reduceDIte] using (hopt_act a ha').choose_spec.2.1 y hy)
      (fun a ha y hy hle => by
        have ha' : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        simp only [est, ha', ↓reduceDIte] at hle ⊢
        exact (hopt_act a ha').choose_spec.2.2 y hy hle)
  have hne_est : est a₁ ≠ est a₂ := by
    have he1_spec := (hopt_act a₁ ha₁_act).choose_spec.2.1
    have he2_spec := (hopt_act a₂ ha₂_act).choose_spec.2.1
    have hmin1_sp : ∀ y ∈ Θ,
        (p u₁ a₁ * bregmanDiv g gradg (est a₁) u₁ +
            (s * p u₂ a₁) * bregmanDiv g gradg (est a₁) u₂) + δ * tailFn a₁ (est a₁) ≤
          (p u₁ a₁ * bregmanDiv g gradg y u₁ +
            (s * p u₂ a₁) * bregmanDiv g gradg y u₂) + δ * tailFn a₁ y := fun y hy => by
      simpa only [est, ha₁_act, ↓reduceDIte, hsum_split] using he1_spec y hy
    have hmin2_sp : ∀ y ∈ Θ,
        (p u₁ a₂ * bregmanDiv g gradg (est a₂) u₁ +
            (s * p u₂ a₂) * bregmanDiv g gradg (est a₂) u₂) + δ * tailFn a₂ (est a₂) ≤
          (p u₁ a₂ * bregmanDiv g gradg y u₁ +
            (s * p u₂ a₂) * bregmanDiv g gradg y u₂) + δ * tailFn a₂ y := fun y hy => by
      simpa only [est, ha₂_act, ↓reduceDIte, hsum_split] using he2_spec y hy
    have he1_K₁ : est a₁ ∈ K₁ := hx₁_in_K₁ δ hδ_pos hδ_le1 (est a₁) (hest_mem a₁) hmin1_sp
    have he2_K₂ : est a₂ ∈ K₂ := hx₂_in_K₂ δ hδ_pos hδ_le1 (est a₂) (hest_mem a₂) hmin2_sp
    have hd1 : dist (est a₁) x₁₀ < dist x₁₀ x₂₀ / 2 :=
      hclose₁ δ hδ_pos hδ_le1' (est a₁) he1_K₁ fun y hy => hmin1_sp y (hK₁_sub hy)
    have hd2 : dist (est a₂) x₂₀ < dist x₁₀ x₂₀ / 2 :=
      hclose₂ δ hδ_pos hδ_le2' (est a₂) he2_K₂ fun y hy => hmin2_sp y (hK₂_sub hy)
    intro heq
    have htri := dist_triangle x₁₀ (est a₁) x₂₀
    rw [heq] at hd1 htri
    rw [dist_comm x₁₀ (est a₂)] at htri
    linarith
  exact ⟨est, hadm, hne_est⟩

/-- **Lemma D.2 (`lem:non-const_estim`, open or closed convex Bregman case)**: on any open or
closed convex domain `Θ ⊆ E` (`[FiniteDimensional ℝ E]`) with a Bregman divergence loss `B_g`,
if `p(θ₁, a₁) p(θ₂, a₂) ≠ p(θ₂, a₁) p(θ₁, a₂)` for some `θ₁, θ₂ ∈ Θ` and outcomes `a₁, a₂`,
then there exists an admissible `Θ`-valued estimator `est` with `est a₁ ≠ est a₂`. -/
theorem exists_admissible_ne_of_nonproportional {E A : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype A]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hΘ_oc : IsOpen Θ ∨ IsClosed Θ)
    {p : E → A → ℝ} (hp_nn : ∀ θ ∈ Θ, ∀ a, 0 ≤ p θ a)
    {a₁ a₂ : A} {θ₁ θ₂ : E} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hdet : p θ₁ a₁ * p θ₂ a₂ ≠ p θ₂ a₁ * p θ₁ a₂) :
    ∃ est : A → E, IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est a₁ ≠ est a₂ := by
  rcases hΘ_oc with hopen | hclosed
  · exact exists_admissible_ne_of_nonproportional_open hg hopen hp_nn h1 h2 hdet
  · exact exists_admissible_ne_of_nonproportional_closed hg hclosed hp_nn h1 h2 hdet

end Papers.arxiv_2205_14142
