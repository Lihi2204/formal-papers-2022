module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose I. Caiza, Ian Walter, Jitesh H.
   Panchal, Junjie Qin, Philip E. Pare, "Optimal Ordering Policies for Multi-Echelon Supply
   Networks", arXiv:2209.04789 (v1), https://arxiv.org/abs/2209.04789. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Partial Convex Minimization, Newsvendor Penalty, and Bellman Recursion

This module formalizes Appendix Proposition 2, interval clamping,
the piecewise-linear shortage/holding penalty and its off-origin derivative, the multi-stage
inventory state trajectory and constraint-invariance property
(`\eqref{eq:DP_Algorithm_3}`–`\eqref{eq:DP_Algorithm_5}`), and the finite-horizon Bellman dynamic
programming recursion (`\eqref{eq:DP_Algorithm_1}`–`\eqref{eq:threshold}`) of Caiza, Walter,
Panchal, Qin, and Paré (`arXiv:2209.04789v1`):

1. **Partial minimization of convex functions (`convexOn_sInf_fiber`)**: infimizing a convex joint
   objective `J : E₁ × E₂ → ℝ` over nonempty fibers `S x` of a convex joint feasible set
   `C = {(x, y) | x ∈ X ∧ y ∈ S x}` yields a convex marginal value function on every convex subset
   of `X` where the infimum is bounded below, together with unconditional lower-boundedness of
   real-valued convex functions on compact intervals (`convexOn_bddBelow_Icc`).
2. **Clamping and newsvendor shortage/holding penalty**: interval projection `clampInterval`,
   piecewise-linear penalty `newsvendorPenalty`, convexity, Lipschitz continuity, and off-kink
   derivative `newsvendorDeriv` (`hasDerivAt_newsvendorPenalty`).
3. **Bellman recursion and trajectory invariance**: joint feasibility `bellmanFeasible`,
   state-action cost-to-go `stateActionCost` (`Q_i^k`), backward Bellman cost-to-go
   `bellmanCostToGo` (`J_i^k`), clamped threshold policy `optimalRequestOfThreshold`, and
   multi-stage state-bound invariance `inventoryTrajectory_mem_Icc`.

## Main declarations

* `Papers.arxiv_2209_04789.convexOn_sInf_fiber`,
  `Papers.arxiv_2209_04789.convexOn_bddBelow_Icc`,
  `Papers.arxiv_2209_04789.exists_convexOn_sInf_fiber_witness`,
  `Papers.arxiv_2209_04789.exists_not_convexOn_sInf_fiber_nonconvex`.
* `Papers.arxiv_2209_04789.clampInterval`,
  `Papers.arxiv_2209_04789.newsvendorPenalty`,
  `Papers.arxiv_2209_04789.newsvendorDeriv`,
  `Papers.arxiv_2209_04789.convexOn_newsvendorPenalty`,
  `Papers.arxiv_2209_04789.lipschitzWith_newsvendorPenalty`,
  `Papers.arxiv_2209_04789.hasDerivAt_newsvendorPenalty`.
* `Papers.arxiv_2209_04789.bellmanFeasible`,
  `Papers.arxiv_2209_04789.stateActionCost`,
  `Papers.arxiv_2209_04789.bellmanCostToGo`,
  `Papers.arxiv_2209_04789.optimalRequestOfThreshold`,
  `Papers.arxiv_2209_04789.inventoryTrajectory`,
  `Papers.arxiv_2209_04789.inventoryTrajectory_mem_Icc`.

## Source correspondence

* `\label{prop:convex_general}` (Appendix, `main.tex` lines 1169–1186): `convexOn_sInf_fiber`.
* `\eqref{eq:DP_Algorithm_3}`–`\eqref{eq:DP_Algorithm_5}` (Section III, `main.tex` lines 583–617):
  `inventoryTrajectory`, `inventoryTrajectory_mem_Icc`.
* `\eqref{eq:DP_Algorithm_1}`–`\eqref{eq:threshold}` (Section III, `main.tex` lines 598–682):
  `newsvendorPenalty`, `newsvendorDeriv`, `clampInterval`, `bellmanFeasible`, `stateActionCost`,
  `bellmanCostToGo`, `optimalRequestOfThreshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_04789

open Filter MeasureTheory Set

/-! ### 1. Partial Convex Minimization (`prop:convex_general`) -/

section PartialMin

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- **Partial minimization of a convex function.**
If `C = {(x, y) | x ∈ X ∧ y ∈ S x}` is convex in `E₁ × E₂`, `J : E₁ × E₂ → ℝ` is convex on `C`,
and `A ⊆ X` is a convex subset on which each fiber `S x` is nonempty and `J (x, ·)` is bounded
below on `S x`, then `x ↦ sInf ((fun y ↦ J (x, y)) '' S x)` is convex on `A`. -/
theorem convexOn_sInf_fiber {X A : Set E₁} {S : E₁ → Set E₂} {J : E₁ × E₂ → ℝ}
    (hC : Convex ℝ {p : E₁ × E₂ | p.1 ∈ X ∧ p.2 ∈ S p.1})
    (hJ : ConvexOn ℝ {p : E₁ × E₂ | p.1 ∈ X ∧ p.2 ∈ S p.1} J)
    (hAX : A ⊆ X) (hA : Convex ℝ A)
    (hSne : ∀ x ∈ A, (S x).Nonempty)
    (hBdd : ∀ x ∈ A, BddBelow ((fun y ↦ J (x, y)) '' S x)) :
    ConvexOn ℝ A (fun x ↦ sInf ((fun y ↦ J (x, y)) '' S x)) := by
  refine ⟨hA, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  set f : E₁ → ℝ := fun x ↦ sInf ((fun y ↦ J (x, y)) '' S x)
  have hx_comb : a • x₁ + b • x₂ ∈ A := hA hx₁ hx₂ ha hb hab
  have h1 : ∀ y₁ ∈ S x₁, ∀ y₂ ∈ S x₂, f (a • x₁ + b • x₂) ≤ a * J (x₁, y₁) + b * J (x₂, y₂) := by
    intro y₁ hy₁ y₂ hy₂
    have hp₁ : (x₁, y₁) ∈ {p : E₁ × E₂ | p.1 ∈ X ∧ p.2 ∈ S p.1} := ⟨hAX hx₁, hy₁⟩
    have hp₂ : (x₂, y₂) ∈ {p : E₁ × E₂ | p.1 ∈ X ∧ p.2 ∈ S p.1} := ⟨hAX hx₂, hy₂⟩
    have hp_comb : a • (x₁, y₁) + b • (x₂, y₂) ∈
        {p : E₁ × E₂ | p.1 ∈ X ∧ p.2 ∈ S p.1} := hC hp₁ hp₂ ha hb hab
    have hy_mem : a • y₁ + b • y₂ ∈ S (a • x₁ + b • x₂) := hp_comb.2
    have hinf_le : f (a • x₁ + b • x₂) ≤ J (a • x₁ + b • x₂, a • y₁ + b • y₂) :=
      csInf_le (hBdd _ hx_comb) ⟨a • y₁ + b • y₂, hy_mem, rfl⟩
    have hconv := hJ.2 hp₁ hp₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
    exact hinf_le.trans hconv
  have h2 : ∀ y₁ ∈ S x₁, f (a • x₁ + b • x₂) - a * J (x₁, y₁) ≤ b * f x₂ := by
    intro y₁ hy₁
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain ⟨y₂, hy₂⟩ := hSne x₂ hx₂
      simpa using h1 y₁ hy₁ y₂ hy₂
    · have hle_inf : (f (a • x₁ + b • x₂) - a * J (x₁, y₁)) / b ≤ f x₂ := by
        refine le_csInf ((hSne x₂ hx₂).image _) ?_
        rintro _ ⟨y₂, hy₂, rfl⟩
        rw [div_le_iff₀ hb_pos]
        linarith [h1 y₁ hy₁ y₂ hy₂]
      linarith [(div_le_iff₀ hb_pos).1 hle_inf]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain ⟨y₁, hy₁⟩ := hSne x₁ hx₁
    simpa using h2 y₁ hy₁
  · have hle_inf : (f (a • x₁ + b • x₂) - b * f x₂) / a ≤ f x₁ := by
      refine le_csInf ((hSne x₁ hx₁).image _) ?_
      rintro _ ⟨y₁, hy₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      linarith [h2 y₁ hy₁]
    have hmul := (div_le_iff₀ ha_pos).1 hle_inf
    simpa [smul_eq_mul] using show f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ by linarith

/-- Every real-valued convex function on a compact interval `Set.Icc a b` is bounded below on
`Set.Icc a b` (without requiring continuity). -/
theorem convexOn_bddBelow_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f) :
    BddBelow (f '' Set.Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · let m : ℝ := (a + b) / 2
    have hm_two : 2 * m = a + b := by dsimp [m]; ring
    refine ⟨min (f a) (min (f b) (min (f m) (min (2 * f m - f b) (2 * f m - f a)))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x m with hxm | hmx
    · rcases eq_or_lt_of_le hx.1 with rfl | _
      · exact min_le_left _ _
      have hden : 0 < b - x := by linarith [hx.2]
      let t : ℝ := (b - m) / (b - x)
      have ht_ge : (1 / 2 : ℝ) ≤ t := by
        dsimp [t]
        rw [le_div_iff₀ hden]
        linarith [hx.1]
      have ht_le : t ≤ 1 := (div_le_one hden).2 (by linarith)
      have hm_eq : t • x + (1 - t) • b = m := by
        dsimp [t]; field_simp; linarith
      have hconv := hf.2 hx (right_mem_Icc.2 hab.le) (by linarith) (sub_nonneg.2 ht_le)
        (add_sub_cancel t 1)
      rw [hm_eq, smul_eq_mul, smul_eq_mul] at hconv
      have hdiv : (f m - f b) / t ≤ f x - f b := (div_le_iff₀ (by linarith)).2 (by linarith)
      by_cases hmb : 0 ≤ f m - f b
      · have h1 : f m - f b ≤ (f m - f b) / t := (le_div_iff₀ (by linarith)).2 (by nlinarith)
        have hfx : f m ≤ f x := by linarith
        exact (min_le_right _ _).trans <| (min_le_right _ _).trans <| (min_le_left _ _).trans hfx
      · push Not at hmb
        have h1 : 2 * (f m - f b) ≤ (f m - f b) / t := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        have hfx : 2 * f m - f b ≤ f x := by linarith
        exact (min_le_right _ _).trans <| (min_le_right _ _).trans <|
          (min_le_right _ _).trans <| (min_le_left _ _).trans hfx
    · rcases eq_or_lt_of_le hx.2 with rfl | _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      have hden : 0 < x - a := by linarith [hx.1]
      let t : ℝ := (m - a) / (x - a)
      have ht_ge : (1 / 2 : ℝ) ≤ t := by
        dsimp [t]
        rw [le_div_iff₀ hden]
        linarith [hx.2]
      have ht_le : t ≤ 1 := (div_le_one hden).2 (by linarith)
      have hm_eq : (1 - t) • a + t • x = m := by
        dsimp [t]; field_simp; linarith
      have hconv := hf.2 (left_mem_Icc.2 hab.le) hx (sub_nonneg.2 ht_le) (by linarith)
        (sub_add_cancel 1 t)
      rw [hm_eq, smul_eq_mul, smul_eq_mul] at hconv
      have hdiv : (f m - f a) / t ≤ f x - f a := (div_le_iff₀ (by linarith)).2 (by linarith)
      by_cases hma : 0 ≤ f m - f a
      · have h1 : f m - f a ≤ (f m - f a) / t := (le_div_iff₀ (by linarith)).2 (by nlinarith)
        have hfx : f m ≤ f x := by linarith
        exact (min_le_right _ _).trans <| (min_le_right _ _).trans <| (min_le_left _ _).trans hfx
      · push Not at hma
        have h1 : 2 * (f m - f a) ≤ (f m - f a) / t := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        have hfx : 2 * f m - f a ≤ f x := by linarith
        exact (min_le_right _ _).trans <| (min_le_right _ _).trans <|
          (min_le_right _ _).trans <| (min_le_right _ _).trans hfx
  · simp
  · simp [Set.Icc_eq_empty_of_lt hba]

/-- Positive sanity witness for `convexOn_sInf_fiber`: partial minimization of `(x - y)^2` over
`y ∈ [x, 1]` on `x ∈ [0, 1]`. -/
theorem exists_convexOn_sInf_fiber_witness :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun x ↦ sInf ((fun y ↦ (x - y) ^ 2) '' {y : ℝ | x ≤ y ∧ y ≤ 1})) := by
  have hC : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Iic 1 ∧ p.2 ∈ {y : ℝ | p.1 ≤ y ∧ y ≤ 1}} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    refine ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1], by nlinarith [hp.2.2, hq.2.2]⟩
  refine convexOn_sInf_fiber (X := Set.Iic 1) (S := fun x ↦ {y | x ≤ y ∧ y ≤ 1})
    (J := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) hC ?_ Set.Icc_subset_Iic_self (convex_Icc 0 1)
    (fun x hx ↦ ⟨1, hx.2, le_rfl⟩) (fun _ _ ↦ ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg _⟩)
  refine ⟨hC, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hdiff : (a * p.1 + b * q.1 - (a * p.2 + b * q.2)) =
      a * (p.1 - p.2) + b * (q.1 - q.2) := by ring
  rw [hdiff]
  have hnonneg : 0 ≤ a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * (p.1 - p.2) ^ 2 + b * (q.1 - q.2) ^ 2 -
      (a * (p.1 - p.2) + b * (q.1 - q.2)) ^ 2 =
      a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 := by
    calc a * (p.1 - p.2) ^ 2 + b * (q.1 - q.2) ^ 2 - (a * (p.1 - p.2) + b * (q.1 - q.2)) ^ 2
        = (a + b) * (a * (p.1 - p.2) ^ 2 + b * (q.1 - q.2) ^ 2) -
            (a * (p.1 - p.2) + b * (q.1 - q.2)) ^ 2 := by rw [hab, one_mul]
      _ = a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 := by ring
  linarith

/-- Sharpness witness: dropping convexity of `J` allows `x ↦ sInf ((fun y ↦ J (x, y)) '' S x)` to
fail convexity even on a convex domain. -/
theorem exists_not_convexOn_sInf_fiber_nonconvex :
    ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun x ↦ sInf ((fun y : ℝ ↦ -(x ^ 2) + y ^ 2) '' {y : ℝ | 0 ≤ y ∧ y ≤ 1})) := by
  intro h
  have h0 := h.2 (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hval (x : ℝ) : sInf ((fun y : ℝ ↦ -(x ^ 2) + y ^ 2) '' {y : ℝ | 0 ≤ y ∧ y ≤ 1}) =
      -(x ^ 2) := by
    refine IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    nlinarith [sq_nonneg y]
  simp only [smul_eq_mul] at h0
  rw [show (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = 0 by norm_num, hval 0, hval (-1), hval 1] at h0
  norm_num at h0

end PartialMin

/-! ### 2. Interval Clamping and Newsvendor Penalty -/

section ClampAndPenalty

/-- Interval projection `[x]^α_β := min α (max x β)` clamping `x` to `[β, α]`. -/
def clampInterval (β α x : ℝ) : ℝ := min α (max x β)

/-- Definitional unfolding of `clampInterval`. -/
lemma clampInterval_def (β α x : ℝ) : clampInterval β α x = min α (max x β) := by rfl

/-- When `β ≤ α` and `x ≤ β`, `clampInterval β α x = β`. -/
@[simp, grind =]
theorem clampInterval_of_le_left {β α x : ℝ} (hβα : β ≤ α) (hx : x ≤ β) :
    clampInterval β α x = β := by
  simp [clampInterval, max_eq_right hx, min_eq_right hβα]

/-- When `β ≤ α` and `α ≤ x`, `clampInterval β α x = α`. -/
@[simp, grind =]
theorem clampInterval_of_right_le {β α x : ℝ} (hβα : β ≤ α) (hx : α ≤ x) :
    clampInterval β α x = α := by
  simp [clampInterval, max_eq_left (hβα.trans hx), min_eq_left hx]

/-- When `x ∈ Set.Icc β α`, `clampInterval β α x = x`. -/
@[simp, grind =]
theorem clampInterval_of_mem_Icc {β α x : ℝ} (hx : x ∈ Set.Icc β α) :
    clampInterval β α x = x := by
  simp [clampInterval, max_eq_left hx.1, min_eq_right hx.2]

/-- Whenever `β ≤ α`, `clampInterval β α x` lies in `Set.Icc β α`. -/
theorem clampInterval_mem_Icc {β α : ℝ} (hβα : β ≤ α) (x : ℝ) :
    clampInterval β α x ∈ Set.Icc β α :=
  ⟨le_min hβα (le_max_right x β), min_le_left α (max x β)⟩

/-- Measurability of `clampInterval β α`. -/
theorem measurable_clampInterval (β α : ℝ) : Measurable (clampInterval β α) := by
  unfold clampInterval
  fun_prop

/-- Continuity of `clampInterval β α`. -/
theorem continuous_clampInterval (β α : ℝ) : Continuous (clampInterval β α) := by
  unfold clampInterval
  fun_prop

/-- Translation equivariance: `clampInterval (β - x) (α - x) (y - x) = clampInterval β α y - x`.
-/
theorem clampInterval_sub {β α x y : ℝ} :
    clampInterval (β - x) (α - x) (y - x) = clampInterval β α y - x := by
  simp only [clampInterval, sub_eq_add_neg, max_add_add_right, min_add_add_right]

/-- Piecewise-linear newsvendor shortage and holding penalty function:
$f(u) = s (-u)_+ + h (u)_+$. -/
def newsvendorPenalty (s h u : ℝ) : ℝ := s * max (-u) 0 + h * max u 0

/-- Definitional unfolding of `newsvendorPenalty`. -/
lemma newsvendorPenalty_def (s h u : ℝ) :
    newsvendorPenalty s h u = s * max (-u) 0 + h * max u 0 := by rfl

/-- At zero net inventory (`u = 0`), the newsvendor penalty vanishes. -/
theorem newsvendorPenalty_zero (s h : ℝ) : newsvendorPenalty s h 0 = 0 := by
  simp [newsvendorPenalty]

/-- For `0 ≤ u`, `newsvendorPenalty s h u = h * u`. -/
@[simp, grind =]
theorem newsvendorPenalty_of_nonneg {s h u : ℝ} (hu : 0 ≤ u) :
    newsvendorPenalty s h u = h * u := by
  simp [newsvendorPenalty, max_eq_right (neg_nonpos.2 hu), max_eq_left hu]

/-- For `u ≤ 0`, `newsvendorPenalty s h u = -(s * u)`. -/
@[simp, grind =]
theorem newsvendorPenalty_of_nonpos {s h u : ℝ} (hu : u ≤ 0) :
    newsvendorPenalty s h u = -(s * u) := by
  simp [newsvendorPenalty, max_eq_left (neg_nonneg.2 hu), max_eq_right hu]

/-- Nonnegativity of `newsvendorPenalty` when `0 ≤ s` and `0 ≤ h`. -/
theorem newsvendorPenalty_nonneg {s h u : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ newsvendorPenalty s h u :=
  add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg hh (le_max_right _ _))

/-- For `0 ≤ s` and `0 ≤ h`, `newsvendorPenalty s h` is convex on `ℝ`. -/
theorem convexOn_newsvendorPenalty {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ConvexOn ℝ Set.univ (newsvendorPenalty s h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [newsvendorPenalty, smul_eq_mul]
  have h1 : max (-(a * x + b * y)) 0 ≤ a * max (-x) 0 + b * max (-y) 0 := by
    rw [max_le_iff]
    refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
    nlinarith [le_max_left (-x) 0, le_max_left (-y) 0]
  have h2 : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
    rw [max_le_iff]
    refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
    nlinarith [le_max_left x 0, le_max_left y 0]
  nlinarith

/-- For `0 ≤ s` and `0 ≤ h`, `newsvendorPenalty s h` is globally `(max s h)`-Lipschitz. -/
theorem lipschitzWith_newsvendorPenalty {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    LipschitzWith (Real.toNNReal (max s h)) (newsvendorPenalty s h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left hs)]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [newsvendorPenalty_of_nonneg hu, newsvendorPenalty_of_nonneg hv, ← mul_sub, abs_mul,
      abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_right (le_max_right s h) (abs_nonneg _)
  · rw [newsvendorPenalty_of_nonneg hu, newsvendorPenalty_of_nonpos hv, sub_neg_eq_add]
    rw [abs_of_nonneg (sub_nonneg.2 (hv.trans hu)), abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [le_max_left s h, le_max_right s h]
  · rw [newsvendorPenalty_of_nonpos hu, newsvendorPenalty_of_nonneg hv, neg_sub_left]
    rw [abs_neg, abs_of_nonpos (sub_nonpos.2 (hu.trans hv)), neg_sub, abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [le_max_left s h, le_max_right s h]
  · rw [newsvendorPenalty_of_nonpos hu, newsvendorPenalty_of_nonpos hv]
    rw [show -(s * u) - -(s * v) = s * (v - u) by ring, abs_mul, abs_of_nonneg hs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left s h) (abs_nonneg _)

/-- Right-continuous slope of `newsvendorPenalty s h` (`-s` for `u < 0` and `h` for `0 ≤ u`),
matching its derivative at every nonzero point `u ≠ 0`. -/
noncomputable def newsvendorDeriv (s h u : ℝ) : ℝ :=
  if u < 0 then -s else h

/-- Definitional unfolding of `newsvendorDeriv`. -/
lemma newsvendorDeriv_def (s h u : ℝ) :
    newsvendorDeriv s h u = if u < 0 then -s else h := by rfl

/-- Evaluation of `newsvendorDeriv` on negative net stock `u < 0`. -/
@[simp, grind =]
theorem newsvendorDeriv_of_neg {s h u : ℝ} (hu : u < 0) :
    newsvendorDeriv s h u = -s := by
  simp [newsvendorDeriv, hu]

/-- Evaluation of `newsvendorDeriv` on nonnegative net stock `0 ≤ u`. -/
@[simp, grind =]
theorem newsvendorDeriv_of_nonneg {s h u : ℝ} (hu : 0 ≤ u) :
    newsvendorDeriv s h u = h := by
  simp [newsvendorDeriv, not_lt.2 hu]

/-- Measurability of `newsvendorDeriv s h`. -/
theorem measurable_newsvendorDeriv (s h : ℝ) : Measurable (newsvendorDeriv s h) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Uniform norm bound `|newsvendorDeriv s h u| ≤ max s h` for `0 ≤ s` and `0 ≤ h`. -/
theorem abs_newsvendorDeriv_le {s h u : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    |newsvendorDeriv s h u| ≤ max s h := by
  by_cases hu : u < 0
  · rw [newsvendorDeriv_of_neg hu, abs_neg, abs_of_nonneg hs]
    exact le_max_left s h
  · rw [newsvendorDeriv_of_nonneg (not_lt.1 hu), abs_of_nonneg hh]
    exact le_max_right s h

/-- At every nonzero point `u ≠ 0`, `newsvendorPenalty s h` has derivative `newsvendorDeriv s h u`.
-/
theorem hasDerivAt_newsvendorPenalty {s h u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (newsvendorPenalty s h) (newsvendorDeriv s h u) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [newsvendorDeriv_of_neg hlt]
    have hcongr : newsvendorPenalty s h =ᶠ[nhds u] fun v ↦ -s * v := by
      filter_upwards [Iio_mem_nhds hlt] with v hv
      rw [newsvendorPenalty_of_nonpos (le_of_lt hv)]
      ring
    have hd : HasDerivAt (fun v : ℝ ↦ -s * v) (-s * 1) u :=
      (hasDerivAt_id u).const_mul (-s)
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq hcongr
  · rw [newsvendorDeriv_of_nonneg hgt.le]
    have hcongr : newsvendorPenalty s h =ᶠ[nhds u] fun v ↦ h * v := by
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      exact newsvendorPenalty_of_nonneg (le_of_lt hv)
    have hd : HasDerivAt (fun v : ℝ ↦ h * v) (h * 1) u :=
      (hasDerivAt_id u).const_mul h
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq hcongr

end ClampAndPenalty

/-! ### 3. Bellman Recursion, Clamped Policy, and State-Constraint Invariance -/

section BellmanDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint feasibility predicate for post-order stock `y`: `x ≤ y`, `xL + Dk ≤ y`, and `y ≤ xU`. -/
def bellmanFeasible (xL xU Dk x y : ℝ) : Prop := x ≤ y ∧ xL + Dk ≤ y ∧ y ≤ xU

/-- Definitional unfolding of `bellmanFeasible`. -/
lemma bellmanFeasible_def (xL xU Dk x y : ℝ) :
    bellmanFeasible xL xU Dk x y = (x ≤ y ∧ xL + Dk ≤ y ∧ y ≤ xU) := by rfl

/-- Characterization of `bellmanFeasible`. -/
@[simp, grind =]
theorem bellmanFeasible_iff {xL xU Dk x y : ℝ} :
    bellmanFeasible xL xU Dk x y ↔ x ≤ y ∧ xL + Dk ≤ y ∧ y ≤ xU := by rfl

/-- For `x ≤ xU` and `xL + Dk ≤ xU`, the feasible fiber `{y | bellmanFeasible xL xU Dk x y}` is
nonempty (inhabited by `xU`). -/
theorem bellmanFeasible_nonempty {xL xU Dk x : ℝ} (hx : x ≤ xU) (hfeas : xL + Dk ≤ xU) :
    ({y : ℝ | bellmanFeasible xL xU Dk x y}).Nonempty :=
  ⟨xU, hx, hfeas, le_rfl⟩

/-- The joint feasible set `{(x, y) | x ≤ xU ∧ bellmanFeasible xL xU Dk x y}` is convex. -/
theorem convex_bellmanFeasible_joint (xL xU Dk : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Iic xU ∧ bellmanFeasible xL xU Dk p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Set.mem_Iic, bellmanFeasible_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  have hsumL : a * (xL + Dk) + b * (xL + Dk) = xL + Dk := by
    calc a * (xL + Dk) + b * (xL + Dk) = (a + b) * (xL + Dk) := by ring
      _ = xL + Dk := by rw [hab, one_mul]
  have hsumU : a * xU + b * xU = xU := by
    calc a * xU + b * xU = (a + b) * xU := by ring
      _ = xU := by rw [hab, one_mul]
  exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1],
    by nlinarith [hp.2.2.1, hq.2.2.1], by nlinarith [hp.2.2.2, hq.2.2.2]⟩

/-- State-action cost-to-go function
$Q(y) = c y + \mathbb{E}[f(y - \omega) + J_{\mathrm{next}}(y - \omega)]$. -/
noncomputable def stateActionCost (μ : Measure Ω) (c : ℝ) (f Jnext : ℝ → ℝ) (ω : Ω → ℝ)
    (y : ℝ) : ℝ :=
  c * y + ∫ z, (f (y - ω z) + Jnext (y - ω z)) ∂μ

/-- Definitional unfolding of `stateActionCost`. -/
lemma stateActionCost_def (μ : Measure Ω) (c : ℝ) (f Jnext : ℝ → ℝ) (ω : Ω → ℝ) (y : ℝ) :
    stateActionCost μ c f Jnext ω y = c * y + ∫ z, (f (y - ω z) + Jnext (y - ω z)) ∂μ := by rfl

/-- Auxiliary backward Bellman recursion indexed by remaining horizon `m = T - k`. -/
noncomputable def bellmanCostToGoAux (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x =>
    let k := T - (m + 1)
    sInf ((stateActionCost (μ k) c f (bellmanCostToGoAux T μ c f ω xL xU D m) (ω k)) ''
      {y : ℝ | bellmanFeasible xL xU (D k) x y}) - c * x

/-- Base step `m = 0` (`k = T`) of `bellmanCostToGoAux`. -/
@[simp, grind =]
lemma bellmanCostToGoAux_zero (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) (x : ℝ) :
    bellmanCostToGoAux T μ c f ω xL xU D 0 x = 0 := by rfl

/-- Recursive step `m + 1` (`k = T - (m + 1)`) of `bellmanCostToGoAux`. -/
@[simp, grind =]
lemma bellmanCostToGoAux_succ (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    bellmanCostToGoAux T μ c f ω xL xU D (m + 1) x =
      sInf ((stateActionCost (μ (T - (m + 1))) c f
        (bellmanCostToGoAux T μ c f ω xL xU D m) (ω (T - (m + 1)))) ''
        {y : ℝ | bellmanFeasible xL xU (D (T - (m + 1))) x y}) - c * x := by rfl

/-- Finite-horizon Bellman cost-to-go function `J_i^k(x)` over horizon `T`, vanishing for `T ≤ k`.
-/
noncomputable def bellmanCostToGo (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k < T then bellmanCostToGoAux T μ c f ω xL xU D (T - k) x else 0

/-- Terminal boundary condition `J_i^k(x) = 0` for `T ≤ k`. -/
@[simp, grind =]
theorem bellmanCostToGo_of_ge (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) {k : ℕ} (hk : T ≤ k) (x : ℝ) :
    bellmanCostToGo T μ c f ω xL xU D k x = 0 := by
  simp [bellmanCostToGo, Nat.not_lt.2 hk]

/-- Terminal condition `J_i^T(x) = 0` at the end of horizon `T`. -/
theorem bellmanCostToGo_terminal (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) (x : ℝ) :
    bellmanCostToGo T μ c f ω xL xU D T x = 0 :=
  bellmanCostToGo_of_ge T μ c f ω xL xU D le_rfl x

/-- Backward Bellman step equation for `k < T`:
`J_i^k(x) = inf_{y ≥ x, xL + D_k ≤ y ≤ xU} Q_i^k(y) - c_i x`. -/
theorem bellmanCostToGo_step (T : ℕ) (μ : ℕ → Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (xL xU : ℝ) (D : ℕ → ℝ) {k : ℕ} (hk : k < T) (x : ℝ) :
    bellmanCostToGo T μ c f ω xL xU D k x =
      sInf ((stateActionCost (μ k) c f
        (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k)) ''
        {y : ℝ | bellmanFeasible xL xU (D k) x y}) - c * x := by
  have hsub : T - k = (T - (k + 1)) + 1 := by omega
  have hback : T - (T - (k + 1) + 1) = k := by omega
  have hnext : bellmanCostToGoAux T μ c f ω xL xU D (T - (k + 1)) =
      bellmanCostToGo T μ c f ω xL xU D (k + 1) := by
    funext z
    by_cases hk1 : k + 1 < T
    · simp [bellmanCostToGo, hk1]
    · have heq : T - (k + 1) = 0 := by omega
      rw [heq, bellmanCostToGoAux_zero, bellmanCostToGo_of_ge _ _ _ _ _ _ _ _
        (Nat.le_of_not_lt hk1)]
  rw [bellmanCostToGo, ite_eq_left hk, hsub, bellmanCostToGoAux_succ, hback, hnext]

/-- Optimal clamped base-stock request policy
`N*(x) = [(M - x)_+]^{xU - x}_{xL + Dk - x}`. -/
def optimalRequestOfThreshold (xL xU Dk M x : ℝ) : ℝ :=
  clampInterval (xL + Dk - x) (xU - x) (max (M - x) 0)

/-- Definitional unfolding of `optimalRequestOfThreshold`. -/
lemma optimalRequestOfThreshold_def (xL xU Dk M x : ℝ) :
    optimalRequestOfThreshold xL xU Dk M x =
      clampInterval (xL + Dk - x) (xU - x) (max (M - x) 0) := by rfl

/-- Continuity of `x ↦ optimalRequestOfThreshold xL xU Dk M x`. -/
theorem continuous_optimalRequestOfThreshold (xL xU Dk M : ℝ) :
    Continuous (optimalRequestOfThreshold xL xU Dk M) := by
  unfold optimalRequestOfThreshold clampInterval
  fun_prop

/-- Equivalence between `optimalRequestOfThreshold xL xU Dk M x` and `(M_tilde - x)_+` where
`M_tilde = clampInterval (xL + Dk) xU M`, for all `x ≤ xU` and `xL + Dk ≤ xU`. -/
theorem optimalRequestOfThreshold_eq_clamped_sub {xL xU Dk M x : ℝ}
    (hx : x ≤ xU) (hfeas : xL + Dk ≤ xU) :
    optimalRequestOfThreshold xL xU Dk M x = max (clampInterval (xL + Dk) xU M - x) 0 := by
  rw [optimalRequestOfThreshold_def, ← clampInterval_sub]
  simp only [clampInterval]
  have h1 : xL + Dk - x ≤ xU - x := sub_le_sub_right hfeas x
  have h2 : 0 ≤ xU - x := sub_nonneg.2 hx
  rcases le_total 0 (M - x) with hM | hM
  · rw [max_eq_left hM]
    have hge : 0 ≤ min (xU - x) (max (M - x) (xL + Dk - x)) :=
      le_min h2 (le_max_of_le_left hM)
    rw [max_eq_left hge]
  · rw [max_eq_right hM]
    rcases le_total 0 (xL + Dk - x) with hL | hL
    · rw [max_eq_right hL, max_eq_right (hM.trans hL), min_eq_right h1, max_eq_left hL]
    · rw [max_eq_left hL, min_eq_right h2]
      have hmax_le : max (M - x) (xL + Dk - x) ≤ 0 := max_le hM hL
      rw [min_eq_right (hmax_le.trans h2), max_eq_right hmax_le]

end BellmanDefinitions

section Trajectory

variable {Ω : Type*}

/-- Closed-loop output-good inventory trajectory starting at `x0` under stage-wise Markov ordering
policy `π : ℕ → ℝ → ℝ` and demand process `ω`. -/
def inventoryTrajectory (x0 : ℝ) (π : ℕ → ℝ → ℝ) (ω : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => x0
  | k + 1, z =>
    let xk := inventoryTrajectory x0 π ω k z
    xk + π k xk - ω k z

/-- Initial state `k = 0` of `inventoryTrajectory`. -/
@[simp, grind =]
theorem inventoryTrajectory_zero (x0 : ℝ) (π : ℕ → ℝ → ℝ) (ω : ℕ → Ω → ℝ) (z : Ω) :
    inventoryTrajectory x0 π ω 0 z = x0 := by rfl

/-- One-step state update `k + 1` of `inventoryTrajectory`. -/
@[simp, grind =]
theorem inventoryTrajectory_succ (x0 : ℝ) (π : ℕ → ℝ → ℝ) (ω : ℕ → Ω → ℝ) (k : ℕ) (z : Ω) :
    inventoryTrajectory x0 π ω (k + 1) z =
      inventoryTrajectory x0 π ω k z + π k (inventoryTrajectory x0 π ω k z) - ω k z := by rfl

/-- **State-constraint invariance along closed-loop trajectories.**
If `x0 ∈ [xL, xU]`, at each stage `k < T` the policy `π k` satisfies the post-order stock
constraints `xL + D k ≤ x + π k x ≤ xU` whenever `x ∈ [xL, xU]`, and the demand sample satisfies
`ω k z ∈ [d k, D k]` with `0 ≤ d k`, then `inventoryTrajectory x0 π ω k z ∈ [xL, xU]` holds for
every stage `k ≤ T`. -/
theorem inventoryTrajectory_mem_Icc {T : ℕ} {x0 xL xU : ℝ} {d D : ℕ → ℝ}
    {π : ℕ → ℝ → ℝ} {ω : ℕ → Ω → ℝ} {z : Ω}
    (hx0 : x0 ∈ Set.Icc xL xU)
    (hπ : ∀ k < T, ∀ x ∈ Set.Icc xL xU, bellmanFeasible xL xU (D k) x (x + π k x))
    (hd : ∀ k < T, 0 ≤ d k)
    (hω : ∀ k < T, ω k z ∈ Set.Icc (d k) (D k)) :
    ∀ k ≤ T, inventoryTrajectory x0 π ω k z ∈ Set.Icc xL xU := by
  intro k hk
  induction k with
  | zero => exact hx0
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    have hxk := ih (Nat.le_of_lt hkT)
    have hfeas := (bellmanFeasible_iff.1 (hπ k hkT _ hxk)).2
    have hωk := hω k hkT
    have hdk := hd k hkT
    rw [inventoryTrajectory_succ]
    exact ⟨by linarith [hfeas.1, hωk.2], by linarith [hfeas.2, hωk.1, hdk]⟩

end Trajectory

end Papers.arxiv_2209_04789
