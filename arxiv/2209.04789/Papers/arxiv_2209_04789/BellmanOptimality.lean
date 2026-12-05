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

public import Papers.arxiv_2209_04789.ConvexMinimization
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Bellman Convexity, Clamped Base-Stock Optimality, and Multi-Stage Verification

This module formalizes Section III of Caiza, Walter, Panchal, Qin,
and Paré (`arXiv:2209.04789v1`), proving Proposition 1, Lemma 1, and the finite-horizon
stochastic dynamic programming verification theorem
for `\eqref{eq:cost_function_N}` and `\eqref{eq:cost_function_a}` under standard Lean axioms:

1. **Lemma 1**: single-stage optimality of `optimalRequestOfThreshold` for a
   constrained (`isLeast_optimalRequestOfThreshold_of_isMinOn_Icc`) or unconstrained
   (`isLeast_optimalRequestOfThreshold_of_isMinOn_univ`) convex state-action objective `Q`.
2. **Proposition 1 and threshold existence**: single-step convexity
   (`convexOn_bellmanCostToGo_of_convexOn_stateActionCost`), backward-induction convexity and
   continuity (`convexOn_bellmanCostToGo_of_convexOn_penalty`), and stage-wise threshold
   existence (`exists_threshold_bellmanCostToGo`).
3. **Multi-stage verification (`\eqref{eq:cost_function_N}`, `\eqref{eq:cost_function_a}`)**:
   `IsAdmissiblePolicy`, `multiStageExpectedCost`, `multiStageExpectedCost_eq_onHand`, the
   Bellman lower bound `bellmanCostToGo_le_multiStageExpectedCost`, threshold policy attainment
   `multiStageExpectedCost_optimalRequestOfThreshold`, `exists_threshold_multiStageExpectedCost`,
   and `isLeast_multiStageExpectedCost`.

## Main declarations

* `Papers.arxiv_2209_04789.isLeast_optimalRequestOfThreshold_of_isMinOn_Icc`,
  `Papers.arxiv_2209_04789.isLeast_optimalRequestOfThreshold_of_isMinOn_univ`.
* `Papers.arxiv_2209_04789.convexOn_bellmanCostToGo_of_convexOn_stateActionCost`,
  `Papers.arxiv_2209_04789.convexOn_bellmanCostToGo_of_convexOn_penalty`,
  `Papers.arxiv_2209_04789.exists_threshold_bellmanCostToGo`.
* `Papers.arxiv_2209_04789.IsAdmissiblePolicy`,
  `Papers.arxiv_2209_04789.multiStageExpectedCost`,
  `Papers.arxiv_2209_04789.multiStageExpectedCost_eq_onHand`,
  `Papers.arxiv_2209_04789.bellmanCostToGo_le_multiStageExpectedCost`,
  `Papers.arxiv_2209_04789.multiStageExpectedCost_optimalRequestOfThreshold`,
  `Papers.arxiv_2209_04789.exists_threshold_multiStageExpectedCost`,
  `Papers.arxiv_2209_04789.isLeast_multiStageExpectedCost`.

## Source correspondence

* `\label{prop:convex_a}` (`main.tex` lines 657–663):
  `convexOn_bellmanCostToGo_of_convexOn_stateActionCost`,
  `convexOn_bellmanCostToGo_of_convexOn_penalty`.
* `\label{lem:dp}`, `\eqref{eq:threshold}` (`main.tex` lines 665–699):
  `isLeast_optimalRequestOfThreshold_of_isMinOn_Icc`,
  `isLeast_optimalRequestOfThreshold_of_isMinOn_univ`, `exists_threshold_bellmanCostToGo`.
* `\eqref{eq:cost_function_N}`, `\eqref{eq:cost_function_a}` (`main.tex` lines 583–652):
  `IsAdmissiblePolicy`, `multiStageExpectedCost`, `multiStageExpectedCost_eq_onHand`,
  `bellmanCostToGo_le_multiStageExpectedCost`, `isLeast_multiStageExpectedCost`.
-/

public section

namespace Papers.arxiv_2209_04789

open Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Lemma 1: Clamped Base-Stock Policy Optimality (`lem:dp`) -/

section ClampedOptimality

private lemma convexOn_le_of_between {S : Set ℝ} {Q : ℝ → ℝ} (hQ : ConvexOn ℝ S Q)
    {u w v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hQuv : Q u ≤ Q v)
    (hbw : (u ≤ w ∧ w ≤ v) ∨ (v ≤ w ∧ w ≤ u)) : Q w ≤ Q v := by
  rcases eq_or_ne u v with rfl | hne
  · rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [le_antisymm h2 h1]; rw [← le_antisymm h1 h2]]
  · let t : ℝ := (w - u) / (v - u)
    have ht : 0 ≤ t ∧ t ≤ 1 := by
      dsimp only [t]
      rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos : 0 < v - u := sub_pos.2 (lt_of_le_of_ne (h1.trans h2) hne)
        exact ⟨div_nonneg (sub_nonneg.2 h1) hpos.le, (div_le_one hpos).2 (sub_le_sub_right h2 u)⟩
      · have hpos : 0 < u - v := sub_pos.2 (lt_of_le_of_ne (h1.trans h2) hne.symm)
        have heq : (w - u) / (v - u) = (u - w) / (u - v) := by
          have : v - u ≠ 0 := sub_ne_zero.2 hne.symm
          have : u - v ≠ 0 := sub_ne_zero.2 hne
          field_simp; ring
        rw [heq]
        exact ⟨div_nonneg (sub_nonneg.2 h2) hpos.le, (div_le_one hpos).2 (sub_le_sub_left h1 u)⟩
    have hcomb : t • v + (1 - t) • u = w := by
      have : v - u ≠ 0 := sub_ne_zero.2 hne.symm
      simp only [t, smul_eq_mul]; field_simp; ring
    have hconv := hQ.2 hv hu ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv; nlinarith

private lemma image_add_feasibleRequest_eq {xL xU Dk x : ℝ} (Q : ℝ → ℝ) :
    (fun N ↦ Q (x + N)) '' {N : ℝ | 0 ≤ N ∧ bellmanFeasible xL xU Dk x (x + N)} =
      Q '' {y : ℝ | bellmanFeasible xL xU Dk x y} := by
  ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨N, ⟨_, hf⟩, hEq⟩ ↦ ⟨x + N, hf, hEq⟩, fun ⟨y, hf, hEq⟩ ↦ ?_⟩
  exact ⟨y - x, ⟨sub_nonneg.2 (bellmanFeasible_iff.1 hf).1, by simpa [add_sub_cancel] using hf⟩,
    by simpa using hEq⟩

/-- If `Q` is convex on `Set.Icc (xL + Dk) xU` and `M ∈ Set.Icc (xL + Dk) xU` minimizes `Q` on
`Set.Icc (xL + Dk) xU`, then for every `x ≤ xU` the request `optimalRequestOfThreshold xL xU Dk M x`
is nonnegative, feasible, and minimizes `N ↦ Q (x + N) - c * x` over feasible requests. -/
theorem isLeast_optimalRequestOfThreshold_of_isMinOn_Icc {xL xU Dk c M x : ℝ} {Q : ℝ → ℝ}
    (hQ : ConvexOn ℝ (Set.Icc (xL + Dk) xU) Q) (hM : M ∈ Set.Icc (xL + Dk) xU)
    (hMin : IsMinOn Q (Set.Icc (xL + Dk) xU) M) (hx : x ≤ xU) :
    let Nstar := optimalRequestOfThreshold xL xU Dk M x
    (0 ≤ Nstar ∧ bellmanFeasible xL xU Dk x (x + Nstar)) ∧
      IsLeast ((fun N ↦ Q (x + N) - c * x) '' {N | 0 ≤ N ∧ bellmanFeasible xL xU Dk x (x + N)})
        (Q (x + Nstar) - c * x) := by
  dsimp only
  have hN_eq : optimalRequestOfThreshold xL xU Dk M x = max (M - x) 0 := by
    rw [optimalRequestOfThreshold_eq_clamped_sub hx (hM.1.trans hM.2), clampInterval_of_mem_Icc hM]
  have hy_eq : x + optimalRequestOfThreshold xL xU Dk M x = max M x := by
    rw [hN_eq]; rcases le_total x M with hxM | hMx
    · rw [max_eq_left (sub_nonneg.2 hxM), max_eq_left hxM]; ring
    · rw [max_eq_right (sub_nonpos.2 hMx), max_eq_right hMx, add_zero]
  have hN_nn : 0 ≤ optimalRequestOfThreshold xL xU Dk M x := hN_eq ▸ le_max_right _ _
  have hN_feas : bellmanFeasible xL xU Dk x (x + optimalRequestOfThreshold xL xU Dk M x) := by
    rw [bellmanFeasible_iff, hy_eq]
    exact ⟨le_max_right M x, hM.1.trans (le_max_left M x), max_le hM.2 hx⟩
  refine ⟨⟨hN_nn, hN_feas⟩, ⟨_, ⟨hN_nn, hN_feas⟩, rfl⟩, ?_⟩
  rintro _ ⟨N, ⟨_, hNfeas⟩, rfl⟩; rw [hy_eq]
  have hy_mem : x + N ∈ Set.Icc (xL + Dk) xU :=
    ⟨(bellmanFeasible_iff.1 hNfeas).2.1, (bellmanFeasible_iff.1 hNfeas).2.2⟩
  have hQ_le : Q (max M x) ≤ Q (x + N) := by
    rcases le_total x M with hxM | hMx
    · rw [max_eq_left hxM]; exact hMin hy_mem
    · rw [max_eq_right hMx]
      exact convexOn_le_of_between hQ hM hy_mem (hMin hy_mem)
        (Or.inl ⟨hMx, (bellmanFeasible_iff.1 hNfeas).1⟩)
  linarith

/-- If `Q` is convex on `ℝ` with unconstrained minimizer `M`, `xL + Dk ≤ xU`, and `x ≤ xU`, then
`optimalRequestOfThreshold xL xU Dk M x` is nonnegative, feasible, and minimizes
`N ↦ Q (x + N) - c * x` over feasible requests. -/
theorem isLeast_optimalRequestOfThreshold_of_isMinOn_univ {xL xU Dk c M x : ℝ} {Q : ℝ → ℝ}
    (hQ : ConvexOn ℝ Set.univ Q) (hMin : IsMinOn Q Set.univ M)
    (hfeas : xL + Dk ≤ xU) (hx : x ≤ xU) :
    let Nstar := optimalRequestOfThreshold xL xU Dk M x
    (0 ≤ Nstar ∧ bellmanFeasible xL xU Dk x (x + Nstar)) ∧
      IsLeast ((fun N ↦ Q (x + N) - c * x) '' {N | 0 ≤ N ∧ bellmanFeasible xL xU Dk x (x + N)})
        (Q (x + Nstar) - c * x) := by
  dsimp only
  let Mtilde : ℝ := clampInterval (xL + Dk) xU M
  have hMt_mem : Mtilde ∈ Set.Icc (xL + Dk) xU := clampInterval_mem_Icc hfeas M
  have hMt_min : IsMinOn Q (Set.Icc (xL + Dk) xU) Mtilde := fun y hy ↦ by
    by_cases hL : M ≤ xL + Dk
    · rw [show Mtilde = xL + Dk from clampInterval_of_le_left hfeas hL]
      exact convexOn_le_of_between hQ trivial trivial (hMin trivial) (Or.inl ⟨hL, hy.1⟩)
    · push Not at hL
      by_cases hU : xU ≤ M
      · rw [show Mtilde = xU from clampInterval_of_right_le hfeas hU]
        exact convexOn_le_of_between hQ trivial trivial (hMin trivial) (Or.inr ⟨hy.2, hU⟩)
      · push Not at hU
        rw [show Mtilde = M from clampInterval_of_mem_Icc ⟨hL.le, hU.le⟩]; exact hMin trivial
  have hN_eq :
      optimalRequestOfThreshold xL xU Dk M x = optimalRequestOfThreshold xL xU Dk Mtilde x := by
    rw [optimalRequestOfThreshold_eq_clamped_sub hx hfeas,
      optimalRequestOfThreshold_eq_clamped_sub hx hfeas, clampInterval_of_mem_Icc hMt_mem]
  rw [hN_eq]
  exact isLeast_optimalRequestOfThreshold_of_isMinOn_Icc
    (hQ.subset (Set.subset_univ _) (convex_Icc _ _)) hMt_mem hMt_min hx

private lemma bellmanCostToGo_eq_of_isLeast {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} {μ : ℕ → Measure Ω} {c : ℝ} {f : ℝ → ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {D : ℕ → ℝ} {k : ℕ} (hk : k < T) {x Nstar : ℝ}
    (hLeast : IsLeast
      ((fun N ↦ stateActionCost (μ k) c f
          (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k) (x + N) - c * x) ''
        {N | 0 ≤ N ∧ bellmanFeasible xL xU (D k) x (x + N)})
      (stateActionCost (μ k) c f
        (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k) (x + Nstar) - c * x)) :
    bellmanCostToGo T μ c f ω xL xU D k x =
      stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k) (x + Nstar) -
        c * x := by
  set Q := stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k)
  have hLeastQ : IsLeast (Q '' {y : ℝ | bellmanFeasible xL xU (D k) x y}) (Q (x + Nstar)) := by
    rw [← image_add_feasibleRequest_eq]
    rcases hLeast with ⟨⟨N₀, hN₀, hEq₀⟩, hLB⟩
    exact ⟨⟨N₀, hN₀, by linarith⟩, fun _ ⟨N, hN, hEq⟩ ↦ by linarith [hLB ⟨N, hN, rfl⟩]⟩
  rw [bellmanCostToGo_step T μ c f ω xL xU D hk x, hLeastQ.csInf_eq]

end ClampedOptimality

/-! ### 2. Proposition 1 & Finite-Horizon Backward Induction (`prop:convex_a`) -/

section BackwardInduction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At stage `k < T` with `xL + D k ≤ xU`, convexity of `stateActionCost` on `Set.Icc (xL + D k) xU`
implies convexity of `bellmanCostToGo` on `Set.Iic xU`. -/
theorem convexOn_bellmanCostToGo_of_convexOn_stateActionCost
    {T : ℕ} {μ : ℕ → Measure Ω} {c : ℝ} {f : ℝ → ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {D : ℕ → ℝ} {k : ℕ} (hk : k < T) (hfeas : xL + D k ≤ xU)
    (hQ : ConvexOn ℝ (Set.Icc (xL + D k) xU)
      (stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k))) :
    ConvexOn ℝ (Set.Iic xU) (bellmanCostToGo T μ c f ω xL xU D k) := by
  set Q := stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k)
  have hJoint : ConvexOn ℝ {p : ℝ × ℝ | p.1 ∈ Set.Iic xU ∧ bellmanFeasible xL xU (D k) p.1 p.2}
      (fun p : ℝ × ℝ ↦ Q p.2) :=
    ⟨convex_bellmanFeasible_joint xL xU (D k), fun p hp q hq a b ha hb hab ↦ by
      simpa [Prod.snd_add, Prod.smul_snd] using hQ.2
        ⟨(bellmanFeasible_iff.1 hp.2).2.1, (bellmanFeasible_iff.1 hp.2).2.2⟩
        ⟨(bellmanFeasible_iff.1 hq.2).2.1, (bellmanFeasible_iff.1 hq.2).2.2⟩ ha hb hab⟩
  have hBdd : ∀ x ∈ Set.Iic xU,
      BddBelow ((fun y ↦ Q y) '' {y : ℝ | bellmanFeasible xL xU (D k) x y}) := fun x _ ↦
    (convexOn_bddBelow_Icc hQ).mono (Set.image_mono (s := {y | bellmanFeasible xL xU (D k) x y})
      (t := Set.Icc (xL + D k) xU) fun _ hy ↦
      ⟨(bellmanFeasible_iff.1 hy).2.1, (bellmanFeasible_iff.1 hy).2.2⟩)
  have hsInfConv := convexOn_sInf_fiber (convex_bellmanFeasible_joint xL xU (D k)) hJoint
    Subset.rfl (convex_Iic xU) (fun _ hx ↦ bellmanFeasible_nonempty hx hfeas) hBdd
  have hLin : ConvexOn ℝ (Set.Iic xU) (fun x : ℝ ↦ -(c * x)) :=
    ⟨convex_Iic xU, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  refine (hsInfConv.add hLin).congr fun x _ ↦ ?_
  dsimp only [Pi.add_apply]; rw [bellmanCostToGo_step T μ c f ω xL xU D hk x, sub_eq_add_neg]

private lemma convexOn_and_continuousOn_stateActionCost
    {ν : Measure Ω} [IsProbabilityMeasure ν] {c dk Dk xU : ℝ} {f Jnext : ℝ → ℝ} {ω : Ω → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hJ_conv : ConvexOn ℝ (Set.Iic xU) Jnext)
    (hJ_cont : ContinuousOn Jnext (Set.Iic xU)) (hωm : Measurable ω)
    (hd0 : 0 ≤ dk) (hsupp : ∀ᵐ z ∂ν, ω z ∈ Set.Icc dk Dk) :
    ConvexOn ℝ (Set.Iic xU) (stateActionCost ν c f Jnext ω) ∧
      ContinuousOn (stateActionCost ν c f Jnext ω) (Set.Iic xU) := by
  have hf_cont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  let g : ℝ → ℝ := fun u ↦ f u + Jnext u
  have hg_conv : ConvexOn ℝ (Set.Iic xU) g :=
    (hf.subset (Set.subset_univ _) (convex_Iic xU)).add hJ_conv
  let gtilde : ℝ → ℝ := fun u ↦ g (min u xU)
  have hgt_cont : Continuous gtilde := (hf_cont.continuousOn.add hJ_cont).comp_continuous
    (continuous_id.min continuous_const) fun u ↦ min_le_right u xU
  have hae_eq : ∀ y ≤ xU, (fun z ↦ g (y - ω z)) =ᶠ[ae ν] fun z ↦ gtilde (y - ω z) := fun y hy ↦ by
    filter_upwards [hsupp] with z hz; simp [gtilde, min_eq_left (by linarith [hz.1] : y - ω z ≤ xU)]
  have hint_Icc : ∀ a ≤ xU, ∃ B : ℝ, ∀ y ∈ Set.Icc a xU,
      (∀ᵐ z ∂ν, ‖gtilde (y - ω z)‖ ≤ B) ∧ Integrable (fun z ↦ g (y - ω z)) ν := fun a _ ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (hgt_cont.norm.continuousOn (s := Set.Icc (a - Dk) xU))
    refine ⟨B, fun y hy ↦ ?_⟩
    have hbd : ∀ᵐ z ∂ν, ‖gtilde (y - ω z)‖ ≤ B := by
      filter_upwards [hsupp] with z hz
      exact hB ⟨y - ω z, ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩, rfl⟩
    have hm : AEStronglyMeasurable (fun z ↦ gtilde (y - ω z)) ν :=
      (hgt_cont.measurable.comp (measurable_const.sub hωm)).aestronglyMeasurable
    exact ⟨hbd, (Integrable.of_bound hm B hbd).congr (hae_eq y hy.2).symm⟩
  have hint : ∀ y ≤ xU, Integrable (fun z ↦ g (y - ω z)) ν := fun y hy ↦
    let ⟨_, hB⟩ := hint_Icc y hy; (hB y ⟨le_rfl, hy⟩).2
  have hConv : ConvexOn ℝ (Set.Iic xU) (stateActionCost ν c f Jnext ω) := by
    refine ⟨convex_Iic xU, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have hy : a * y₁ + b * y₂ ≤ xU := by simpa [smul_eq_mul] using (convex_Iic xU) hy₁ hy₂ ha hb hab
    have hae_le : (fun z ↦ g ((a * y₁ + b * y₂) - ω z)) ≤ᶠ[ae ν]
        fun z ↦ a * g (y₁ - ω z) + b * g (y₂ - ω z) := by
      filter_upwards [hsupp] with z hz
      have h1 : y₁ - ω z ∈ Set.Iic xU := Set.mem_Iic.2 (by linarith [Set.mem_Iic.1 hy₁, hz.1])
      have h2 : y₂ - ω z ∈ Set.Iic xU := Set.mem_Iic.2 (by linarith [Set.mem_Iic.1 hy₂, hz.1])
      have hlin : (a * y₁ + b * y₂) - ω z = a • (y₁ - ω z) + b • (y₂ - ω z) := by
        simp only [smul_eq_mul]
        calc (a * y₁ + b * y₂) - ω z = (a * y₁ + b * y₂) - (a + b) * ω z := by rw [hab, one_mul]
          _ = a * (y₁ - ω z) + b * (y₂ - ω z) := by ring
      rw [hlin]; simpa [smul_eq_mul] using hg_conv.2 h1 h2 ha hb hab
    have hint1 : Integrable (fun z ↦ a * g (y₁ - ω z)) ν := (hint y₁ hy₁).const_mul a
    have hint2 : Integrable (fun z ↦ b * g (y₂ - ω z)) ν := (hint y₂ hy₂).const_mul b
    have hint12 : Integrable (fun z ↦ a * g (y₁ - ω z) + b * g (y₂ - ω z)) ν := hint1.add hint2
    have hle := integral_mono_ae (hint _ hy) hint12 hae_le
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hle
    simp only [smul_eq_mul, stateActionCost_def, g] at hle ⊢; linarith
  have hContIcc : ∀ a ≤ xU, ContinuousOn (stateActionCost ν c f Jnext ω) (Set.Icc a xU) := by
    intro a ha; obtain ⟨B, hB⟩ := hint_Icc a ha
    have hDom : ContinuousOn (fun y ↦ ∫ z, gtilde (y - ω z) ∂ν) (Set.Icc a xU) :=
      MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ B)
        (fun _ _ ↦ (hgt_cont.measurable.comp (measurable_const.sub hωm)).aestronglyMeasurable)
        (fun y hy ↦ (hB y hy).1) (integrable_const B)
        (Filter.Eventually.of_forall fun _ ↦
          (hgt_cont.comp (continuous_id.sub continuous_const)).continuousOn)
    have hInt := hDom.congr fun y hy ↦ integral_congr_ae (hae_eq y hy.2)
    exact ((continuous_const.mul continuous_id).continuousOn.add hInt).congr fun y _ ↦
      stateActionCost_def ν c f Jnext ω y
  refine ⟨hConv, fun y hy ↦ ?_⟩
  have hy' : y ≤ xU := hy
  have hmem : Set.Icc (y - 1) xU ∈ nhdsWithin y (Set.Iic xU) :=
    mem_nhdsWithin.2 ⟨Set.Ioi (y - 1), isOpen_Ioi, sub_lt_self y zero_lt_one,
      fun _ hu ↦ ⟨le_of_lt hu.1, hu.2⟩⟩
  exact ((hContIcc (y - 1) (by linarith)) y ⟨by linarith, hy'⟩).mono_of_mem_nhdsWithin hmem

/-- Under a convex stage penalty `f` on `ℝ` and stage-wise probability measures `μ k` under which
`ω k` is measurable and supported a.e. in `[d k, D k]` (`0 ≤ d k ≤ D k`, `xL + D k ≤ xU`),
`bellmanCostToGo` is convex and continuous on `Set.Iic xU` (`k ≤ T`) and `stateActionCost` is
convex and continuous on `Set.Icc (xL + D k) xU` (`k < T`). -/
theorem convexOn_bellmanCostToGo_of_convexOn_penalty
    {T : ℕ} {μ : ℕ → Measure Ω} {c : ℝ} {f : ℝ → ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {d D : ℕ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k)) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) :
    (∀ k ≤ T, ConvexOn ℝ (Set.Iic xU) (bellmanCostToGo T μ c f ω xL xU D k) ∧
      ContinuousOn (bellmanCostToGo T μ c f ω xL xU D k) (Set.Iic xU)) ∧
    (∀ k < T, ConvexOn ℝ (Set.Icc (xL + D k) xU)
        (stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k)) ∧
      ContinuousOn (stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k))
        (Set.Icc (xL + D k) xU)) := by
  have hJ : ∀ m ≤ T, ConvexOn ℝ (Set.Iic xU) (bellmanCostToGo T μ c f ω xL xU D (T - m)) ∧
      ContinuousOn (bellmanCostToGo T μ c f ω xL xU D (T - m)) (Set.Iic xU) := by
    intro m hm; induction m with
    | zero =>
      simp only [Nat.sub_zero]; rw [funext (bellmanCostToGo_terminal T μ c f ω xL xU D)]
      exact ⟨convexOn_const 0 (convex_Iic xU), continuousOn_const⟩
    | succ m ih =>
      have hk_eq : T - (m + 1) + 1 = T - m := by omega
      set k := T - (m + 1); have hkT : k < T := by omega
      obtain ⟨hJn_conv, hJn_cont⟩ := ih (Nat.le_of_succ_le hm)
      rw [← hk_eq] at hJn_conv hJn_cont
      have hPk : IsProbabilityMeasure (μ k) := hProb k hkT
      obtain ⟨hd0, _, hfeas⟩ := hbounds k hkT
      obtain ⟨hQ_conv_Iic, hQ_cont_Iic⟩ := convexOn_and_continuousOn_stateActionCost hf
        hJn_conv hJn_cont (hωm k hkT) hd0 (hsupp k hkT)
      have hQ_conv := hQ_conv_Iic.subset Set.Icc_subset_Iic_self (convex_Icc (xL + D k) xU)
      have hQ_cont := hQ_cont_Iic.mono (Set.Icc_subset_Iic_self (a := xL + D k))
      obtain ⟨M, hM_mem, hM_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hfeas) hQ_cont
      let ystar : ℝ → ℝ := fun x ↦ x + optimalRequestOfThreshold xL xU (D k) M x
      have hystar_cont : Continuous ystar :=
        continuous_id.add (continuous_optimalRequestOfThreshold xL xU (D k) M)
      have hystar_maps : MapsTo ystar (Set.Iic xU) (Set.Icc (xL + D k) xU) := fun x hx ↦ by
        have hfx :=
          (isLeast_optimalRequestOfThreshold_of_isMinOn_Icc (c := c) hQ_conv hM_mem hM_min hx).1.2
        exact ⟨(bellmanFeasible_iff.1 hfx).2.1, (bellmanFeasible_iff.1 hfx).2.2⟩
      exact ⟨convexOn_bellmanCostToGo_of_convexOn_stateActionCost hkT hfeas hQ_conv,
        ((hQ_cont.comp hystar_cont.continuousOn hystar_maps).sub
          (continuous_const.mul continuous_id).continuousOn).congr fun x hx ↦
          bellmanCostToGo_eq_of_isLeast hkT
            (isLeast_optimalRequestOfThreshold_of_isMinOn_Icc (c := c) hQ_conv hM_mem hM_min hx).2⟩
  have hJ_all : ∀ k ≤ T, ConvexOn ℝ (Set.Iic xU) (bellmanCostToGo T μ c f ω xL xU D k) ∧
      ContinuousOn (bellmanCostToGo T μ c f ω xL xU D k) (Set.Iic xU) := fun k hk ↦ by
    have hsub : T - (T - k) = k := by omega
    simpa [hsub] using hJ (T - k) (by omega)
  refine ⟨hJ_all, fun k hk ↦ ?_⟩
  have hPk : IsProbabilityMeasure (μ k) := hProb k hk
  obtain ⟨hJn_conv, hJn_cont⟩ := hJ_all (k + 1) hk
  obtain ⟨hQ_conv, hQ_cont⟩ := convexOn_and_continuousOn_stateActionCost hf hJn_conv hJn_cont
    (hωm k hk) (hbounds k hk).1 (hsupp k hk)
  exact ⟨hQ_conv.subset Set.Icc_subset_Iic_self (convex_Icc _ _),
    hQ_cont.mono Set.Icc_subset_Iic_self⟩

/-- Under a convex stage penalty `f` and stage-wise bounded-support probability laws for `ω`, at
every stage `k < T` there exists `M ∈ Set.Icc (xL + D k) xU` independent of `x` minimizing
`stateActionCost` on `Set.Icc (xL + D k) xU` such that `optimalRequestOfThreshold xL xU (D k) M x`
is feasible, solves the single-stage minimization, and achieves `bellmanCostToGo` for `x ≤ xU`. -/
theorem exists_threshold_bellmanCostToGo
    {T : ℕ} {μ : ℕ → Measure Ω} {c : ℝ} {f : ℝ → ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {d D : ℕ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hProb : ∀ j < T, IsProbabilityMeasure (μ j)) (hωm : ∀ j < T, Measurable (ω j))
    (hbounds : ∀ j < T, 0 ≤ d j ∧ d j ≤ D j ∧ xL + D j ≤ xU)
    (hsupp : ∀ j < T, ∀ᵐ z ∂(μ j), ω j z ∈ Set.Icc (d j) (D j)) {k : ℕ} (hk : k < T) :
    let Q := stateActionCost (μ k) c f (bellmanCostToGo T μ c f ω xL xU D (k + 1)) (ω k)
    ∃ M ∈ Set.Icc (xL + D k) xU, IsMinOn Q (Set.Icc (xL + D k) xU) M ∧ ∀ x ≤ xU,
      let Nstar := optimalRequestOfThreshold xL xU (D k) M x
      (0 ≤ Nstar ∧ bellmanFeasible xL xU (D k) x (x + Nstar)) ∧
        IsLeast ((fun N ↦ Q (x + N) - c * x) '' {N | 0 ≤ N ∧ bellmanFeasible xL xU (D k) x (x + N)})
          (Q (x + Nstar) - c * x) ∧
        bellmanCostToGo T μ c f ω xL xU D k x = Q (x + Nstar) - c * x := by
  dsimp only
  obtain ⟨_, hQ_all⟩ :=
    convexOn_bellmanCostToGo_of_convexOn_penalty (c := c) hf hProb hωm hbounds hsupp
  obtain ⟨hQ_conv, hQ_cont⟩ := hQ_all k hk
  obtain ⟨M, hM_mem, hM_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (hbounds k hk).2.2) hQ_cont
  refine ⟨M, hM_mem, hM_min, fun x hx ↦ ?_⟩
  obtain ⟨hN_feas, hLeast⟩ :=
    isLeast_optimalRequestOfThreshold_of_isMinOn_Icc (c := c) hQ_conv hM_mem hM_min hx
  exact ⟨hN_feas, hLeast, bellmanCostToGo_eq_of_isLeast hk hLeast⟩

end BackwardInduction

/-! ### 3. Multi-Stage Stochastic Control Verification (`eq:cost_function_N`, `eq:cost_function_a`)
-/

section MultiStageVerification

private lemma exists_measurable_prefix_inventoryTrajectory {Ω : Type*} {T : ℕ} {x0 : ℝ}
    {π : ℕ → ℝ → ℝ} (hπm : ∀ j < T, Measurable (π j)) (ω : ℕ → Ω → ℝ) :
    ∀ k ≤ T, ∃ Φ : (Finset.range k → ℝ) → ℝ, Measurable Φ ∧
      ∀ z, inventoryTrajectory x0 π ω k z = Φ (fun j : Finset.range k ↦ ω j.1 z) := by
  intro k hk; induction k with
  | zero => exact ⟨fun _ ↦ x0, measurable_const, fun z ↦ inventoryTrajectory_zero x0 π ω z⟩
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    obtain ⟨Φ, hΦm, hΦeq⟩ := ih (Nat.le_of_lt hkT)
    let proj : (Finset.range (k + 1) → ℝ) → (Finset.range k → ℝ) :=
      fun v j ↦ v ⟨j.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 j.2))⟩
    have hxk : Measurable (fun v ↦ Φ (proj v)) :=
      hΦm.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    refine ⟨fun v ↦ Φ (proj v) + π k (Φ (proj v)) - v ⟨k, Finset.self_mem_range_succ k⟩,
      (hxk.add ((hπm k hkT).comp hxk)).sub (measurable_pi_apply _), fun z ↦ ?_⟩
    rw [inventoryTrajectory_succ, hΦeq z]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Admissible stage-wise Markov ordering policy `π : ℕ → ℝ → ℝ` over horizon `T`: measurable at
each stage `k < T`, nonnegative, and mapping `[xL, xU]` into feasible post-order stock. -/
def IsAdmissiblePolicy (T : ℕ) (xL xU : ℝ) (D : ℕ → ℝ) (π : ℕ → ℝ → ℝ) : Prop :=
  (∀ k < T, Measurable (π k)) ∧
    (∀ k < T, ∀ x ∈ Set.Icc xL xU, 0 ≤ π k x ∧ bellmanFeasible xL xU (D k) x (x + π k x))

/-- Definitional unfolding of `IsAdmissiblePolicy`. -/
lemma isAdmissiblePolicy_def (T : ℕ) (xL xU : ℝ) (D : ℕ → ℝ) (π : ℕ → ℝ → ℝ) :
    IsAdmissiblePolicy T xL xU D π =
      ((∀ k < T, Measurable (π k)) ∧
        (∀ k < T, ∀ x ∈ Set.Icc xL xU, 0 ≤ π k x ∧ bellmanFeasible xL xU (D k) x (x + π k x))) := by
  rfl

/-- Characterization of `IsAdmissiblePolicy`. -/
@[simp, grind =]
theorem isAdmissiblePolicy_iff {T : ℕ} {xL xU : ℝ} {D : ℕ → ℝ} {π : ℕ → ℝ → ℝ} :
    IsAdmissiblePolicy T xL xU D π ↔
      (∀ k < T, Measurable (π k)) ∧
        (∀ k < T, ∀ x ∈ Set.Icc xL xU, 0 ≤ π k x ∧ bellmanFeasible xL xU (D k) x (x + π k x)) := by
  rfl

/-- Multi-stage expected total production and shortage or holding penalty cost over horizon `T`
under probability measure `P`, initial inventory `x0`, demand process `ω`, and Markov policy `π`.
-/
noncomputable def multiStageExpectedCost (T : ℕ) (P : Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (x0 : ℝ) (π : ℕ → ℝ → ℝ) : ℝ :=
  ∫ z, ∑ k ∈ Finset.range T,
    (c * π k (inventoryTrajectory x0 π ω k z) +
      f (inventoryTrajectory x0 π ω k z + π k (inventoryTrajectory x0 π ω k z) - ω k z)) ∂P

/-- Definitional unfolding of `multiStageExpectedCost`. -/
lemma multiStageExpectedCost_def (T : ℕ) (P : Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (x0 : ℝ) (π : ℕ → ℝ → ℝ) :
    multiStageExpectedCost T P c f ω x0 π =
      ∫ z, ∑ k ∈ Finset.range T,
        (c * π k (inventoryTrajectory x0 π ω k z) +
          f (inventoryTrajectory x0 π ω k z +
            π k (inventoryTrajectory x0 π ω k z) - ω k z)) ∂P := by
  rfl

/-- Rewrites each stage summand of `multiStageExpectedCost` in terms of the post-order on-hand
stock `yk = xk + π k xk` as `c * (yk - xk) + f (yk - ω k z)`. -/
theorem multiStageExpectedCost_eq_onHand (T : ℕ) (P : Measure Ω) (c : ℝ) (f : ℝ → ℝ)
    (ω : ℕ → Ω → ℝ) (x0 : ℝ) (π : ℕ → ℝ → ℝ) :
    multiStageExpectedCost T P c f ω x0 π =
      ∫ z, ∑ k ∈ Finset.range T,
        (let xk := inventoryTrajectory x0 π ω k z
         let yk := xk + π k xk
         c * (yk - xk) + f (yk - ω k z)) ∂P := by
  simp [multiStageExpectedCost]

private lemma measurable_and_indepFun_inventoryTrajectory {P : Measure Ω} {T : ℕ} {x0 : ℝ}
    {π : ℕ → ℝ → ℝ} {ω : ℕ → Ω → ℝ} (hIndep : iIndepFun ω P) (hωm : ∀ j, Measurable (ω j))
    (hπm : ∀ j < T, Measurable (π j)) {k : ℕ} (hk : k ≤ T) :
    Measurable (inventoryTrajectory x0 π ω k) ∧
      IndepFun (inventoryTrajectory x0 π ω k) (ω k) P := by
  obtain ⟨Φ, hΦm, hΦeq⟩ := exists_measurable_prefix_inventoryTrajectory hπm ω k hk
  have htraj_eq : inventoryTrajectory x0 π ω k =
      Φ ∘ (fun z (j : Finset.range k) ↦ ω j.1 z) := funext hΦeq
  have hm : Measurable (inventoryTrajectory x0 π ω k) :=
    htraj_eq ▸ hΦm.comp (Measurable.of_eval fun j ↦ hωm j.1)
  have hind_fin := hIndep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) (by simp) hωm
  let evalk : (({k} : Finset ℕ) → ℝ) → ℝ := fun u ↦ u ⟨k, Finset.mem_singleton_self k⟩
  have hind_comp := hind_fin.comp hΦm (measurable_pi_apply (a := ⟨k, Finset.mem_singleton_self k⟩))
  have hω_eq : evalk ∘ (fun z (j : ({k} : Finset ℕ)) ↦ ω j.1 z) = ω k := rfl
  rw [← htraj_eq, hω_eq] at hind_comp; exact ⟨hm, hind_comp⟩

private lemma ae_all_lt_mem_Icc {P : Measure Ω} {d D : ℕ → ℝ} {ω : ℕ → Ω → ℝ} :
    ∀ T : ℕ, (∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k)) →
      ∀ᵐ z ∂P, ∀ k < T, ω k z ∈ Set.Icc (d k) (D k)
  | 0, _ => Filter.Eventually.of_forall fun _ k hk ↦ absurd hk (Nat.not_lt_zero k)
  | T + 1, h => by
    filter_upwards [ae_all_lt_mem_Icc T (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      h T (Nat.lt_succ_self T)] with z hzT hzlast k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · exact hzT k hlt
    · exact hzlast

private lemma sum_range_sub_succ (u : ℕ → ℝ) :
    ∀ T : ℕ, ∑ k ∈ Finset.range T, (u k - u (k + 1)) = u 0 - u T
  | 0 => by simp
  | T + 1 => by rw [Finset.sum_range_succ, sum_range_sub_succ u T]; ring

private lemma integral_sum_range {P : Measure Ω} (F : ℕ → Ω → ℝ) :
    ∀ T : ℕ, (∀ k ∈ Finset.range T, Integrable (F k) P) →
      ∫ z, (∑ k ∈ Finset.range T, F k z) ∂P = ∑ k ∈ Finset.range T, ∫ z, F k z ∂P
  | 0, _ => by simp
  | T + 1, h => by
    have hintT : ∀ k ∈ Finset.range T, Integrable (F k) P :=
      fun k hk ↦ h k (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))
    have hintSum : Integrable (fun z ↦ ∑ k ∈ Finset.range T, F k z) P := by
      clear h; induction T with
      | zero => simp
      | succ m ihm =>
        simp only [Finset.sum_range_succ]
        exact (ihm fun k hk ↦ hintT k (Finset.mem_range.2
          (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))).add (hintT m (Finset.self_mem_range_succ m))
    simp only [Finset.sum_range_succ]
    rw [integral_add hintSum (h T (Finset.self_mem_range_succ T)), integral_sum_range F T hintT]

private lemma multiStageExpectedCost_sub_bellmanCostToGo_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {c : ℝ} {f : ℝ → ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU x0 : ℝ} {d D : ℕ → ℝ} {π : ℕ → ℝ → ℝ}
    (hIndep : iIndepFun ω P) (hωm : ∀ j, Measurable (ω j))
    (hbounds : ∀ j < T, 0 ≤ d j ∧ d j ≤ D j ∧ xL + D j ≤ xU)
    (hsupp : ∀ j < T, ∀ᵐ z ∂P, ω j z ∈ Set.Icc (d j) (D j))
    (hf : ConvexOn ℝ Set.univ f) (hx0 : x0 ∈ Set.Icc xL xU)
    (hπ : IsAdmissiblePolicy T xL xU D π) :
    let J := bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D
    let X := inventoryTrajectory x0 π ω
    (∀ᵐ z ∂P, ∀ k ≤ T, X k z ∈ Set.Icc xL xU) ∧
      multiStageExpectedCost T P c f ω x0 π - J 0 x0 = ∑ k ∈ Finset.range T, ∫ z,
        (stateActionCost P c f (J (k + 1)) (ω k) (X k z + π k (X k z)) -
          c * X k z - J k (X k z)) ∂P := by
  dsimp only
  set J := bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D
  set X := inventoryTrajectory x0 π ω
  set gap : ℕ → Ω → ℝ := fun k z ↦
    stateActionCost P c f (J (k + 1)) (ω k) (X k z + π k (X k z)) - c * X k z - J k (X k z)
  obtain ⟨hJ_all, hQ_all⟩ := convexOn_bellmanCostToGo_of_convexOn_penalty (T := T)
    (μ := fun _ ↦ P) (c := c) (D := D) hf (fun _ _ ↦ inferInstance) (fun j _ ↦ hωm j) hbounds hsupp
  have hf_cont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  obtain ⟨hπm, hπfeas⟩ := isAdmissiblePolicy_iff.1 hπ
  have hleb : xL ≤ xU := hx0.1.trans hx0.2
  have hae_inv : ∀ᵐ z ∂P, ∀ k ≤ T, X k z ∈ Set.Icc xL xU :=
    (ae_all_lt_mem_Icc T hsupp).mono fun _ hz ↦ inventoryTrajectory_mem_Icc hx0
      (fun j hj x hx ↦ (hπfeas j hj x hx).2) (fun j hj ↦ (hbounds j hj).1) hz
  have hint_clamped : ∀ {a b : ℝ} {h : ℝ → ℝ} {Z : Ω → ℝ}, a ≤ b →
      ContinuousOn h (Set.Icc a b) → Measurable Z → (∀ᵐ z ∂P, Z z ∈ Set.Icc a b) →
      Integrable (fun z ↦ h (Z z)) P := by
    intro a b h Z hab hh hZm hZmem
    let hcl : ℝ → ℝ := fun u ↦ h (clampInterval a b u)
    have hhcl : Continuous hcl :=
      hh.comp_continuous (continuous_clampInterval a b) (clampInterval_mem_Icc hab)
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hh.norm
    have hbd : ∀ᵐ z ∂P, ‖hcl (Z z)‖ ≤ B := Filter.Eventually.of_forall fun z ↦
      hB ⟨clampInterval a b (Z z), clampInterval_mem_Icc hab _, rfl⟩
    refine (Integrable.of_bound (hhcl.measurable.comp hZm).aestronglyMeasurable B hbd).congr ?_
    filter_upwards [hZmem] with z hz; simp [hcl, clampInterval_of_mem_Icc hz]
  have hStage : ∀ k < T,
      Integrable (fun z ↦ c * π k (X k z) + f (X k z + π k (X k z) - ω k z)) P ∧
      ∫ z, (c * π k (X k z) + f (X k z + π k (X k z) - ω k z)) ∂P -
        (∫ z, J k (X k z) ∂P - ∫ z, J (k + 1) (X (k + 1) z) ∂P) = ∫ z, gap k z ∂P := by
    intro k hk
    set Yk : Ω → ℝ := fun z ↦ X k z + π k (X k z)
    set Qk := stateActionCost P c f (J (k + 1)) (ω k)
    obtain ⟨hXm, hXind⟩ := measurable_and_indepFun_inventoryTrajectory hIndep hωm hπm
      (Nat.le_of_lt hk)
    obtain ⟨hXnm, _⟩ := measurable_and_indepFun_inventoryTrajectory hIndep hωm hπm hk
    have hYm : Measurable Yk := hXm.add ((hπm k hk).comp hXm)
    have hYind : IndepFun Yk (ω k) P := hXind.comp (measurable_id.add (hπm k hk)) measurable_id
    obtain ⟨_, hdD, hfeas_k⟩ := hbounds k hk
    have hae_traj : ∀ᵐ z ∂P, X k z ∈ Set.Icc xL xU ∧ Yk z ∈ Set.Icc (xL + D k) xU ∧
        ω k z ∈ Set.Icc (d k) (D k) ∧ X (k + 1) z ∈ Set.Icc xL xU := by
      filter_upwards [hae_inv, hsupp k hk] with z hz hωz
      have hXkz : X k z ∈ Set.Icc xL xU := hz k (Nat.le_of_lt hk)
      exact ⟨hXkz, (bellmanFeasible_iff.1 (hπfeas k hk (X k z) hXkz).2).2, hωz, hz (k + 1) hk⟩
    have hint_Xk := hint_clamped hleb continuousOn_id hXm (hae_traj.mono fun _ h ↦ h.1)
    have hint_Yk := hint_clamped hfeas_k continuousOn_id hYm (hae_traj.mono fun _ h ↦ h.2.1)
    have hint_cπ : Integrable (fun z ↦ c * π k (X k z)) P := by
      rw [show (fun z ↦ c * π k (X k z)) = fun z ↦ c * Yk z - c * X k z by
        funext z; dsimp [Yk]; ring]
      exact (hint_Yk.const_mul c).sub (hint_Xk.const_mul c)
    have hint_f : Integrable (fun z ↦ f (Yk z - ω k z)) P := by
      rw [show (fun z ↦ f (Yk z - ω k z)) = fun z ↦ f (X (k + 1) z) from
        funext fun z ↦ by simp [X, Yk, inventoryTrajectory_succ]]
      exact hint_clamped hleb hf_cont.continuousOn hXnm (hae_traj.mono fun _ h ↦ h.2.2.2)
    have hint_Jk := hint_clamped hleb ((hJ_all k (Nat.le_of_lt hk)).2.mono Set.Icc_subset_Iic_self)
      hXm (hae_traj.mono fun _ h ↦ h.1)
    have hint_Jn := hint_clamped hleb ((hJ_all (k + 1) hk).2.mono Set.Icc_subset_Iic_self)
      hXnm (hae_traj.mono fun _ h ↦ h.2.2.2)
    have hint_Qk := hint_clamped hfeas_k (hQ_all k hk).2 hYm (hae_traj.mono fun _ h ↦ h.2.1)
    let g : ℝ → ℝ := fun u ↦ f u + J (k + 1) u
    have hg_cont : ContinuousOn g (Set.Icc xL xU) :=
      hf_cont.continuousOn.add ((hJ_all (k + 1) hk).2.mono Set.Icc_subset_Iic_self)
    let dC : ℝ × ℝ → ℝ := fun p ↦ clampInterval (xL + D k) xU p.1 - clampInterval (d k) (D k) p.2
    have hdC_cont : Continuous dC := ((continuous_clampInterval _ _).comp continuous_fst).sub
      ((continuous_clampInterval _ _).comp continuous_snd)
    have hdC_mem : ∀ p : ℝ × ℝ, dC p ∈ Set.Icc xL xU := fun p ↦ by
      have hy := clampInterval_mem_Icc hfeas_k p.1; have hw := clampInterval_mem_Icc hdD p.2
      exact ⟨by linarith [hy.1, hw.2], by linarith [hy.2, hw.1]⟩
    let Ψ : ℝ × ℝ → ℝ := fun p ↦ g (dC p)
    have hΨ_cont : Continuous Ψ := hg_cont.comp_continuous hdC_cont hdC_mem
    obtain ⟨BΨ, hBΨ⟩ := isCompact_Icc.bddAbove_image hg_cont.norm
    have hΨ_bd : ∀ p : ℝ × ℝ, ‖Ψ p‖ ≤ BΨ := fun p ↦ hBΨ ⟨dC p, hdC_mem p, rfl⟩
    have hProbY : IsProbabilityMeasure (P.map Yk) :=
      (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
    have hProbW : IsProbabilityMeasure (P.map (ω k)) :=
      (Measure.isProbabilityMeasure_map_iff (hωm k).aemeasurable).2 inferInstance
    have hΨ_prod : Integrable Ψ ((P.map Yk).prod (P.map (ω k))) :=
      Integrable.of_bound hΨ_cont.measurable.aestronglyMeasurable BΨ
        (Filter.Eventually.of_forall hΨ_bd)
    have hMapEq :=
      (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable (hωm k).aemeasurable).1 hYind
    let φ : ℝ → ℝ := fun y ↦ ∫ z', Ψ (y, ω k z') ∂P
    have hφ_cont : Continuous φ := continuousOn_univ.1 <|
      MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ BΨ)
        (fun _ _ ↦ (hΨ_cont.measurable.comp (measurable_const.prodMk (hωm k))).aestronglyMeasurable)
        (fun y _ ↦ Filter.Eventually.of_forall fun z' ↦ hΨ_bd (y, ω k z')) (integrable_const BΨ)
        (Filter.Eventually.of_forall fun _ ↦
          (hΨ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    have hFub : ∫ z, Ψ (Yk z, ω k z) ∂P = ∫ z, φ (Yk z) ∂P := by
      rw [← integral_map_of_stronglyMeasurable (hYm.prodMk (hωm k)) hΨ_cont.stronglyMeasurable,
        hMapEq, integral_prod Ψ hΨ_prod,
        ← integral_map_of_stronglyMeasurable hYm hφ_cont.stronglyMeasurable]
      exact integral_congr_ae <| Filter.Eventually.of_forall fun y ↦
        integral_map_of_stronglyMeasurable (hωm k)
          (hΨ_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
    have hLHS : ∫ z, (f (Yk z - ω k z) + J (k + 1) (X (k + 1) z)) ∂P = ∫ z, Ψ (Yk z, ω k z) ∂P := by
      refine integral_congr_ae ?_; filter_upwards [hae_traj] with z ⟨_, hYz, hωz, _⟩
      have hxn : X (k + 1) z = Yk z - ω k z := by simp [X, Yk, inventoryTrajectory_succ]
      simp [Ψ, dC, g, hxn, clampInterval_of_mem_Icc hYz, clampInterval_of_mem_Icc hωz]
    have hRHS : ∫ z, φ (Yk z) ∂P = ∫ z, (Qk (Yk z) - c * Yk z) ∂P := by
      refine integral_congr_ae ?_; filter_upwards [hae_traj] with z ⟨_, hYz, _, _⟩
      have hφ_val : φ (Yk z) = ∫ z', (f (Yk z - ω k z') + J (k + 1) (Yk z - ω k z')) ∂P := by
        refine integral_congr_ae ?_; filter_upwards [hsupp k hk] with z' hωz'
        simp [Ψ, dC, g, clampInterval_of_mem_Icc hYz, clampInterval_of_mem_Icc hωz']
      rw [hφ_val]; simp [Qk, stateActionCost_def]
    have hint_Qk_sub : Integrable (fun z ↦ Qk (Yk z) - c * X k z) P :=
      hint_Qk.sub (hint_Xk.const_mul c)
    have hint_rhs : Integrable (fun z ↦ Qk (Yk z) - c * Yk z) P := hint_Qk.sub (hint_Yk.const_mul c)
    have hId : ∫ z, (c * π k (X k z) + f (Yk z - ω k z)) ∂P + ∫ z, J (k + 1) (X (k + 1) z) ∂P =
        ∫ z, (Qk (Yk z) - c * X k z) ∂P := by
      rw [integral_add hint_cπ hint_f, add_assoc, ← integral_add hint_f hint_Jn,
        hLHS, hFub, hRHS, ← integral_add hint_cπ hint_rhs]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp [Yk]; ring)
    exact ⟨hint_cπ.add hint_f, by linarith [integral_sub hint_Qk_sub hint_Jk]⟩
  refine ⟨hae_inv, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | _
  · simp [multiStageExpectedCost, J]
  rw [multiStageExpectedCost_def,
    integral_sum_range _ T fun k hk ↦ (hStage k (Finset.mem_range.1 hk)).1]
  have hJ0 : ∫ z, J 0 (X 0 z) ∂P = J 0 x0 := by simp [X, inventoryTrajectory_zero]
  have hJT : ∫ z, J T (X T z) ∂P = 0 := by simp [J]
  have hTel := sum_range_sub_succ (fun k ↦ ∫ z, J k (X k z) ∂P) T
  rw [hJ0, hJT, sub_zero] at hTel
  have hSumGap : ∑ k ∈ Finset.range T, ∫ z, gap k z ∂P =
      (∑ k ∈ Finset.range T, ∫ z, (c * π k (X k z) + f (X k z + π k (X k z) - ω k z)) ∂P) -
        ∑ k ∈ Finset.range T, (∫ z, J k (X k z) ∂P - ∫ z, J (k + 1) (X (k + 1) z) ∂P) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ ((hStage k (Finset.mem_range.1 hk)).2).symm
  linarith

/-- Under mutually independent measurable stage demands supported a.e. in `[d k, D k]` and a convex
penalty `f`, for every initial state `x0 ∈ [xL, xU]` and admissible Markov policy `π`,
`bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0` lower-bounds
`multiStageExpectedCost T P c f ω x0 π`. -/
theorem bellmanCostToGo_le_multiStageExpectedCost
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {c : ℝ} {f : ℝ → ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU x0 : ℝ} {d D : ℕ → ℝ} {π : ℕ → ℝ → ℝ}
    (hIndep : iIndepFun ω P) (hωm : ∀ k, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k))
    (hf : ConvexOn ℝ Set.univ f) (hx0 : x0 ∈ Set.Icc xL xU)
    (hπ : IsAdmissiblePolicy T xL xU D π) :
    bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0 ≤
      multiStageExpectedCost T P c f ω x0 π := by
  set J := bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D
  set X := inventoryTrajectory x0 π ω
  obtain ⟨hae_inv, hDiff⟩ :=
    multiStageExpectedCost_sub_bellmanCostToGo_eq (c := c) hIndep hωm hbounds hsupp hf hx0 hπ
  obtain ⟨_, hQ_all⟩ := convexOn_bellmanCostToGo_of_convexOn_penalty (T := T)
    (μ := fun _ ↦ P) (c := c) (D := D) hf (fun _ _ ↦ inferInstance) (fun j _ ↦ hωm j) hbounds hsupp
  obtain ⟨_, hπfeas⟩ := isAdmissiblePolicy_iff.1 hπ
  have hNonneg : 0 ≤ ∑ k ∈ Finset.range T, ∫ z,
      (stateActionCost P c f (J (k + 1)) (ω k) (X k z + π k (X k z)) -
        c * X k z - J k (X k z)) ∂P := by
    refine Finset.sum_nonneg fun k hk_mem ↦ integral_nonneg_of_ae ?_
    have hk : k < T := Finset.mem_range.1 hk_mem
    have hBddIcc := convexOn_bddBelow_Icc (hQ_all k hk).1
    filter_upwards [hae_inv] with z hz
    have hBdd_x := hBddIcc.mono (Set.image_mono
      (s := {y : ℝ | bellmanFeasible xL xU (D k) (X k z) y}) (t := Set.Icc (xL + D k) xU)
      fun _ hy ↦ ⟨(bellmanFeasible_iff.1 hy).2.1, (bellmanFeasible_iff.1 hy).2.2⟩)
    dsimp only [J, Pi.zero_apply]
    rw [bellmanCostToGo_step T (fun _ ↦ P) c f ω xL xU D hk (X k z)]
    linarith [csInf_le hBdd_x ⟨X k z + π k (X k z),
      (hπfeas k hk (X k z) (hz k (Nat.le_of_lt hk))).2, rfl⟩]
  linarith

/-- If `M : ℕ → ℝ` minimizes stage-`k` `stateActionCost` on `Set.Icc (xL + D k) xU` for all
`k < T`, then the clamped threshold policy `fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x`
is admissible and attains `bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0`. -/
theorem multiStageExpectedCost_optimalRequestOfThreshold
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {c : ℝ} {f : ℝ → ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU x0 : ℝ} {d D M : ℕ → ℝ}
    (hIndep : iIndepFun ω P) (hωm : ∀ k, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k))
    (hf : ConvexOn ℝ Set.univ f) (hx0 : x0 ∈ Set.Icc xL xU)
    (hM : ∀ k < T, M k ∈ Set.Icc (xL + D k) xU ∧
      IsMinOn (stateActionCost P c f
        (bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D (k + 1)) (ω k))
        (Set.Icc (xL + D k) xU) (M k)) :
    let πstar : ℕ → ℝ → ℝ := fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x
    IsAdmissiblePolicy T xL xU D πstar ∧
      multiStageExpectedCost T P c f ω x0 πstar =
        bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0 := by
  dsimp only
  set πstar : ℕ → ℝ → ℝ := fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x
  set J := bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D
  obtain ⟨_, hQ_all⟩ := convexOn_bellmanCostToGo_of_convexOn_penalty (T := T)
    (μ := fun _ ↦ P) (c := c) (D := D) hf (fun _ _ ↦ inferInstance) (fun j _ ↦ hωm j) hbounds hsupp
  have hAdm : IsAdmissiblePolicy T xL xU D πstar :=
    isAdmissiblePolicy_iff.2 ⟨fun k _ ↦
      (continuous_optimalRequestOfThreshold xL xU (D k) (M k)).measurable,
      fun k hk _ hx ↦ (isLeast_optimalRequestOfThreshold_of_isMinOn_Icc (c := c) (hQ_all k hk).1
        (hM k hk).1 (hM k hk).2 hx.2).1⟩
  refine ⟨hAdm, ?_⟩
  obtain ⟨hae_inv, hDiff⟩ :=
    multiStageExpectedCost_sub_bellmanCostToGo_eq (c := c) hIndep hωm hbounds hsupp hf hx0 hAdm
  set X := inventoryTrajectory x0 πstar ω
  have hZero : ∑ k ∈ Finset.range T, ∫ z,
      (stateActionCost P c f (J (k + 1)) (ω k) (X k z + πstar k (X k z)) -
        c * X k z - J k (X k z)) ∂P = 0 := by
    refine Finset.sum_eq_zero fun k hk_mem ↦ ?_
    have hk : k < T := Finset.mem_range.1 hk_mem
    have hae_zero : (fun z ↦ stateActionCost P c f (J (k + 1)) (ω k) (X k z + πstar k (X k z)) -
        c * X k z - J k (X k z)) =ᶠ[ae P] fun _ ↦ 0 := by
      filter_upwards [hae_inv] with z hz
      have hLeast := (isLeast_optimalRequestOfThreshold_of_isMinOn_Icc (c := c)
        (hQ_all k hk).1 (hM k hk).1 (hM k hk).2 (hz k (Nat.le_of_lt hk)).2).2
      have hEq := bellmanCostToGo_eq_of_isLeast (μ := fun _ ↦ P) hk hLeast
      dsimp only [J] at *; linarith
    simpa using integral_congr_ae hae_zero
  linarith

/-- Under mutually independent bounded-support stage demands and a convex penalty `f`, for every
`x0 ∈ [xL, xU]` there exists `M : ℕ → ℝ` minimizing each stage-`k` `stateActionCost` on
`Set.Icc (xL + D k) xU` whose clamped threshold policy is admissible and attains
`bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0`. -/
theorem exists_threshold_multiStageExpectedCost
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {c : ℝ} {f : ℝ → ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU x0 : ℝ} {d D : ℕ → ℝ}
    (hIndep : iIndepFun ω P) (hωm : ∀ k, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k))
    (hf : ConvexOn ℝ Set.univ f) (hx0 : x0 ∈ Set.Icc xL xU) :
    ∃ M : ℕ → ℝ,
      (∀ k < T, M k ∈ Set.Icc (xL + D k) xU ∧
        IsMinOn (stateActionCost P c f
          (bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D (k + 1)) (ω k))
          (Set.Icc (xL + D k) xU) (M k)) ∧
      IsAdmissiblePolicy T xL xU D (fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x) ∧
      multiStageExpectedCost T P c f ω x0
        (fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x) =
        bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0 := by
  classical
  have hex : ∀ k < T, ∃ Mk ∈ Set.Icc (xL + D k) xU,
      IsMinOn (stateActionCost P c f
        (bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D (k + 1)) (ω k))
        (Set.Icc (xL + D k) xU) Mk := fun k hk ↦ by
    obtain ⟨Mk, hMk_mem, hMk_min, _⟩ := exists_threshold_bellmanCostToGo (T := T)
      (μ := fun _ ↦ P) (c := c) (D := D) hf (fun _ _ ↦ inferInstance) (fun j _ ↦ hωm j) hbounds
      hsupp hk
    exact ⟨Mk, hMk_mem, hMk_min⟩
  let M : ℕ → ℝ := fun k ↦ if hk : k < T then (hex k hk).choose else 0
  have hM : ∀ k < T, M k ∈ Set.Icc (xL + D k) xU ∧
      IsMinOn (stateActionCost P c f
        (bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D (k + 1)) (ω k))
        (Set.Icc (xL + D k) xU) (M k) := fun k hk ↦ by simpa [M, hk] using (hex k hk).choose_spec
  obtain ⟨hAdm, hEq⟩ :=
    multiStageExpectedCost_optimalRequestOfThreshold hIndep hωm hbounds hsupp hf hx0 hM
  exact ⟨M, hM, hAdm, hEq⟩

/-- Under mutually independent bounded-support stage demands and a convex penalty `f`, for every
`x0 ∈ [xL, xU]` the initial Bellman cost-to-go `bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0`
is the least multi-stage expected cost over all admissible Markov policies. -/
theorem isLeast_multiStageExpectedCost
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} {c : ℝ} {f : ℝ → ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU x0 : ℝ} {d D : ℕ → ℝ}
    (hIndep : iIndepFun ω P) (hωm : ∀ k, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k))
    (hf : ConvexOn ℝ Set.univ f) (hx0 : x0 ∈ Set.Icc xL xU) :
    IsLeast (multiStageExpectedCost T P c f ω x0 '' {π | IsAdmissiblePolicy T xL xU D π})
      (bellmanCostToGo T (fun _ ↦ P) c f ω xL xU D 0 x0) := by
  obtain ⟨M, _, hAdm, hEq⟩ :=
    exists_threshold_multiStageExpectedCost (c := c) hIndep hωm hbounds hsupp hf hx0
  refine ⟨⟨fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x, hAdm, hEq⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact bellmanCostToGo_le_multiStageExpectedCost hIndep hωm hbounds hsupp hf hx0 hπ

end MultiStageVerification

end Papers.arxiv_2209_04789
