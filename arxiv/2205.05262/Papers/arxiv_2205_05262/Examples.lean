/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Tanabe, Ellen H. Fukuda, Nobuo
   Yamashita, "A globally convergent fast iterative shrinkage-thresholding algorithm with a new
   momentum factor for single and multi-objective convex optimization", arXiv:2205.05262 (v1),
   https://arxiv.org/abs/2205.05262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2205_05262.IterateConvergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Test Instances, Non-Degenerate Witnesses, and Proposition 2 Counterexample

Concrete instantiations of the generalized accelerated proximal-gradient algorithm (`accPGX`) and
counterexample analysis for Hiroki Tanabe, Ellen H. Fukuda, and Nobuo Yamashita, *A globally
convergent fast iterative shrinkage-thresholding algorithm with a new momentum factor for single and
multi-objective convex optimization* (`arXiv:2205.05262v1`).

## Main declarations

* `jos1Target`, `jos1Init`, `jos1F`, `jos1Grad`, `jos1G`, `jos1L`: the bi-objective quadratic test
  problem `(JOS1)` (`\label{eq:JOS1}`) on `EuclideanSpace ℝ (Fin 2)` initialized at `(0, 2)`.
* `jos1Init_not_mem_weakParetoOpt`, `jos1_hasBoundedLevelRadius`, `zero_lt_levelRadius_jos1`,
  `jos1_accPGX_one_ne_init`, `jos1_accPGX_tendsto_weakParetoOpt`: non-degeneracy (`x^0 ∉ X*`,
  `0 < R`, `x^1 ≠ x^0`) and global convergence of Algorithm 3.1 on `(JOS1)`.
* `nonnegOrthantG`, `effDomain_nonnegOrthantG_ne_univ`,
  `jos1_nonnegOrthant_init_not_mem_weakParetoOpt`,
  `jos1_nonnegOrthant_accPGX_tendsto_weakParetoOpt`: constrained nonsmooth composite witness
  with `g_i = χ_{[0, ∞)^2}` (`\label{eq:indicator}`) and `effDomain g ≠ Set.univ`.
* `prop2_counterexample_outside_effDomain`: counterexample showing Proposition 2
  (`\label{thm:acc prox termination}`) fails without `y ∈ dom F` when `m ≥ 2` and `dom g_i`
  differ.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2205_05262

/-! ### Private calculus, convexity, and indicator helpers -/

private lemma convexOn_half_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x - c‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc
      (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by module
  have hn : ‖a • (x - c) + b • (y - c)‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖(a • x + b • y) - c‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 := by
    rw [hsub]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hring : (a + b) * (a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2) -
      (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 = a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by ring
  rw [hab, one_mul] at hring
  have hnonneg : 0 ≤ a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

private lemma hasLipschitzGrad_half_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)
    have h2 : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const c
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using h1.comp x h2
  · rw [sub_sub_sub_cancel_right, one_mul]

private lemma convex_epigraph_const_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    Convex ℝ {q : E × ℝ | (0 : EReal) ≤ (q.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb _
  simp only [mem_ofPred_eq, EReal.coe_nonneg] at hr₁ hr₂ ⊢
  exact add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)

private lemma ite_zero_top_ne_bot {E : Type*} (P : E → Prop) [DecidablePred P] (x : E) :
    (if P x then (0 : EReal) else ⊤) ≠ ⊥ := by
  split_ifs <;> simp

private lemma convex_epigraph_ite_zero_top
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {P : E → Prop} [DecidablePred P]
    (hP : Convex ℝ {x : E | P x}) :
    Convex ℝ {q : E × ℝ | (if P q.1 then (0 : EReal) else ⊤) ≤ (q.2 : EReal)} := by
  have heq : {q : E × ℝ | (if P q.1 then (0 : EReal) else ⊤) ≤ (q.2 : EReal)} =
      {q : E × ℝ | P q.1 ∧ 0 ≤ q.2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq]
    split_ifs with hx <;> simp [hx]
  rw [heq]
  rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ a b ha hb hab
  exact ⟨hP hx₁ hx₂ ha hb hab, add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)⟩

private lemma lowerSemicontinuous_ite_zero_top
    {E : Type*} [TopologicalSpace E] {P : E → Prop} [DecidablePred P]
    (hP : IsClosed {x : E | P x}) :
    LowerSemicontinuous (fun x : E ↦ if P x then (0 : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  cases r with
  | top => simp
  | bot =>
    have heq : (fun x : E ↦ if P x then (0 : EReal) else ⊤) ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact ite_zero_top_ne_bot P x
    rw [heq]
    exact isClosed_empty
  | coe r =>
    by_cases hr : 0 ≤ r
    · have heq : (fun x : E ↦ if P x then (0 : EReal) else ⊤) ⁻¹' Iic (r : EReal) =
          {x : E | P x} := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        split_ifs with hx <;> simp [hx, hr]
      rw [heq]
      exact hP
    · have heq : (fun x : E ↦ if P x then (0 : EReal) else ⊤) ⁻¹' Iic (r : EReal) = ∅ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        split_ifs
        · simpa only [← EReal.coe_zero, EReal.coe_le_coe_iff] using hr
        · exact not_le_of_gt (EReal.coe_lt_top r)
      rw [heq]
      exact isClosed_empty

/-! ### Section 1: Non-degenerate intended-domain witness on `(JOS1)` (`\label{eq:JOS1}`) -/

section JOS1

/-- Target vector `(2, 2)` in the second objective of `(JOS1)` (`\label{eq:JOS1}`). -/
@[expose] def jos1Target : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 2]

/-- Non-Pareto initial point `(0, 2)` for `(JOS1)`. -/
@[expose] def jos1Init : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 2]

/-- Smooth quadratic objective components `f_1(x) = ‖x‖^2 / 2` and `f_2(x) = ‖x - (2, 2)‖^2 / 2`
of `(JOS1)` (`\label{eq:JOS1}`). -/
@[expose] def jos1F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ ‖x‖ ^ 2 / 2, fun x ↦ ‖x - jos1Target‖ ^ 2 / 2]

/-- Gradients `∇f_1(x) = x` and `∇f_2(x) = x - (2, 2)` of `(JOS1)`. -/
@[expose] def jos1Grad : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![id, fun x ↦ x - jos1Target]

/-- Nonsmooth parts `g_1 = g_2 = 0` for the unconstrained `(JOS1)` instance. -/
@[expose] def jos1G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal :=
  fun _ _ ↦ 0

/-- Component Lipschitz constants `L_1 = L_2 = 1` for `(JOS1)`. -/
@[expose] def jos1L : Fin 2 → ℝ :=
  fun _ ↦ 1

private lemma euclideanFin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]

private lemma jos1Init_norm_sq : ‖jos1Init‖ ^ 2 = 4 := by
  rw [euclideanFin2_norm_sq]
  simp [jos1Init]
  norm_num

private lemma jos1Init_norm : ‖jos1Init‖ = 2 := by
  have h1 : ‖jos1Init‖ = Real.sqrt (2 ^ 2) := by
    rw [show (2 : ℝ) ^ 2 = ‖jos1Init‖ ^ 2 by linarith [jos1Init_norm_sq],
      Real.sqrt_sq (norm_nonneg _)]
  rw [h1, Real.sqrt_sq (by norm_num)]

private lemma jos1_sum_norm_sq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 + ‖w - jos1Target‖ ^ 2 = 2 * ‖w - WithLp.toLp 2 ![1, 1]‖ ^ 2 + 4 := by
  set m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hm_sq : ‖m‖ ^ 2 = 2 := by
    rw [euclideanFin2_norm_sq]
    simp [m]
    norm_num
  have htarg : jos1Target = (2 : ℝ) • m := by
    ext j
    fin_cases j <;> simp [jos1Target, m]
  have hw1 : w = (w - m) + m := by abel
  have hw2 : w - jos1Target = (w - m) - m := by rw [htarg]; module
  have hadd := norm_add_sq_real (w - m) m
  have hsub := norm_sub_sq_real (w - m) m
  rw [← hw1] at hadd
  rw [← hw2] at hsub
  linarith

/-- Convexity of each smooth component `jos1F i` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem jos1F_convexOn (i : Fin 2) : ConvexOn ℝ Set.univ (jos1F i) := by
  fin_cases i
  · dsimp [jos1F]
    simpa only [sub_zero] using convexOn_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 2))
  · exact convexOn_half_norm_sub_sq jos1Target

/-- `jos1Grad i` is a `1`-Lipschitz gradient of `jos1F i` for each `i : Fin 2`. -/
theorem jos1F_hasLipschitzGrad (i : Fin 2) :
    TauCeti.HasLipschitzGrad (jos1L i) (jos1F i) (jos1Grad i) := by
  fin_cases i
  · dsimp [jos1L, jos1F, jos1Grad]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  · exact hasLipschitzGrad_half_norm_sub_sq jos1Target

private lemma jos1_midpoint_lt_init (i : Fin 2) :
    jos1F i (WithLp.toLp 2 ![1, 1]) < jos1F i jos1Init := by
  fin_cases i <;>
    · dsimp [jos1F]
      rw [euclideanFin2_norm_sq, euclideanFin2_norm_sq]
      simp [jos1Target, jos1Init]
      norm_num

/-- The initial point `jos1Init = (0, 2)` is strictly dominated by `(1, 1)` and hence is not
weakly Pareto optimal for `(JOS1)`. -/
theorem jos1Init_not_mem_weakParetoOpt :
    jos1Init ∉ weakParetoOpt jos1F jos1G := by
  rw [mem_weakParetoOpt_iff]
  push Not
  refine ⟨WithLp.toLp 2 ![1, 1], fun i ↦ ?_⟩
  rw [objective_def, objective_def]
  simp only [jos1G, add_zero, EReal.coe_lt_coe_iff]
  exact jos1_midpoint_lt_init i

private lemma jos1_hasBoundedLevelRadius_of
    {g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal}
    (hg_eq : ∀ i x, g i x = 0 ∨ g i x = ⊤)
    (hg_closed : IsClosed (effDomain g))
    (hx₀ : jos1Init ∈ effDomain g) :
    HasBoundedLevelRadius jos1F g jos1Init := by
  have hg_zero : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ effDomain g → ∀ i, g i x = 0 :=
    fun hx i ↦ (hg_eq i _).resolve_right (hx i)
  have hlvl_iff : ∀ {x w : EuclideanSpace ℝ (Fin 2)}, x ∈ effDomain g →
      (w ∈ levelSet jos1F g (objective jos1F g x) ↔
        w ∈ effDomain g ∧ jos1F 0 w ≤ jos1F 0 x ∧ jos1F 1 w ≤ jos1F 1 x) := by
    intro x w hx
    constructor
    · intro hw
      have hw_dom := mem_effDomain_of_mem_levelSet hx hw
      have h0 := hw 0
      have h1 := hw 1
      rw [objective_def, objective_def, hg_zero hw_dom 0, hg_zero hx 0, add_zero, add_zero,
        EReal.coe_le_coe_iff] at h0
      rw [objective_def, objective_def, hg_zero hw_dom 1, hg_zero hx 1, add_zero, add_zero,
        EReal.coe_le_coe_iff] at h1
      exact ⟨hw_dom, h0, h1⟩
    · rintro ⟨hw_dom, h0, h1⟩ i
      rw [objective_def, objective_def, hg_zero hw_dom i, hg_zero hx i, add_zero, add_zero,
        EReal.coe_le_coe_iff]
      fin_cases i <;> assumption
  have hcont : ∀ i, Continuous (jos1F i) := fun i ↦ (jos1F_hasLipschitzGrad i).continuous
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hx_dom := mem_effDomain_of_mem_levelSet hx₀ hx
    set Sx : Set (EuclideanSpace ℝ (Fin 2)) := levelSet jos1F g (objective jos1F g x)
    have hSx_eq : Sx =
        effDomain g ∩ ({w | jos1F 0 w ≤ jos1F 0 x} ∩ {w | jos1F 1 w ≤ jos1F 1 x}) := by
      ext w; exact hlvl_iff hx_dom
    have hSx_closed : IsClosed Sx := by
      rw [hSx_eq]
      exact hg_closed.inter ((isClosed_le (hcont 0) continuous_const).inter
        (isClosed_le (hcont 1) continuous_const))
    have hSx_sub : Sx ⊆ Metric.closedBall 0 ‖x‖ := by
      intro w hw
      have h0 : jos1F 0 w ≤ jos1F 0 x := (hlvl_iff hx_dom).1 hw |>.2.1
      dsimp [jos1F] at h0
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle := Real.le_sqrt_of_sq_le (show ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 by linarith)
      rwa [Real.sqrt_sq (norm_nonneg x)] at hle
    have hSx_compact : IsCompact Sx :=
      (isCompact_closedBall 0 ‖x‖).of_isClosed_subset hSx_closed hSx_sub
    obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
      hSx_compact.exists_isMinOn ⟨x, fun _ ↦ le_rfl⟩ ((hcont 0).add (hcont 1)).continuousOn
    have hxStar_dom := (hlvl_iff hx_dom).1 hxStar_mem |>.1
    refine ⟨xStar, ?_, fun i ↦ hxStar_mem i⟩
    rw [mem_weakParetoOpt_iff]
    intro w hw
    have hw_dom : w ∈ effDomain g := fun i hi ↦ by
      have hlt := hw i
      rw [objective_def, hi, EReal.coe_add_top] at hlt
      exact not_lt_of_ge le_top hlt
    have h0 := hw 0
    have h1 := hw 1
    rw [objective_def, objective_def, hg_zero hw_dom 0, hg_zero hxStar_dom 0, add_zero, add_zero,
      EReal.coe_lt_coe_iff] at h0
    rw [objective_def, objective_def, hg_zero hw_dom 1, hg_zero hxStar_dom 1, add_zero, add_zero,
      EReal.coe_lt_coe_iff] at h1
    have hxStar_le := (hlvl_iff hx_dom).1 hxStar_mem
    have hmin_le := hxStar_min ((hlvl_iff hx_dom).2
      ⟨hw_dom, h0.le.trans hxStar_le.2.1, h1.le.trans hxStar_le.2.2⟩)
    change jos1F 0 xStar + jos1F 1 xStar ≤ jos1F 0 w + jos1F 1 w at hmin_le
    linarith
  · refine ⟨16, ?_⟩
    rintro r ⟨FStar, ⟨xStar, ⟨_, hxStar_lvl⟩, rfl⟩, rfl⟩
    have hle_mem : sInf {d : ℝ | ∃ z : EuclideanSpace ℝ (Fin 2),
        objective jos1F g z = objective jos1F g xStar ∧ d = ‖z - jos1Init‖ ^ 2} ≤
        ‖xStar - jos1Init‖ ^ 2 :=
      csInf_le ⟨0, by rintro d ⟨z, _, rfl⟩; exact sq_nonneg _⟩ ⟨xStar, rfl, rfl⟩
    have h0 : jos1F 0 xStar ≤ jos1F 0 jos1Init := (hlvl_iff hx₀).1 hxStar_lvl |>.2.1
    dsimp [jos1F] at h0
    have hxStar_norm : ‖xStar‖ ≤ 2 := by
      have hle := Real.le_sqrt_of_sq_le (show ‖xStar‖ ^ 2 ≤ 4 by linarith [jos1Init_norm_sq])
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hdiff_norm : ‖xStar - jos1Init‖ ≤ 4 :=
      (norm_sub_le xStar jos1Init).trans (by linarith [jos1Init_norm])
    have hdiff_sq : ‖xStar - jos1Init‖ ^ 2 ≤ 16 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2]
    exact hle_mem.trans hdiff_sq

/-- Assumption 2.1 (`HasBoundedLevelRadius`) holds for `(JOS1)` from `jos1Init = (0, 2)`. -/
theorem jos1_hasBoundedLevelRadius :
    HasBoundedLevelRadius jos1F jos1G jos1Init :=
  jos1_hasBoundedLevelRadius_of (fun _ _ ↦ Or.inl rfl)
    (by
      have heq : effDomain jos1G = Set.univ := by ext x; simp [mem_effDomain_iff, jos1G]
      rw [heq]; exact isClosed_univ)
    (by simp [mem_effDomain_iff, jos1G])

/-- The level-set radius `R = levelRadius jos1F jos1G jos1Init` is strictly positive (`R ≥ 2 > 0`),
witnessed by the singleton Pareto fiber over `(1, 1)`. -/
theorem zero_lt_levelRadius_jos1 :
    0 < levelRadius jos1F jos1G jos1Init := by
  set m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hsum_m : ‖m‖ ^ 2 + ‖m - jos1Target‖ ^ 2 = 4 := by
    have h := jos1_sum_norm_sq m
    rwa [sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_add] at h
  have hm_opt : m ∈ weakParetoOpt jos1F jos1G := by
    rw [mem_weakParetoOpt_iff]
    intro w hw
    have hlt0 := hw 0
    have hlt1 := hw 1
    simp only [objective_def, jos1G, add_zero, EReal.coe_lt_coe_iff] at hlt0 hlt1
    have hsum_w : 4 ≤ ‖w‖ ^ 2 + ‖w - jos1Target‖ ^ 2 := by
      have h := jos1_sum_norm_sq w
      have hsq : 0 ≤ 2 * ‖w - m‖ ^ 2 := by positivity
      linarith
    dsimp [jos1F] at hlt0 hlt1
    linarith
  have hm_lvl : m ∈ levelSet jos1F jos1G (objective jos1F jos1G jos1Init) := by
    intro i
    rw [objective_def, objective_def]
    simp only [jos1G, add_zero, EReal.coe_le_coe_iff]
    exact (jos1_midpoint_lt_init i).le
  have hfiber :
      {d : ℝ | ∃ z : EuclideanSpace ℝ (Fin 2),
        objective jos1F jos1G z = objective jos1F jos1G m ∧ d = ‖z - jos1Init‖ ^ 2} =
      {‖m - jos1Init‖ ^ 2} := by
    ext d
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz_eq, rfl⟩
      have hz0 := congr_fun hz_eq 0
      have hz1 := congr_fun hz_eq 1
      simp only [objective_def, jos1G, add_zero, EReal.coe_eq_coe_iff] at hz0 hz1
      dsimp [jos1F] at hz0 hz1
      have hid := jos1_sum_norm_sq z
      have hzm_sq : ‖z - m‖ ^ 2 = 0 := by linarith
      rw [sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzm_sq))]
    · rintro rfl
      exact ⟨m, rfl, rfl⟩
  have hm_dist : ‖m - jos1Init‖ ^ 2 = 2 := by
    rw [euclideanFin2_norm_sq]
    simp [m, jos1Init]
    norm_num
  have hle_R : (2 : ℝ) ≤ levelRadius jos1F jos1G jos1Init := by
    have hmem : (2 : ℝ) ∈ {r : ℝ |
        ∃ FStar ∈ objective jos1F jos1G ''
          (weakParetoOpt jos1F jos1G ∩ levelSet jos1F jos1G (objective jos1F jos1G jos1Init)),
        r = sInf {d : ℝ | ∃ z : EuclideanSpace ℝ (Fin 2),
          objective jos1F jos1G z = FStar ∧ d = ‖z - jos1Init‖ ^ 2}} := by
      refine ⟨objective jos1F jos1G m, ⟨m, ⟨hm_opt, hm_lvl⟩, rfl⟩, ?_⟩
      rw [hfiber, csInf_singleton, hm_dist]
    exact le_csSup jos1_hasBoundedLevelRadius.2 hmem
  linarith

private lemma mem_weakParetoOpt_of_accPGX_one_eq
    {g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | g i q.1 ≤ (q.2 : EReal)})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {a b : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ effDomain g)
    (hfix : accPGX jos1F jos1Grad g 1 a b x₀ 1 = x₀) :
    x₀ ∈ weakParetoOpt jos1F g := by
  have hprox : accProxOp jos1F jos1Grad g 1 x₀ x₀ = x₀ := by
    simpa only [accPGX_succ, accPGX_zero, accPGY_zero] using hfix
  exact (mem_weakParetoOpt_iff_exists_accProxOp_eq jos1F_convexOn jos1F_hasLipschitzGrad
    hbot hconv hlsc zero_lt_one hx₀).2 ⟨x₀, hx₀, hprox⟩

/-- The first iterate `x^1` of Algorithm 3.1 on `(JOS1)` differs from `jos1Init = (0, 2)`. -/
theorem jos1_accPGX_one_ne_init :
    accPGX jos1F jos1Grad jos1G 1 (1 / 2) (1 / 4) jos1Init 1 ≠ jos1Init := fun hfix ↦
  jos1Init_not_mem_weakParetoOpt <|
    mem_weakParetoOpt_of_accPGX_one_eq (fun _ _ ↦ EReal.zero_ne_bot)
      (fun _ ↦ convex_epigraph_const_zero) (fun _ ↦ lowerSemicontinuous_const)
      (by simp [mem_effDomain_iff]) hfix

/-- Full-sequence convergence of Algorithm 3.1 (`a = 1/2`, `b = 1/4`, `ℓ = 1`) on `(JOS1)`
initialized at `jos1Init = (0, 2)` to a weakly Pareto optimal point. -/
theorem jos1_accPGX_tendsto_weakParetoOpt :
    ∃ xStar : EuclideanSpace ℝ (Fin 2),
      xStar ∈ weakParetoOpt jos1F jos1G ∧
        Tendsto (accPGX jos1F jos1Grad jos1G 1 (1 / 2) (1 / 4) jos1Init) atTop (𝓝 xStar) :=
  accPGX_tendsto_weakParetoOpt jos1F_convexOn jos1F_hasLipschitzGrad
    (fun _ _ ↦ EReal.zero_ne_bot) (fun _ ↦ convex_epigraph_const_zero)
    (fun _ ↦ lowerSemicontinuous_const) (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) zero_lt_one
    (a := 1 / 2) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by simp [mem_effDomain_iff]) jos1_hasBoundedLevelRadius

end JOS1

/-! ### Section 2: Non-trivial nonsmooth constrained witness (`effDomain g ≠ Set.univ`) -/

section NonnegOrthant

/-- Indicator function `χ_{[0, ∞)^2}` of the nonnegative orthant on `EuclideanSpace ℝ (Fin 2)`
(`\label{eq:indicator}`). -/
@[expose] def nonnegOrthantG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EReal :=
  fun _ x ↦ if ∀ j : Fin 2, 0 ≤ x j then 0 else ⊤

private lemma isClosed_nonnegOrthant :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 ≤ x j} := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 ≤ x j} =
      ⋂ j : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x j} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)

private lemma convex_nonnegOrthant :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 ≤ x j} :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

private lemma effDomain_nonnegOrthantG_eq :
    effDomain nonnegOrthantG = {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 ≤ x j} := by
  ext x
  simp [mem_effDomain_iff, nonnegOrthantG, Fin.forall_fin_two]

/-- The effective domain of `nonnegOrthantG` is a proper subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem effDomain_nonnegOrthantG_ne_univ :
    effDomain nonnegOrthantG ≠ Set.univ := by
  intro huniv
  have hmem : WithLp.toLp 2 ![-1, 0] ∈ effDomain nonnegOrthantG := huniv ▸ mem_univ _
  rw [effDomain_nonnegOrthantG_eq] at hmem
  have h0 := hmem 0
  simp at h0
  linarith

/-- The initial point `jos1Init = (0, 2)` lies in `[0, ∞)^2` and is strictly dominated by
`(1, 1) ∈ [0, ∞)^2`, so `jos1Init ∉ weakParetoOpt jos1F nonnegOrthantG`. -/
theorem jos1_nonnegOrthant_init_not_mem_weakParetoOpt :
    jos1Init ∉ weakParetoOpt jos1F nonnegOrthantG := by
  rw [mem_weakParetoOpt_iff]
  push Not
  set m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hm_nn : ∀ j : Fin 2, 0 ≤ m j := fun j ↦ by fin_cases j <;> simp [m]
  have hinit_nn : ∀ j : Fin 2, 0 ≤ jos1Init j := fun j ↦ by fin_cases j <;> simp [jos1Init]
  refine ⟨m, fun i ↦ ?_⟩
  rw [objective_def, objective_def]
  have hgm : nonnegOrthantG i m = 0 := by simp [nonnegOrthantG, hm_nn]
  have hginit : nonnegOrthantG i jos1Init = 0 := by simp [nonnegOrthantG, hinit_nn]
  rw [hgm, hginit, add_zero, add_zero, EReal.coe_lt_coe_iff]
  exact jos1_midpoint_lt_init i

/-- On the constrained nonsmooth composite problem `(jos1F, nonnegOrthantG)` initialized at
`jos1Init = (0, 2)`, Algorithm 3.1 converges to a weakly Pareto optimal point and moves off the
initial point at step `k = 1`. -/
theorem jos1_nonnegOrthant_accPGX_tendsto_weakParetoOpt :
    ∃ xStar : EuclideanSpace ℝ (Fin 2),
      xStar ∈ weakParetoOpt jos1F nonnegOrthantG ∧
        Tendsto (accPGX jos1F jos1Grad nonnegOrthantG 1 (1 / 2) (1 / 4) jos1Init)
          atTop (𝓝 xStar) ∧
        accPGX jos1F jos1Grad nonnegOrthantG 1 (1 / 2) (1 / 4) jos1Init 1 ≠ jos1Init := by
  have hbot : ∀ i z, nonnegOrthantG i z ≠ ⊥ :=
    fun _ z ↦ ite_zero_top_ne_bot (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∀ j : Fin 2, 0 ≤ x j) z
  have hconv : ∀ i,
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | nonnegOrthantG i q.1 ≤ (q.2 : EReal)} :=
    fun _ ↦ convex_epigraph_ite_zero_top convex_nonnegOrthant
  have hlsc : ∀ i, LowerSemicontinuous (nonnegOrthantG i) :=
    fun _ ↦ lowerSemicontinuous_ite_zero_top isClosed_nonnegOrthant
  have hdom : jos1Init ∈ effDomain nonnegOrthantG := by
    rw [effDomain_nonnegOrthantG_eq]
    intro j
    fin_cases j <;> simp [jos1Init]
  have hb : HasBoundedLevelRadius jos1F nonnegOrthantG jos1Init :=
    jos1_hasBoundedLevelRadius_of
      (fun i x ↦ by dsimp only [nonnegOrthantG]; split_ifs <;> simp)
      (by rw [effDomain_nonnegOrthantG_eq]; exact isClosed_nonnegOrthant) hdom
  obtain ⟨xStar, hxStar_opt, hxStar_tendsto⟩ :=
    accPGX_tendsto_weakParetoOpt jos1F_convexOn jos1F_hasLipschitzGrad hbot hconv hlsc
      (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) zero_lt_one (a := 1 / 2) (b := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) le_rfl hdom hb
  exact ⟨xStar, hxStar_opt, hxStar_tendsto, fun hfix ↦
    jos1_nonnegOrthant_init_not_mem_weakParetoOpt <|
      mem_weakParetoOpt_of_accPGX_one_eq hbot hconv hlsc hdom hfix⟩

end NonnegOrthant

/-! ### Section 3: Counterexample for Proposition 2 (`\label{thm:acc prox termination}`) -/

section Prop2Counterexample

/-- Counterexample showing that Proposition 2 (`\label{thm:acc prox termination}`,
`sections/preliminaries.tex:77-80`) fails without `y ∈ dom F` when `m ≥ 2` and `dom g_i` differ:
on `E = ℝ` with `f_1(z) = 0`, `f_2(z) = (z - 1)^2 / 2`, `g_1 = χ_{0}`, and `g_2 = 0`, the point
`y = 1` is weakly Pareto optimal (`F(1) = (⊤, 0)` cannot be strictly dominated), yet
`1 ∉ dom F = {0}` and `p^acc_1(x, 1) ∈ dom F = {0}` for every `x ∈ dom F`, so
`p^acc_1(x, 1) ≠ 1`. -/
theorem prop2_counterexample_outside_effDomain :
    ∃ (f : Fin 2 → ℝ → ℝ) (gradF : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → EReal) (L : Fin 2 → ℝ)
      (ℓ y : ℝ),
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i)) ∧
      (∀ i, 0 < L i) ∧
      (∀ i z, g i z ≠ ⊥) ∧
      (∀ i, Convex ℝ {q : ℝ × ℝ | g i q.1 ≤ q.2}) ∧
      (∀ i, LowerSemicontinuous (g i)) ∧
      (effDomain g).Nonempty ∧
      maxLipschitz L ≤ ℓ ∧ 0 < ℓ ∧
      y ∈ weakParetoOpt f g ∧
      y ∉ effDomain g ∧
      ∀ x ∈ effDomain g, accProxOp f gradF g ℓ x y ≠ y := by
  let f : Fin 2 → ℝ → ℝ := ![fun _ : ℝ ↦ (0 : ℝ), fun z : ℝ ↦ (z - 1) ^ 2 / 2]
  let gradF : Fin 2 → ℝ → ℝ := ![fun _ : ℝ ↦ (0 : ℝ), fun z : ℝ ↦ z - 1]
  let g : Fin 2 → ℝ → EReal :=
    ![fun z : ℝ ↦ if z = 0 then (0 : EReal) else ⊤, fun _ : ℝ ↦ (0 : EReal)]
  let L : Fin 2 → ℝ := fun _ : Fin 2 ↦ (1 : ℝ)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i
    · exact convexOn_const 0 convex_univ
    · dsimp [f]
      simpa only [Real.norm_eq_abs, sq_abs] using convexOn_half_norm_sub_sq (1 : ℝ)
  have hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i) := fun i ↦ by
    fin_cases i
    · rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [L, gradF]⟩
      dsimp [f, gradF]
      simpa only [map_zero] using hasFDerivAt_const (0 : ℝ) x
    · dsimp [L, f, gradF]
      simpa only [Real.norm_eq_abs, sq_abs] using hasLipschitzGrad_half_norm_sub_sq (1 : ℝ)
  have hbot : ∀ i z, g i z ≠ ⊥ := fun i z ↦ by
    fin_cases i
    · exact ite_zero_top_ne_bot (fun w : ℝ ↦ w = 0) z
    · exact EReal.zero_ne_bot
  have hconv : ∀ i, Convex ℝ {q : ℝ × ℝ | g i q.1 ≤ (q.2 : EReal)} := fun i ↦ by
    fin_cases i
    · exact convex_epigraph_ite_zero_top (convex_singleton (0 : ℝ))
    · exact convex_epigraph_const_zero
  have hlsc : ∀ i, LowerSemicontinuous (g i) := fun i ↦ by
    fin_cases i
    · exact lowerSemicontinuous_ite_zero_top isClosed_singleton
    · exact lowerSemicontinuous_const
  have hopt : (1 : ℝ) ∈ weakParetoOpt f g := by
    rw [mem_weakParetoOpt_iff]
    intro z hz
    have h1 := hz 1
    rw [objective_def, objective_def] at h1
    dsimp [f, g] at h1
    rw [sub_self, zero_pow (by norm_num), zero_div, EReal.coe_zero, add_zero, add_zero,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h1
    have hnn : 0 ≤ (z - 1) ^ 2 / 2 := by positivity
    linarith
  have hnot_dom : (1 : ℝ) ∉ effDomain g := fun hmem ↦ by
    have h0 := hmem 0
    simp [g] at h0
  refine ⟨f, gradF, g, L, 1, 1, hf_conv, hf_lip, fun _ ↦ zero_lt_one, hbot, hconv, hlsc,
    ⟨0, fun i ↦ by fin_cases i <;> simp [g]⟩, Finset.sup'_le _ _ fun _ _ ↦ le_rfl,
    zero_lt_one, hopt, hnot_dom, fun x hx hfix ↦ ?_⟩
  have hmem := accProxOp_mem_effDomain (f := f) (gradF := gradF) hbot hconv hlsc zero_lt_one hx 1
  rw [hfix] at hmem
  exact hnot_dom hmem

end Prop2Counterexample

end Papers.arxiv_2205_05262
