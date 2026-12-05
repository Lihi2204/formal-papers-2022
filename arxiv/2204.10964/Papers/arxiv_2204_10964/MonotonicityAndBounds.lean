module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Guarda, Sean Qian, "Statistical
   inference of travelers' route choice preferences with system-level data", arXiv:2204.10964
   (v1), https://arxiv.org/abs/2204.10964. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10964.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Finset.Card

/-!
# Bounds, Non-Convexity, Monotonicity, Lipschitz Continuity, and NGD Convergence

This module formalizes the mathematical properties of the exogenous (uncongested) Logit Utility
Estimation (LUE) problem of Guarda and Qian:

1. **Upper and lower bounds (`prop:upper-lower-bounds-uncongested-network`)**:
   `ExogenousLUE.lueObjective_le_sum_max_sq`, `ExogenousLUE.lueObjective_bddBelow_and_bddAbove`,
   and `eq_bound_loss_function_counterexample` noting the algebraic slip in the intermediate
   inequality of Eq. `eq:bound-loss-function`.
2. **Global non-convexity (`prop:non-convexity`)**:
   `not_convexOn_of_bddAbove_of_nonconst`, `ExogenousLUE.lueObjective_not_convexOn`,
   `ExogenousLUE.lueObjective_nonconst_of_single_obsLink_injective`, and
   `sphereConstObjectiveNet` (multi-link tightness showing identifiability of link flows alone
   does not prevent constant, convex objectives when `|A^o| ≥ 2`).
3. **Coordinate-wise monotonicity of path probabilities (`prop:monotonocity-softmax`)**:
   `ExogenousLUE.pathProb_coordinateWiseMonotone_of_card_le_two`.
4. **Coordinate-wise monotonicity of link flows (`prop:monotonicity-softmax-sum`)**:
   `ExogenousLUE.IsDominatingPath`, `ExogenousLUE.IsDominatedPath`,
   `ExogenousLUE.linkFlow_monotone_of_all_dominating`,
   `ExogenousLUE.linkFlow_antitone_of_all_dominated`, and
   `ExogenousLUE.linkFlow_coordinateWiseMonotone_of_dominating_or_dominated`.
5. **Monotonicity under binary attributes and two paths (`prop:monotonicity-sigmoid-sum`)**:
   `ExogenousLUE.deriv_linkFlow_binary_two_paths` and
   `ExogenousLUE.linkFlow_monotone_or_antitone_binary_two_paths`.
6. **Uniform gradient bounds and global Lipschitz continuity
   (`prop:lipschitzness-uncongested-network`)**:
   uniform bounds on `partialDeriv` of `pathProb`, `linkFlow`, and `lueObjective`, yielding
   global `LipschitzWith` guarantees in both single-attribute and multivariate settings.
7. **Normalized Gradient Descent convergence (`prop:convergence-ngd-uncongested-network`)**:
   `ngdStep`, `ngdIter`, `ngd_convergence_of_pseudoconvex_lipschitz`,
   `ngd_convergence_of_isMinOn`, `ExogenousLUE.ngd_convergence_lueObjective_unique`
   (polynomial `O(1/ε + 1/ε²)` iteration complexity with fixed Lipschitz step size
   `ε / (2 G)`), and `ExogenousLUE.ngd_convergence_lueObjective_unique_of_isMinOn`.
-/

public section

namespace Papers.arxiv_2204_10964

open scoped BigOperators NNReal
open Finset
open PaperLib

section BoundsAndNonConvexity

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- Sharp uniform upper bound on the uncongested LUE objective
(corrected form of Proposition `prop:upper-lower-bounds-uncongested-network`, Eq.
`eq:bound-loss-function`): since `0 ≤ M.linkFlow θ a ≤ M.totalDemand`, each residual square
`(x_a(θ) - x̄_a)^2` is bounded by `max (x̄_a^2) ((Q - x̄_a)^2)`. -/
theorem ExogenousLUE.lueObjective_le_sum_max_sq (M : ExogenousLUE A W H D) (θ : D → ℝ) :
    M.lueObjective θ ≤
      ∑ a ∈ M.obsLinks, max ((M.obsCount a) ^ 2) ((M.totalDemand - M.obsCount a) ^ 2) := by
  rw [ExogenousLUE.lueObjective_def]
  refine Finset.sum_le_sum fun a _ => ?_
  have h0 : 0 ≤ M.linkFlow θ a := M.linkFlow_nonneg θ a
  have hQ : M.linkFlow θ a ≤ M.totalDemand := M.linkFlow_le_totalDemand θ a
  rcases le_or_gt (M.linkFlow θ a) (M.obsCount a) with hle | hgt
  · have hsub0 : 0 ≤ M.obsCount a - M.linkFlow θ a := sub_nonneg.mpr hle
    have hsub1 : M.obsCount a - M.linkFlow θ a ≤ M.obsCount a := by linarith
    have hsq : (M.linkFlow θ a - M.obsCount a) ^ 2 ≤ (M.obsCount a) ^ 2 := by
      have heq : (M.linkFlow θ a - M.obsCount a) ^ 2 = (M.obsCount a - M.linkFlow θ a) ^ 2 := by
        ring
      rw [heq]
      nlinarith
    exact hsq.trans (le_max_left _ _)
  · have hsub0 : 0 ≤ M.linkFlow θ a - M.obsCount a := sub_nonneg.mpr hgt.le
    have hsub1 : M.linkFlow θ a - M.obsCount a ≤ M.totalDemand - M.obsCount a := by linarith
    have hsq : (M.linkFlow θ a - M.obsCount a) ^ 2 ≤ (M.totalDemand - M.obsCount a) ^ 2 := by
      nlinarith
    exact hsq.trans (le_max_right _ _)

/-- The range of the uncongested LUE objective is both bounded below (by `0`) and bounded above
(Proposition `prop:upper-lower-bounds-uncongested-network`). -/
theorem ExogenousLUE.lueObjective_bddBelow_and_bddAbove (M : ExogenousLUE A W H D) :
    BddBelow (Set.range M.lueObjective) ∧ BddAbove (Set.range M.lueObjective) := by
  refine ⟨⟨0, Set.forall_mem_range.mpr M.lueObjective_nonneg⟩, ?_⟩
  refine ⟨∑ a ∈ M.obsLinks, max ((M.obsCount a) ^ 2) ((M.totalDemand - M.obsCount a) ^ 2), ?_⟩
  exact Set.forall_mem_range.mpr M.lueObjective_le_sum_max_sq

/-- Counterexample showing that the intermediate upper bound `(x - x̄)^2 ≤ (Q - x̄)^2` in
Eq. `eq:bound-loss-function` can fail when `0 ≤ x ≤ Q` and `0 ≤ x̄`:
for `Q = 1, x̄ = 2, x = 0`, we have `(1 - 2)^2 = 1 < 4 = (0 - 2)^2`. -/
theorem eq_bound_loss_function_counterexample :
    ∃ Q xbar x : ℝ, 0 ≤ x ∧ x ≤ Q ∧ 0 ≤ xbar ∧ (Q - xbar) ^ 2 < (x - xbar) ^ 2 :=
  ⟨1, 2, 0, by norm_num⟩

/-- Any nonconstant, globally upper-bounded function on a real vector space is not convex on
`Set.univ` (Proposition `prop:non-convexity`, following the paper's contradiction via
`y₁ = (θ₁ - (1 - λ) θ₂) / λ` as `λ → 0⁺`). -/
theorem not_convexOn_of_bddAbove_of_nonconst {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hbdd : BddAbove (Set.range f)) (hnc : ∃ θ₁ θ₂ : E, f θ₁ ≠ f θ₂) :
    ¬ ConvexOn ℝ Set.univ f := by
  intro hconv
  rcases hbdd with ⟨M, hM⟩
  have hleM : ∀ y : E, f y ≤ M := fun y => hM ⟨y, rfl⟩
  rcases hnc with ⟨θ₁, θ₂, hne⟩
  have hgt : ∃ x₁ x₂ : E, f x₂ < f x₁ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨θ₂, θ₁, hlt⟩
    · exact ⟨θ₁, θ₂, hgt⟩
  rcases hgt with ⟨x₁, x₂, hlt⟩
  have hdiff_pos : 0 < f x₁ - f x₂ := sub_pos.mpr hlt
  let D : ℝ := max (M - f x₂) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let lam : ℝ := min (1 / 2) ((f x₁ - f x₂) / (2 * D))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hdiff_pos (by positivity))
  have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_le_one : lam ≤ 1 := hlam_le_half.trans (by norm_num)
  have hlam_bound : lam ≤ (f x₁ - f x₂) / (2 * D) := min_le_right _ _
  let y₁ : E := lam⁻¹ • (x₁ - (1 - lam) • x₂)
  have hcomb : lam • y₁ + (1 - lam) • x₂ = x₁ := by
    dsimp [y₁]
    rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, sub_add_cancel]
  have hconv_ineq := hconv.2 (Set.mem_univ y₁) (Set.mem_univ x₂) hlam_pos.le
    (sub_nonneg.mpr hlam_le_one) (add_sub_cancel lam 1)
  rw [hcomb] at hconv_ineq
  simp only [smul_eq_mul] at hconv_ineq
  have hfy₁ : (f x₁ - f x₂) / lam + f x₂ ≤ f y₁ := by
    have h1 : f x₁ - (1 - lam) * f x₂ ≤ lam * f y₁ := by linarith
    have h2 : (f x₁ - (1 - lam) * f x₂) / lam ≤ f y₁ :=
      (div_le_iff₀ hlam_pos).mpr (by linarith)
    have h3 : (f x₁ - (1 - lam) * f x₂) / lam = (f x₁ - f x₂) / lam + f x₂ := by
      field_simp [hlam_pos.ne']
      ring
    linarith
  have hgtM : M < (f x₁ - f x₂) / lam + f x₂ := by
    have hmul : lam * D ≤ (f x₁ - f x₂) / 2 := by
      calc lam * D ≤ ((f x₁ - f x₂) / (2 * D)) * D :=
            mul_le_mul_of_nonneg_right hlam_bound hD_pos.le
        _ = (f x₁ - f x₂) / 2 := by field_simp [hD_pos.ne']
    have hMD : M - f x₂ ≤ D := le_max_left _ _
    have hlamMD : lam * (M - f x₂) ≤ lam * D := mul_le_mul_of_nonneg_left hMD hlam_pos.le
    have hstrict : lam * (M - f x₂) < f x₁ - f x₂ := by linarith
    have hdiv : M - f x₂ < (f x₁ - f x₂) / lam := (lt_div_iff₀ hlam_pos).mpr (by linarith)
    linarith
  exact absurd (hgtM.trans_le hfy₁) (not_lt.mpr (hleM y₁))

/-- Non-convexity of the uncongested LUE objective whenever it is nonconstant
(Proposition `prop:non-convexity`). -/
theorem ExogenousLUE.lueObjective_not_convexOn (M : ExogenousLUE A W H D)
    (hnc : ∃ θ₁ θ₂ : D → ℝ, M.lueObjective θ₁ ≠ M.lueObjective θ₂) :
    ¬ ConvexOn ℝ Set.univ M.lueObjective :=
  not_convexOn_of_bddAbove_of_nonconst M.lueObjective_bddBelow_and_bddAbove.2 hnc

/-- Under a single observed link `M.obsLinks = {a}`, `Nonempty D`, and identifiability
(injectivity) of `θ ↦ M.linkFlow θ a`, the LUE objective `M.lueObjective` is nonconstant. -/
theorem ExogenousLUE.lueObjective_nonconst_of_single_obsLink_injective [Nonempty D]
    (M : ExogenousLUE A W H D) {a : A} (hobs : M.obsLinks = {a})
    (hinj : Function.Injective (fun θ : D → ℝ => M.linkFlow θ a)) :
    ∃ θ₁ θ₂ : D → ℝ, M.lueObjective θ₁ ≠ M.lueObjective θ₂ := by
  by_contra hconst
  push Not at hconst
  let θ₀ : D → ℝ := fun _ => 0
  let θ₁ : D → ℝ := fun _ => 1
  let θ₂ : D → ℝ := fun _ => 2
  have d₀ : D := Classical.arbitrary D
  have h01 : θ₀ ≠ θ₁ := fun h => by
    have := congrFun h d₀
    norm_num [θ₀, θ₁] at this
  have h02 : θ₀ ≠ θ₂ := fun h => by
    have := congrFun h d₀
    norm_num [θ₀, θ₂] at this
  have h12 : θ₁ ≠ θ₂ := fun h => by
    have := congrFun h d₀
    norm_num [θ₁, θ₂] at this
  have hf01 : M.linkFlow θ₀ a ≠ M.linkFlow θ₁ a := fun h => h01 (hinj h)
  have hf02 : M.linkFlow θ₀ a ≠ M.linkFlow θ₂ a := fun h => h02 (hinj h)
  have hf12 : M.linkFlow θ₁ a ≠ M.linkFlow θ₂ a := fun h => h12 (hinj h)
  have heq01 : M.lueObjective θ₀ = M.lueObjective θ₁ := hconst θ₀ θ₁
  have heq02 : M.lueObjective θ₀ = M.lueObjective θ₂ := hconst θ₀ θ₂
  simp only [ExogenousLUE.lueObjective_def, hobs, Finset.sum_singleton] at heq01 heq02
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq01.symm with h | h
  · exact hf01 (by linarith)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq02.symm with h' | h'
    · exact hf02 (by linarith)
    · exact hf12 (by linarith)

/-- Corollary of Proposition `prop:non-convexity`: under a single observed link with injective
link flow response and `Nonempty D`, the LUE objective is not convex on `Set.univ`. -/
theorem ExogenousLUE.lueObjective_not_convexOn_of_single_obsLink_injective [Nonempty D]
    (M : ExogenousLUE A W H D) {a : A} (hobs : M.obsLinks = {a})
    (hinj : Function.Injective (fun θ : D → ℝ => M.linkFlow θ a)) :
    ¬ ConvexOn ℝ Set.univ M.lueObjective :=
  M.lueObjective_not_convexOn (M.lueObjective_nonconst_of_single_obsLink_injective hobs hinj)

end BoundsAndNonConvexity

section SphereNonConvexitySharpness

/-- A two-observed-link, 1D (`D = Unit`) exogenous LUE network demonstrating why
Proposition `prop:non-convexity` genuinely requires either non-constancy of `lueObjective` or
a single observed link: here every observed link flow is strictly monotone (or strictly antitone)
and thus globally identifiable (`θ ↦ x(θ)` is injective), yet `lueObjective θ = 25` is constant
and hence convex on `ℝ`. -/
noncomputable def sphereConstObjectiveNet : ExogenousLUE (Fin 4) (Fin 2) (Fin 2 × Fin 18) Unit
    where
  od := Prod.fst
  paths_nonempty := fun w => ⟨(w, 0), by simp⟩
  inPath := fun a h => match a with
    | 0 => decide (h.2.1 < 3)
    | 1 => if h.1 = 0 then decide (h.2.1 = 0)
           else decide ((5 ≤ h.2.1 ∧ h.2.1 < 7) ∨ 13 ≤ h.2.1)
    | 2 => decide (5 ≤ h.2.1)
    | 3 => decide (13 ≤ h.2.1)
  obsLinks := {0, 1}
  demand := fun w => if w = 0 then 1 else 5
  demand_pos := fun w => by fin_cases w <;> norm_num
  obsCount := fun _ => 5
  obsCount_nonneg := by simp
  linkAttr := fun a _ => if a.1 < 2 then 0 else 1

private lemma sphereConstObjectiveNet_pathsOf (w : Fin 2) :
    sphereConstObjectiveNet.pathsOf w =
      Finset.univ.map ⟨fun j : Fin 18 => (w, j), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
  ext ⟨u, j⟩
  simp only [Network.pathsOf_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    sphereConstObjectiveNet]
  exact ⟨fun h => ⟨j, by subst h; rfl⟩, fun ⟨_, h⟩ => (Prod.ext_iff.mp h).1.symm⟩

private lemma sphereConstObjectiveNet_pathUtility (θ : Unit → ℝ) (w : Fin 2) (j : Fin 18) :
    sphereConstObjectiveNet.pathUtility θ (w, j) =
      ((if 5 ≤ j.1 then (1 : ℝ) else 0) + (if 13 ≤ j.1 then (1 : ℝ) else 0)) * θ () := by
  simp only [ExogenousLUE.pathUtility_def, Fintype.sum_unique, PUnit.default_eq_unit,
    ExogenousLUE.pathAttr_def, Fin.sum_univ_four, Network.delta_def, sphereConstObjectiveNet]
  norm_num
  ring

private lemma sphereConstObjectiveNet_exp_pathUtility (θ : Unit → ℝ) (w : Fin 2) (j : Fin 18) :
    Real.exp (sphereConstObjectiveNet.pathUtility θ (w, j)) =
      (if j.1 < 5 then (1 : ℝ) else 0) +
        (if 5 ≤ j.1 ∧ j.1 < 13 then Real.exp (θ ()) else 0) +
        (if 13 ≤ j.1 then (Real.exp (θ ())) ^ 2 else 0) := by
  rw [sphereConstObjectiveNet_pathUtility]
  by_cases h5 : j.1 < 5 <;> by_cases h13 : j.1 < 13
  · have hnot5 : ¬ (5 ≤ j.1) := by omega
    have hnot13 : ¬ (13 ≤ j.1) := by omega
    simp [h5, h13, hnot5, hnot13]
  · omega
  · have hge5 : 5 ≤ j.1 := by omega
    have hnot13 : ¬ (13 ≤ j.1) := by omega
    simp [h5, h13, hge5, hnot13]
  · have hge5 : 5 ≤ j.1 := by omega
    have hge13 : 13 ≤ j.1 := by omega
    simp only [h5, hge5, h13, hge13, ↓reduceIte, and_false, zero_add, add_zero]
    rw [show ((1 : ℝ) + 1) * θ () = θ () + θ () by ring, Real.exp_add, sq]

private lemma sum_ite_const_fin18 (p : Fin 18 → Prop) [DecidablePred p] (c : ℝ) :
    (∑ j : Fin 18, if p j then c else 0) = ((Finset.univ.filter p).card : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private lemma sphereConstObjectiveNet_sum_pathsOf (w : Fin 2) (f : Fin 2 × Fin 18 → ℝ) :
    ∑ h ∈ sphereConstObjectiveNet.pathsOf w, f h = ∑ j : Fin 18, f (w, j) := by
  rw [sphereConstObjectiveNet_pathsOf, Finset.sum_map]
  rfl

private lemma sphereConstObjectiveNet_denom (θ : Unit → ℝ) (w : Fin 2) :
    (∑ h ∈ sphereConstObjectiveNet.pathsOf w,
        Real.exp (sphereConstObjectiveNet.pathUtility θ h)) =
      5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2 := by
  rw [sphereConstObjectiveNet_sum_pathsOf]
  simp only [sphereConstObjectiveNet_exp_pathUtility, Finset.sum_add_distrib, sum_ite_const_fin18]
  have hc1 : (Finset.univ.filter fun j : Fin 18 => j.1 < 5).card = 5 := by decide
  have hc2 : (Finset.univ.filter fun j : Fin 18 => 5 ≤ j.1 ∧ j.1 < 13).card = 8 := by decide
  have hc3 : (Finset.univ.filter fun j : Fin 18 => 13 ≤ j.1).card = 5 := by decide
  rw [hc1, hc2, hc3]
  norm_num

private lemma sphereConstObjectiveNet_denom_pos (θ : Unit → ℝ) :
    0 < 5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2 := by
  positivity

private lemma sphereConstObjectiveNet_delta_zero (w : Fin 2) (j : Fin 18) :
    sphereConstObjectiveNet.delta 0 (w, j) = if j.1 < 3 then 1 else 0 := by
  simp [Network.delta_def, sphereConstObjectiveNet]

private lemma sphereConstObjectiveNet_delta_one_zero (j : Fin 18) :
    sphereConstObjectiveNet.delta 1 (0, j) = if j.1 = 0 then 1 else 0 := by
  simp [Network.delta_def, sphereConstObjectiveNet]

private lemma sphereConstObjectiveNet_delta_one_one (j : Fin 18) :
    sphereConstObjectiveNet.delta 1 (1, j) =
      if (5 ≤ j.1 ∧ j.1 < 7) ∨ 13 ≤ j.1 then 1 else 0 := by
  simp [Network.delta_def, sphereConstObjectiveNet]

/-- Closed form for link `0` flow on `sphereConstObjectiveNet`:
`x₀(θ) = 18 / (5 + 8 * exp θ + 5 * (exp θ)^2)`. -/
theorem sphereConstObjectiveNet_linkFlow_zero (θ : Unit → ℝ) :
    sphereConstObjectiveNet.linkFlow θ 0 =
      18 / (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
  rw [ExogenousLUE.linkFlow_eq_sum_od, Fin.sum_univ_two]
  have hsum : ∀ w : Fin 2,
      (∑ h ∈ sphereConstObjectiveNet.pathsOf w,
          sphereConstObjectiveNet.delta 0 h * sphereConstObjectiveNet.pathProb θ h) =
        3 / (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
    intro w
    rw [sphereConstObjectiveNet_sum_pathsOf]
    have hterm : ∀ j : Fin 18,
        sphereConstObjectiveNet.delta 0 (w, j) * sphereConstObjectiveNet.pathProb θ (w, j) =
          (if j.1 < 3 then (1 : ℝ) else 0) /
            (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
      intro j
      rw [ExogenousLUE.pathProb_eq_div]
      change sphereConstObjectiveNet.delta 0 (w, j) *
        (Real.exp (sphereConstObjectiveNet.pathUtility θ (w, j)) /
          ∑ h' ∈ sphereConstObjectiveNet.pathsOf w,
            Real.exp (sphereConstObjectiveNet.pathUtility θ h')) = _
      rw [sphereConstObjectiveNet_denom, sphereConstObjectiveNet_exp_pathUtility,
        sphereConstObjectiveNet_delta_zero]
      by_cases hj : j.1 < 3
      · have hj5 : j.1 < 5 := by omega
        have hnot5 : ¬ (5 ≤ j.1) := by omega
        have hnot13 : ¬ (13 ≤ j.1) := by omega
        simp [hj, hj5, hnot5, hnot13]
      · simp [hj]
    simp_rw [hterm, ← Finset.sum_div, sum_ite_const_fin18]
    have hc : (Finset.univ.filter fun j : Fin 18 => j.1 < 3).card = 3 := by decide
    rw [hc]
    norm_num
  rw [hsum 0, hsum 1]
  have hd0 : sphereConstObjectiveNet.demand 0 = 1 := rfl
  have hd1 : sphereConstObjectiveNet.demand 1 = 5 := rfl
  rw [hd0, hd1]
  ring

/-- Closed form for link `1` flow on `sphereConstObjectiveNet`:
`x₁(θ) = (1 + 10 * exp θ + 25 * (exp θ)^2) / (5 + 8 * exp θ + 5 * (exp θ)^2)`. -/
theorem sphereConstObjectiveNet_linkFlow_one (θ : Unit → ℝ) :
    sphereConstObjectiveNet.linkFlow θ 1 =
      (1 + 10 * Real.exp (θ ()) + 25 * (Real.exp (θ ())) ^ 2) /
        (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
  rw [ExogenousLUE.linkFlow_eq_sum_od, Fin.sum_univ_two]
  have hsum0 :
      (∑ h ∈ sphereConstObjectiveNet.pathsOf 0,
          sphereConstObjectiveNet.delta 1 h * sphereConstObjectiveNet.pathProb θ h) =
        1 / (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
    rw [sphereConstObjectiveNet_sum_pathsOf]
    have hterm : ∀ j : Fin 18,
        sphereConstObjectiveNet.delta 1 (0, j) * sphereConstObjectiveNet.pathProb θ (0, j) =
          (if j.1 = 0 then (1 : ℝ) else 0) /
            (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
      intro j
      rw [ExogenousLUE.pathProb_eq_div]
      change sphereConstObjectiveNet.delta 1 (0, j) *
        (Real.exp (sphereConstObjectiveNet.pathUtility θ (0, j)) /
          ∑ h' ∈ sphereConstObjectiveNet.pathsOf 0,
            Real.exp (sphereConstObjectiveNet.pathUtility θ h')) = _
      rw [sphereConstObjectiveNet_denom, sphereConstObjectiveNet_exp_pathUtility,
        sphereConstObjectiveNet_delta_one_zero]
      by_cases hj : j.1 = 0
      · simp [hj]
      · simp [hj]
    simp_rw [hterm, ← Finset.sum_div, sum_ite_const_fin18]
    have hc : (Finset.univ.filter fun j : Fin 18 => j.1 = 0).card = 1 := by decide
    rw [hc]
    norm_num
  have hsum1 :
      (∑ h ∈ sphereConstObjectiveNet.pathsOf 1,
          sphereConstObjectiveNet.delta 1 h * sphereConstObjectiveNet.pathProb θ h) =
        (2 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) /
          (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
    rw [sphereConstObjectiveNet_sum_pathsOf]
    have hterm : ∀ j : Fin 18,
        sphereConstObjectiveNet.delta 1 (1, j) * sphereConstObjectiveNet.pathProb θ (1, j) =
          ((if 5 ≤ j.1 ∧ j.1 < 7 then Real.exp (θ ()) else 0) +
            (if 13 ≤ j.1 then (Real.exp (θ ())) ^ 2 else 0)) /
              (5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2) := by
      intro j
      rw [ExogenousLUE.pathProb_eq_div]
      change sphereConstObjectiveNet.delta 1 (1, j) *
        (Real.exp (sphereConstObjectiveNet.pathUtility θ (1, j)) /
          ∑ h' ∈ sphereConstObjectiveNet.pathsOf 1,
            Real.exp (sphereConstObjectiveNet.pathUtility θ h')) = _
      rw [sphereConstObjectiveNet_denom, sphereConstObjectiveNet_exp_pathUtility,
        sphereConstObjectiveNet_delta_one_one]
      by_cases h13 : 13 ≤ j.1
      · have hnot5 : ¬ (j.1 < 5) := by omega
        have hnot513 : ¬ (5 ≤ j.1 ∧ j.1 < 13) := by omega
        have hnot57 : ¬ (5 ≤ j.1 ∧ j.1 < 7) := by omega
        simp [h13, hnot5, hnot513, hnot57]
      · by_cases h57 : 5 ≤ j.1 ∧ j.1 < 7
        · have hnot5 : ¬ (j.1 < 5) := by omega
          have h13lt : j.1 < 13 := by omega
          simp [h13, h57, hnot5, h13lt]
        · simp [h13, h57]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_ite_const_fin18]
    have hc1 : (Finset.univ.filter fun j : Fin 18 => 5 ≤ j.1 ∧ j.1 < 7).card = 2 := by decide
    have hc2 : (Finset.univ.filter fun j : Fin 18 => 13 ≤ j.1).card = 5 := by decide
    rw [hc1, hc2]
    norm_num
  rw [hsum0, hsum1]
  have hd0 : sphereConstObjectiveNet.demand 0 = 1 := rfl
  have hd1 : sphereConstObjectiveNet.demand 1 = 5 := rfl
  rw [hd0, hd1]
  ring

/-- Link `0` flow on `sphereConstObjectiveNet` is strictly antitone in `θ`. -/
theorem sphereConstObjectiveNet_linkFlow_zero_strictAnti :
    StrictAnti (fun t : ℝ => sphereConstObjectiveNet.linkFlow (fun _ => t) 0) := by
  intro t₁ t₂ ht
  simp only [sphereConstObjectiveNet_linkFlow_zero]
  have hu : Real.exp t₁ < Real.exp t₂ := Real.exp_lt_exp.mpr ht
  have hu₁ : 0 < Real.exp t₁ := Real.exp_pos t₁
  have hden :
      5 + 8 * Real.exp t₁ + 5 * (Real.exp t₁) ^ 2 <
        5 + 8 * Real.exp t₂ + 5 * (Real.exp t₂) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp t₂ - Real.exp t₁)]
  exact div_lt_div_of_pos_left (by norm_num) (sphereConstObjectiveNet_denom_pos (fun _ => t₁)) hden

/-- Link `1` flow on `sphereConstObjectiveNet` is strictly monotone in `θ`. -/
theorem sphereConstObjectiveNet_linkFlow_one_strictMono :
    StrictMono (fun t : ℝ => sphereConstObjectiveNet.linkFlow (fun _ => t) 1) := by
  intro t₁ t₂ ht
  simp only [sphereConstObjectiveNet_linkFlow_one]
  set u₁ := Real.exp t₁
  set u₂ := Real.exp t₂
  have hu : u₁ < u₂ := Real.exp_lt_exp.mpr ht
  have hu₁ : 0 < u₁ := Real.exp_pos t₁
  have hu₂ : 0 < u₂ := Real.exp_pos t₂
  rw [div_lt_div_iff₀ (sphereConstObjectiveNet_denom_pos (fun _ => t₁))
    (sphereConstObjectiveNet_denom_pos (fun _ => t₂))]
  have hid :
      (1 + 10 * u₂ + 25 * u₂ ^ 2) * (5 + 8 * u₁ + 5 * u₁ ^ 2) -
          (1 + 10 * u₁ + 25 * u₁ ^ 2) * (5 + 8 * u₂ + 5 * u₂ ^ 2) =
        (u₂ - u₁) * (42 + 120 * (u₁ + u₂) + 150 * u₁ * u₂) := by
    ring
  have hdiff : 0 < (u₂ - u₁) * (42 + 120 * (u₁ + u₂) + 150 * u₁ * u₂) := by positivity
  linarith

/-- Both observed link flows on `sphereConstObjectiveNet` are strictly coordinate-wise monotone
and `θ ↦ (x_a(θ))_{a ∈ A^o}` is injective (so `θ` is globally identifiable). -/
theorem sphereConstObjectiveNet_identifiable :
    Function.Injective
      (fun θ : Unit → ℝ => fun a : {a // a ∈ sphereConstObjectiveNet.obsLinks} =>
        sphereConstObjectiveNet.linkFlow θ a.1) := by
  intro θ₁ θ₂ heq
  have h0 : sphereConstObjectiveNet.linkFlow θ₁ 0 = sphereConstObjectiveNet.linkFlow θ₂ 0 :=
    congrFun heq ⟨0, by simp [sphereConstObjectiveNet]⟩
  have h1 : θ₁ = fun _ => θ₁ () := funext fun u => by cases u; rfl
  have h2 : θ₂ = fun _ => θ₂ () := funext fun u => by cases u; rfl
  rw [h1, h2] at h0
  have hu : θ₁ () = θ₂ () := sphereConstObjectiveNet_linkFlow_zero_strictAnti.injective h0
  rw [h1, h2, hu]

/-- Every point on `sphereConstObjectiveNet` lies on the circle `(x₀ - 5)^2 + (x₁ - 5)^2 = 25`,
so `M.lueObjective θ = 25` identically and is globally convex despite identifiable link flows. -/
theorem sphereConstObjectiveNet_lueObjective_eq_const (θ : Unit → ℝ) :
    sphereConstObjectiveNet.lueObjective θ = 25 := by
  have hobs : sphereConstObjectiveNet.obsLinks = {0, 1} := rfl
  rw [ExogenousLUE.lueObjective_def, hobs, Finset.sum_pair (by decide)]
  change (sphereConstObjectiveNet.linkFlow θ 0 - 5) ^ 2 +
      (sphereConstObjectiveNet.linkFlow θ 1 - 5) ^ 2 = 25
  rw [sphereConstObjectiveNet_linkFlow_zero, sphereConstObjectiveNet_linkFlow_one]
  have hne : 5 + 8 * Real.exp (θ ()) + 5 * (Real.exp (θ ())) ^ 2 ≠ 0 :=
    (sphereConstObjectiveNet_denom_pos θ).ne'
  field_simp [hne]
  ring

/-- Thus `sphereConstObjectiveNet.lueObjective` is convex on `ℝ` despite strict monotonicity and
injectivity of its link flows. -/
theorem sphereConstObjectiveNet_convexOn :
    ConvexOn ℝ Set.univ sphereConstObjectiveNet.lueObjective := by
  have hfn : sphereConstObjectiveNet.lueObjective = fun _ => (25 : ℝ) :=
    funext sphereConstObjectiveNet_lueObjective_eq_const
  rw [hfn]
  exact convexOn_const 25 convex_univ

end SphereNonConvexitySharpness

section Monotonicity

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- Path `h` is *dominating* along attribute `d` within its O-D pair `M.od h` if every
competing path `j ∈ M.pathsOf (M.od h)` satisfies `M.pathAttr j d ≤ M.pathAttr h d`. -/
def ExogenousLUE.IsDominatingPath (M : ExogenousLUE A W H D) (d : D) (h : H) : Prop :=
  ∀ j ∈ M.pathsOf (M.od h), M.pathAttr j d ≤ M.pathAttr h d

/-- Definitional equality for `ExogenousLUE.IsDominatingPath`. -/
lemma ExogenousLUE.isDominatingPath_def (M : ExogenousLUE A W H D) (d : D) (h : H) :
    M.IsDominatingPath d h = ∀ j ∈ M.pathsOf (M.od h), M.pathAttr j d ≤ M.pathAttr h d := by
  rfl

/-- Characterization of `ExogenousLUE.IsDominatingPath`. -/
lemma ExogenousLUE.isDominatingPath_iff (M : ExogenousLUE A W H D) (d : D) (h : H) :
    M.IsDominatingPath d h ↔ ∀ j ∈ M.pathsOf (M.od h), M.pathAttr j d ≤ M.pathAttr h d := by
  rfl

/-- Path `h` is *dominated* along attribute `d` within its O-D pair `M.od h` if every
competing path `j ∈ M.pathsOf (M.od h)` satisfies `M.pathAttr h d ≤ M.pathAttr j d`. -/
def ExogenousLUE.IsDominatedPath (M : ExogenousLUE A W H D) (d : D) (h : H) : Prop :=
  ∀ j ∈ M.pathsOf (M.od h), M.pathAttr h d ≤ M.pathAttr j d

/-- Definitional equality for `ExogenousLUE.IsDominatedPath`. -/
lemma ExogenousLUE.isDominatedPath_def (M : ExogenousLUE A W H D) (d : D) (h : H) :
    M.IsDominatedPath d h = ∀ j ∈ M.pathsOf (M.od h), M.pathAttr h d ≤ M.pathAttr j d := by
  rfl

/-- Characterization of `ExogenousLUE.IsDominatedPath`. -/
lemma ExogenousLUE.isDominatedPath_iff (M : ExogenousLUE A W H D) (d : D) (h : H) :
    M.IsDominatedPath d h ↔ ∀ j ∈ M.pathsOf (M.od h), M.pathAttr h d ≤ M.pathAttr j d := by
  rfl

/-- If path `h` is dominating along attribute `d`, its logit choice probability slice along `d`
is monotonically nondecreasing. -/
theorem ExogenousLUE.pathProb_monotone_of_isDominatingPath (M : ExogenousLUE A W H D)
    {d : D} {h : H} (hdom : M.IsDominatingPath d h) (θ : D → ℝ) :
    Monotone (coordSlice (fun θ' => M.pathProb θ' h) θ d) := by
  have hdiff : Differentiable ℝ (coordSlice (fun θ' => M.pathProb θ' h) θ d) :=
    fun t => (M.hasDerivAt_pathProb_slice θ d h t).differentiableAt
  refine monotone_of_deriv_nonneg hdiff fun t => ?_
  rw [(M.hasDerivAt_pathProb_slice θ d h t).deriv]
  refine mul_nonneg (M.pathProb_nonneg _ h) (Finset.sum_nonneg fun j hj => ?_)
  exact mul_nonneg (M.pathProb_nonneg _ j)
    (sub_nonneg.mpr (M.isDominatingPath_iff d h |>.mp hdom j hj))

/-- If path `h` is dominated along attribute `d`, its logit choice probability slice along `d`
is monotonically nonincreasing. -/
theorem ExogenousLUE.pathProb_antitone_of_isDominatedPath (M : ExogenousLUE A W H D)
    {d : D} {h : H} (hdom : M.IsDominatedPath d h) (θ : D → ℝ) :
    Antitone (coordSlice (fun θ' => M.pathProb θ' h) θ d) := by
  have hdiff : Differentiable ℝ (coordSlice (fun θ' => M.pathProb θ' h) θ d) :=
    fun t => (M.hasDerivAt_pathProb_slice θ d h t).differentiableAt
  refine antitone_of_deriv_nonpos hdiff fun t => ?_
  rw [(M.hasDerivAt_pathProb_slice θ d h t).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (M.pathProb_nonneg _ h)
    (Finset.sum_nonpos fun j hj => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (M.pathProb_nonneg _ j)
    (sub_nonpos.mpr (M.isDominatedPath_iff d h |>.mp hdom j hj))

/-- Proposition `prop:monotonocity-softmax`: if every O-D pair has at most two
paths, then every path choice probability `θ ↦ M.pathProb θ h` is coordinate-wise monotone. -/
theorem ExogenousLUE.pathProb_coordinateWiseMonotone_of_card_le_two
    (M : ExogenousLUE A W H D) (hcard : ∀ w : W, (M.pathsOf w).card ≤ 2) (h : H) :
    CoordinateWiseMonotone (fun θ => M.pathProb θ h) := by
  rw [coordinateWiseMonotone_iff]
  intro θ d
  have hmem : h ∈ M.pathsOf (M.od h) := M.mem_pathsOf_self h
  have hpos : 0 < (M.pathsOf (M.od h)).card := Finset.card_pos.mpr ⟨h, hmem⟩
  have hle2 : (M.pathsOf (M.od h)).card ≤ 2 := hcard (M.od h)
  have h12 : (M.pathsOf (M.od h)).card = 1 ∨ (M.pathsOf (M.od h)).card = 2 := by omega
  rcases h12 with hc1 | hc2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    have hdom : M.IsDominatingPath d h := by
      intro j hj
      rw [hx, Finset.mem_singleton] at hmem hj
      rw [hmem, hj]
    exact Or.inl (M.pathProb_monotone_of_isDominatingPath hdom θ)
  · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hc2
    have hor : ∃ j₀ : H, M.pathsOf (M.od h) = {h, j₀} := by
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨y, hpair⟩
      · exact ⟨x, by rw [hpair, Finset.pair_comm]⟩
    rcases hor with ⟨j₀, hj₀⟩
    rcases le_total (M.pathAttr j₀ d) (M.pathAttr h d) with hle | hge
    · have hdom : M.IsDominatingPath d h := by
        intro j hj
        rw [hj₀, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact le_rfl
        · exact hle
      exact Or.inl (M.pathProb_monotone_of_isDominatingPath hdom θ)
    · have hdom : M.IsDominatedPath d h := by
        intro j hj
        rw [hj₀, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact le_rfl
        · exact hge
      exact Or.inr (M.pathProb_antitone_of_isDominatedPath hdom θ)

/-- Proposition `prop:monotonicity-softmax-sum` (increasing part): if every path traversing
link `a` is dominating along attribute `d`, then the slice of `M.linkFlow · a` along `d` is
monotonically nondecreasing. -/
theorem ExogenousLUE.linkFlow_monotone_of_all_dominating (M : ExogenousLUE A W H D)
    {a : A} {d : D} (hdom : ∀ h : H, M.inPath a h = true → M.IsDominatingPath d h)
    (θ : D → ℝ) :
    Monotone (coordSlice (fun θ' => M.linkFlow θ' a) θ d) := by
  intro t₁ t₂ ht
  simp only [coordSlice_apply, ExogenousLUE.linkFlow_def]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hin : M.inPath a h = true
  · have hmono := M.pathProb_monotone_of_isDominatingPath (hdom h hin) θ ht
    simp only [coordSlice_apply] at hmono
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmono (M.demand_pos _).le) (M.delta_nonneg a h)
  · have hδ : M.delta a h = 0 := by
      rw [Network.delta_def]
      exact ite_eq_right_iff.mpr fun hc => absurd hc hin
    simp [hδ]

/-- Proposition `prop:monotonicity-softmax-sum` (decreasing part): if every path traversing
link `a` is dominated along attribute `d`, then the slice of `M.linkFlow · a` along `d` is
monotonically nonincreasing. -/
theorem ExogenousLUE.linkFlow_antitone_of_all_dominated (M : ExogenousLUE A W H D)
    {a : A} {d : D} (hdom : ∀ h : H, M.inPath a h = true → M.IsDominatedPath d h)
    (θ : D → ℝ) :
    Antitone (coordSlice (fun θ' => M.linkFlow θ' a) θ d) := by
  intro t₁ t₂ ht
  simp only [coordSlice_apply, ExogenousLUE.linkFlow_def]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hin : M.inPath a h = true
  · have hanti := M.pathProb_antitone_of_isDominatedPath (hdom h hin) θ ht
    simp only [coordSlice_apply] at hanti
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hanti (M.demand_pos _).le) (M.delta_nonneg a h)
  · have hδ : M.delta a h = 0 := by
      rw [Network.delta_def]
      exact ite_eq_right_iff.mpr fun hc => absurd hc hin
    simp [hδ]

/-- Proposition `prop:monotonicity-softmax-sum` (combined): if along each attribute `d`, all
paths traversing link `a` are either all dominating or all dominated, then `θ ↦ M.linkFlow θ a`
is coordinate-wise monotone. -/
theorem ExogenousLUE.linkFlow_coordinateWiseMonotone_of_dominating_or_dominated
    (M : ExogenousLUE A W H D) {a : A}
    (hdom : ∀ d : D,
      (∀ h : H, M.inPath a h = true → M.IsDominatingPath d h) ∨
      (∀ h : H, M.inPath a h = true → M.IsDominatedPath d h)) :
    CoordinateWiseMonotone (fun θ => M.linkFlow θ a) := by
  rw [coordinateWiseMonotone_iff]
  intro θ d
  rcases hdom d with h1 | h2
  · exact Or.inl (M.linkFlow_monotone_of_all_dominating h1 θ)
  · exact Or.inr (M.linkFlow_antitone_of_all_dominated h2 θ)

end Monotonicity

section MonotonicityBinary

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]

private lemma hasDerivAt_pathProb_const_binary_two_paths
    (M : ExogenousLUE A W H D)
    (hcard : ∀ w : W, (M.pathsOf w).card = 2)
    (hbin : ∀ h : H, M.pathAttr h default = 0 ∨ M.pathAttr h default = 1)
    (h : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => M.pathProb (fun _ : D => s) h)
      ((∑ j ∈ (M.pathsOf (M.od h)).erase h, (M.pathAttr h default - M.pathAttr j default)) *
        (Real.sigmoid t * (1 - Real.sigmoid t))) t := by
  obtain ⟨x, y, hxy, hpair0⟩ := Finset.card_eq_two.mp (hcard (M.od h))
  have hmem : h ∈ M.pathsOf (M.od h) := M.mem_pathsOf_self h
  obtain ⟨j₀, hne, hpair⟩ : ∃ j₀ : H, h ≠ j₀ ∧ M.pathsOf (M.od h) = {h, j₀} := by
    rw [hpair0, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨y, hxy, hpair0⟩
    · exact ⟨x, hxy.symm, by rw [hpair0, Finset.pair_comm]⟩
  have herase : (M.pathsOf (M.od h)).erase h = {j₀} := by
    rw [hpair, Finset.erase_insert (by simp [hne])]
  rw [herase, Finset.sum_singleton]
  have hfun : (fun s : ℝ => M.pathProb (fun _ : D => s) h) =
      fun s : ℝ => Real.sigmoid (s * (M.pathAttr h default - M.pathAttr j₀ default)) := by
    funext s
    rw [M.pathProb_eq_sigmoid_of_pair (fun _ : D => s) hne hpair]
    simp only [ExogenousLUE.pathUtility_def, Fintype.sum_unique]
    ring_nf
  rw [hfun]
  rcases hbin h with hh0 | hh1 <;> rcases hbin j₀ with hj0 | hj1
  · simp only [hh0, hj0, sub_self, mul_zero, zero_mul]
    exact hasDerivAt_const t (Real.sigmoid 0)
  · simp only [hh0, hj1, zero_sub, mul_neg, mul_one]
    have hneg : (fun s : ℝ => Real.sigmoid (-s)) = fun s : ℝ => 1 - Real.sigmoid s := by
      funext s; exact Real.sigmoid_neg s
    rw [hneg]
    simpa using (Real.hasDerivAt_sigmoid t).const_sub (1 : ℝ)
  · simp only [hh1, hj0, sub_zero, mul_one, one_mul]
    exact Real.hasDerivAt_sigmoid t
  · simp only [hh1, hj1, sub_self, mul_zero, zero_mul]
    exact hasDerivAt_const t (Real.sigmoid 0)

/-- Exact sigmoid-derivative identity in Proposition `prop:monotonicity-sigmoid-sum`: when every
O-D pair has two paths and a single binary attribute (`{0, 1}`),
`deriv (fun s => M.linkFlow (fun _ => s) a) t = C_a * (Real.sigmoid t * (1 - Real.sigmoid t))`
for a constant `C_a` independent of `t`. -/
theorem ExogenousLUE.deriv_linkFlow_binary_two_paths
    (M : ExogenousLUE A W H D)
    (hcard : ∀ w : W, (M.pathsOf w).card = 2)
    (hbin : ∀ h : H, M.pathAttr h default = 0 ∨ M.pathAttr h default = 1)
    (a : A) (t : ℝ) :
    deriv (fun s : ℝ => M.linkFlow (fun _ : D => s) a) t =
      (∑ h : H, M.delta a h * M.demand (M.od h) *
        ∑ j ∈ (M.pathsOf (M.od h)).erase h, (M.pathAttr h default - M.pathAttr j default)) *
        (Real.sigmoid t * (1 - Real.sigmoid t)) := by
  have heq : (fun s : ℝ => M.linkFlow (fun _ : D => s) a) =
      fun s : ℝ =>
        ∑ h : H, M.delta a h * (M.demand (M.od h) * M.pathProb (fun _ : D => s) h) := by
    funext s
    exact M.linkFlow_def (fun _ : D => s) a
  have hderiv : HasDerivAt (fun s : ℝ => M.linkFlow (fun _ : D => s) a)
      (∑ h : H, M.delta a h * (M.demand (M.od h) *
        ((∑ j ∈ (M.pathsOf (M.od h)).erase h, (M.pathAttr h default - M.pathAttr j default)) *
          (Real.sigmoid t * (1 - Real.sigmoid t))))) t := by
    rw [heq]
    refine HasDerivAt.fun_sum fun h _ => ?_
    exact ((hasDerivAt_pathProb_const_binary_two_paths M hcard hbin h t).const_mul
      (M.demand (M.od h))).const_mul (M.delta a h)
  rw [hderiv.deriv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => by ring

/-- Proposition `prop:monotonicity-sigmoid-sum`: under two paths per O-D pair
and a single binary attribute (`{0, 1}`), the link flow function `t ↦ M.linkFlow (fun _ => t) a`
is either monotonically nondecreasing or monotonically nonincreasing. -/
theorem ExogenousLUE.linkFlow_monotone_or_antitone_binary_two_paths
    (M : ExogenousLUE A W H D)
    (hcard : ∀ w : W, (M.pathsOf w).card = 2)
    (hbin : ∀ h : H, M.pathAttr h default = 0 ∨ M.pathAttr h default = 1)
    (a : A) :
    Monotone (fun t : ℝ => M.linkFlow (fun _ : D => t) a) ∨
      Antitone (fun t : ℝ => M.linkFlow (fun _ : D => t) a) := by
  have hdiff : Differentiable ℝ (fun t : ℝ => M.linkFlow (fun _ : D => t) a) := by
    have hcomp : (fun t : ℝ => M.linkFlow (fun _ : D => t) a) =
        (fun θ : D → ℝ => M.linkFlow θ a) ∘ fun t : ℝ => fun _ : D => t := rfl
    rw [hcomp]
    exact (M.differentiable_linkFlow a).comp (differentiable_pi.mpr fun _ => differentiable_id)
  let C : ℝ := ∑ h : H, M.delta a h * M.demand (M.od h) *
    ∑ j ∈ (M.pathsOf (M.od h)).erase h, (M.pathAttr h default - M.pathAttr j default)
  have hsig_pos : ∀ t : ℝ, 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) := fun t =>
    mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.mpr (Real.sigmoid_le_one t))
  rcases le_total 0 C with hC | hC
  · refine Or.inl (monotone_of_deriv_nonneg hdiff fun t => ?_)
    rw [M.deriv_linkFlow_binary_two_paths hcard hbin a t]
    exact mul_nonneg hC (hsig_pos t)
  · refine Or.inr (antitone_of_deriv_nonpos hdiff fun t => ?_)
    rw [M.deriv_linkFlow_binary_two_paths hcard hbin a t]
    exact mul_nonpos_of_nonpos_of_nonneg hC (hsig_pos t)

/-- Coordinate-wise monotonicity corollary of `linkFlow_monotone_or_antitone_binary_two_paths`
for a single binary attribute (`[Unique D]`). -/
theorem ExogenousLUE.linkFlow_coordinateWiseMonotone_binary_two_paths
    (M : ExogenousLUE A W H D)
    (hcard : ∀ w : W, (M.pathsOf w).card = 2)
    (hbin : ∀ h : H, M.pathAttr h default = 0 ∨ M.pathAttr h default = 1)
    (a : A) :
    CoordinateWiseMonotone (fun θ => M.linkFlow θ a) := by
  rw [coordinateWiseMonotone_iff]
  intro θ d
  have hslice : coordSlice (fun θ' => M.linkFlow θ' a) θ d =
      fun t : ℝ => M.linkFlow (fun _ : D => t) a := by
    funext t
    simp only [coordSlice_apply]
    congr 1
    ext j
    rw [Unique.eq_default j, Unique.eq_default d, Function.update_self]
  rw [hslice]
  exact M.linkFlow_monotone_or_antitone_binary_two_paths hcard hbin a

end MonotonicityBinary

section LipschitzBounds

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

/-- Uniform bound on path attribute differences `|Z_{h,d} - Z_{j,d}| ≤ ∑_{a ∈ A} |Z_{a,d}|`. -/
lemma ExogenousLUE.abs_pathAttr_sub_le (M : ExogenousLUE A W H D) (d : D) (h j : H) :
    |M.pathAttr h d - M.pathAttr j d| ≤ ∑ a : A, |M.linkAttr a d| := by
  simp only [ExogenousLUE.pathAttr_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have heq : M.delta a h * M.linkAttr a d - M.delta a j * M.linkAttr a d =
      (M.delta a h - M.delta a j) * M.linkAttr a d := by ring
  rw [heq, abs_mul]
  have hδ : |M.delta a h - M.delta a j| ≤ 1 := by
    have hh0 : 0 ≤ M.delta a h := M.delta_nonneg a h
    have hh1 : M.delta a h ≤ 1 := M.delta_le_one a h
    have hj0 : 0 ≤ M.delta a j := M.delta_nonneg a j
    have hj1 : M.delta a j ≤ 1 := M.delta_le_one a j
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa using mul_le_mul_of_nonneg_right hδ (abs_nonneg (M.linkAttr a d))

/-- Sharp uniform bound on the partial derivative of path choice probability weighted by `p_h(θ)`:
`|∂p_h/∂θ_d(θ)| ≤ p_h(θ) * ∑_{a ∈ A} |Z_{a,d}|`. -/
theorem ExogenousLUE.abs_partialDeriv_pathProb_le (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (h : H) :
    |partialDeriv (fun θ' => M.pathProb θ' h) θ d| ≤
      M.pathProb θ h * ∑ a : A, |M.linkAttr a d| := by
  rw [M.partialDeriv_pathProb θ d h, abs_mul, abs_of_nonneg (M.pathProb_nonneg θ h)]
  refine mul_le_mul_of_nonneg_left ?_ (M.pathProb_nonneg θ h)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ M.pathsOf (M.od h), |M.pathProb θ j * (M.pathAttr h d - M.pathAttr j d)|
      = ∑ j ∈ M.pathsOf (M.od h), M.pathProb θ j * |M.pathAttr h d - M.pathAttr j d| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (M.pathProb_nonneg θ j)]
    _ ≤ ∑ j ∈ M.pathsOf (M.od h), M.pathProb θ j * ∑ a : A, |M.linkAttr a d| :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (M.abs_pathAttr_sub_le d h j) (M.pathProb_nonneg θ j)
    _ = ∑ a : A, |M.linkAttr a d| := by
        rw [← Finset.sum_mul, M.sum_pathProb, one_mul]

/-- Uniform bound `|∂p_h/∂θ_d(θ)| ≤ ∑_{a ∈ A} |Z_{a,d}|`. -/
theorem ExogenousLUE.abs_partialDeriv_pathProb_le_sum (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (h : H) :
    |partialDeriv (fun θ' => M.pathProb θ' h) θ d| ≤ ∑ a : A, |M.linkAttr a d| := by
  refine (M.abs_partialDeriv_pathProb_le θ d h).trans ?_
  calc M.pathProb θ h * ∑ a : A, |M.linkAttr a d|
      ≤ 1 * ∑ a : A, |M.linkAttr a d| :=
        mul_le_mul_of_nonneg_right (M.pathProb_le_one θ h)
          (Finset.sum_nonneg fun a _ => abs_nonneg _)
    _ = ∑ a : A, |M.linkAttr a d| := one_mul _

/-- Uniform bound on the partial derivative of link flow `x_a(θ)`:
`|∂x_a/∂θ_d(θ)| ≤ Q * ∑_{a' ∈ A} |Z_{a',d}|`. -/
theorem ExogenousLUE.abs_partialDeriv_linkFlow_le (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) (a : A) :
    |partialDeriv (fun θ' => M.linkFlow θ' a) θ d| ≤
      M.totalDemand * ∑ a' : A, |M.linkAttr a' d| := by
  rw [M.partialDeriv_linkFlow θ d a]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ h : H, |M.delta a h * (M.demand (M.od h) * partialDeriv (fun θ' => M.pathProb θ' h) θ d)|
      = ∑ h : H, M.delta a h * (M.demand (M.od h) *
          |partialDeriv (fun θ' => M.pathProb θ' h) θ d|) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (M.delta_nonneg a h),
          abs_of_nonneg (M.demand_pos _).le]
    _ ≤ ∑ h : H, 1 * (M.demand (M.od h) * (M.pathProb θ h * ∑ a' : A, |M.linkAttr a' d|)) := by
        refine Finset.sum_le_sum fun h _ => ?_
        refine mul_le_mul (M.delta_le_one a h) ?_
          (mul_nonneg (M.demand_pos _).le (abs_nonneg _)) zero_le_one
        exact mul_le_mul_of_nonneg_left (M.abs_partialDeriv_pathProb_le θ d h)
          (M.demand_pos _).le
    _ = (∑ h : H, M.demand (M.od h) * M.pathProb θ h) * ∑ a' : A, |M.linkAttr a' d| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => by ring
    _ = (∑ w : W, M.demand w * ∑ h ∈ M.pathsOf w, M.pathProb θ h) *
          ∑ a' : A, |M.linkAttr a' d| := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := M.od) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, ← Network.pathsOf_def]
        refine Finset.sum_congr rfl fun h hh => by rw [M.mem_pathsOf.mp hh]
    _ = M.totalDemand * ∑ a' : A, |M.linkAttr a' d| := by
        simp [Network.totalDemand_def]

/-- Uniform bound on the partial derivative of the uncongested LUE objective `ℓ(θ)`:
`|∂ℓ/∂θ_d(θ)| ≤ 2 * (∑_{a ∈ A^o} (Q + x̄_a)) * (Q * ∑_{a' ∈ A} |Z_{a',d}|)`. -/
theorem ExogenousLUE.abs_partialDeriv_lueObjective_le (M : ExogenousLUE A W H D) (θ : D → ℝ)
    (d : D) :
    |partialDeriv M.lueObjective θ d| ≤
      2 * (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
        (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|) := by
  rw [M.partialDeriv_lueObjective θ d, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ M.obsLinks, |(M.linkFlow θ a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) θ d|
      = ∑ a ∈ M.obsLinks, |M.linkFlow θ a - M.obsCount a| *
          |partialDeriv (fun θ' => M.linkFlow θ' a) θ d| := by
        refine Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ ≤ ∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a) *
          (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hres : |M.linkFlow θ a - M.obsCount a| ≤ M.totalDemand + M.obsCount a := by
          have h0 : 0 ≤ M.linkFlow θ a := M.linkFlow_nonneg θ a
          have hQ : M.linkFlow θ a ≤ M.totalDemand := M.linkFlow_le_totalDemand θ a
          have hobs : 0 ≤ M.obsCount a := M.obsCount_nonneg a ha
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul hres (M.abs_partialDeriv_linkFlow_le θ d a) (abs_nonneg _)
          (add_nonneg M.totalDemand_nonneg (M.obsCount_nonneg a ha))
    _ = (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
          (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|) := by
        rw [Finset.sum_mul]

/-- Explicit global Lipschitz constant for the multivariate uncongested LUE objective on
`D → ℝ` (Proposition `prop:lipschitzness-uncongested-network`). -/
theorem ExogenousLUE.lipschitzWith_lueObjective_explicit (M : ExogenousLUE A W H D) :
    LipschitzWith
      (∑ d : D, 2 * (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
        (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|)).toNNReal
      M.lueObjective := by
  let L : ℝ := ∑ d : D, 2 * (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
    (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|)
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun d _ => by
    refine mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a ha => ?_))
      (mul_nonneg M.totalDemand_nonneg (Finset.sum_nonneg fun a' _ => abs_nonneg _))
    exact add_nonneg M.totalDemand_nonneg (M.obsCount_nonneg a ha)
  refine lipschitzWith_of_nnNorm_fderiv_le M.differentiable_lueObjective fun θ => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nonneg]
  refine ContinuousLinearMap.opNorm_le_bound _ hL_nonneg fun v => ?_
  rw [fderiv_apply_eq_sum_partialDeriv (M.differentiable_lueObjective θ) v, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d : D, |partialDeriv M.lueObjective θ d * v d|
      = ∑ d : D, |partialDeriv M.lueObjective θ d| * |v d| := by
        refine Finset.sum_congr rfl fun d _ => abs_mul _ _
    _ ≤ ∑ d : D, (2 * (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
          (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|)) * ‖v‖ := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hvd : |v d| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v d
        exact mul_le_mul (M.abs_partialDeriv_lueObjective_le θ d) hvd (abs_nonneg _) (by
          refine mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a ha => ?_))
            (mul_nonneg M.totalDemand_nonneg (Finset.sum_nonneg fun a' _ => abs_nonneg _))
          exact add_nonneg M.totalDemand_nonneg (M.obsCount_nonneg a ha))
    _ = L * ‖v‖ := by rw [← Finset.sum_mul]

/-- Proposition `prop:lipschitzness-uncongested-network` (multivariate): the uncongested LUE
objective is globally Lipschitz on `D → ℝ` with a strictly positive Lipschitz constant `G`. -/
theorem ExogenousLUE.exists_lipschitzWith_lueObjective (M : ExogenousLUE A W H D) :
    ∃ G : NNReal, 0 < (G : ℝ) ∧ LipschitzWith G M.lueObjective := by
  let L : NNReal := (∑ d : D, 2 * (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
    (M.totalDemand * ∑ a' : A, |M.linkAttr a' d|)).toNNReal
  refine ⟨max L 1, lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_right L 1), ?_⟩
  exact M.lipschitzWith_lueObjective_explicit.weaken (le_max_left L 1)

end LipschitzBounds

section LipschitzBoundsUnique

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]

/-- Proposition `prop:lipschitzness-uncongested-network` (single-attribute case `[Unique D]`):
the scalar LUE objective `t ↦ M.lueObjective (fun _ => t)` is globally Lipschitz with a strictly
positive Lipschitz constant `G`. -/
theorem ExogenousLUE.exists_lipschitzWith_lueObjective_unique
    (M : ExogenousLUE A W H D) :
    ∃ G : NNReal, 0 < (G : ℝ) ∧
      LipschitzWith G (fun t : ℝ => M.lueObjective (fun _ : D => t)) := by
  let C : ℝ := 2 * (∑ a ∈ M.obsLinks, (M.totalDemand + M.obsCount a)) *
    (M.totalDemand * ∑ a' : A, |M.linkAttr a' default|)
  have hC_nonneg : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a ha => ?_))
      (mul_nonneg M.totalDemand_nonneg (Finset.sum_nonneg fun a' _ => abs_nonneg _))
    exact add_nonneg M.totalDemand_nonneg (M.obsCount_nonneg a ha)
  have hslice_eq : (fun t : ℝ => M.lueObjective (fun _ : D => t)) =
      coordSlice M.lueObjective 0 default := by
    funext t
    simp only [coordSlice_apply]
    congr 1
    ext j
    rw [Unique.eq_default j, Function.update_self]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M.lueObjective (fun _ : D => s))
      (partialDeriv M.lueObjective (fun _ : D => t) default) t := by
    intro t
    have hd := M.hasDerivAt_lueObjective_slice 0 default t
    have hupd : Function.update (0 : D → ℝ) default t = fun _ : D => t := by
      ext j
      rw [Unique.eq_default j, Function.update_self]
    rw [← hslice_eq, hupd, ← M.partialDeriv_lueObjective (fun _ : D => t) default] at hd
    exact hd
  have hdiff : Differentiable ℝ (fun t : ℝ => M.lueObjective (fun _ : D => t)) :=
    fun t => (hderiv t).differentiableAt
  have hlip : LipschitzWith C.toNNReal (fun t : ℝ => M.lueObjective (fun _ : D => t)) := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun t => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC_nonneg,
      (hderiv t).deriv, Real.norm_eq_abs]
    exact M.abs_partialDeriv_lueObjective_le (fun _ : D => t) default
  refine ⟨max C.toNNReal 1,
    lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_right C.toNNReal 1),
    hlip.weaken (le_max_left C.toNNReal 1)⟩

end LipschitzBoundsUnique

section NGDConvergence

/-- One step of 1D Normalized Gradient Descent (NGD) with step size `η`:
`ngdStep f η θ = θ - η * Real.sign (deriv f θ)` (Algorithm `alg:first-order-optimization`,
Section `sssec:convergence-ngd-uncongested-network`). -/
noncomputable def ngdStep (f : ℝ → ℝ) (η θ : ℝ) : ℝ :=
  θ - η * Real.sign (deriv f θ)

/-- Definitional equality for `ngdStep`. -/
lemma ngdStep_def (f : ℝ → ℝ) (η : ℝ) :
    ngdStep f η = fun θ => θ - η * Real.sign (deriv f θ) := by
  rfl

/-- Evaluation of `ngdStep f η` at `θ`. -/
lemma ngdStep_apply (f : ℝ → ℝ) (η θ : ℝ) :
    ngdStep f η θ = θ - η * Real.sign (deriv f θ) := by
  rfl

/-- The `k`-th iterate of 1D Normalized Gradient Descent starting from `θ₀` with step size `η`. -/
noncomputable def ngdIter (f : ℝ → ℝ) (η θ₀ : ℝ) : ℕ → ℝ :=
  fun k => (ngdStep f η)^[k] θ₀

/-- Definitional equality for `ngdIter`. -/
lemma ngdIter_def (f : ℝ → ℝ) (η θ₀ : ℝ) :
    ngdIter f η θ₀ = fun k => (ngdStep f η)^[k] θ₀ := by
  rfl

/-- Evaluation of `ngdIter` at iteration `k`. -/
lemma ngdIter_apply (f : ℝ → ℝ) (η θ₀ : ℝ) (k : ℕ) :
    ngdIter f η θ₀ k = (ngdStep f η)^[k] θ₀ := by
  rfl

/-- Initial iterate of NGD (`k = 0`). -/
@[simp]
lemma ngdIter_zero (f : ℝ → ℝ) (η θ₀ : ℝ) :
    ngdIter f η θ₀ 0 = θ₀ := by
  rfl

/-- Recursive step of NGD (`k + 1`). -/
@[simp]
lemma ngdIter_succ (f : ℝ → ℝ) (η θ₀ : ℝ) (k : ℕ) :
    ngdIter f η θ₀ (k + 1) = ngdStep f η (ngdIter f η θ₀ k) :=
  Function.iterate_succ_apply' (ngdStep f η) k θ₀

/-- Convergence of 1D Normalized Gradient Descent for any globally pseudoconvex and globally
Lipschitz function `f : ℝ → ℝ`: with step size `η = ε / G` and horizon
`T = ⌈|θ₀ - θ_target| * G / ε⌉`, there is an iterate `k ≤ T` achieving
`f (ngdIter f η θ₀ k) ≤ f θ_target + ε`. -/
theorem ngd_convergence_of_pseudoconvex_lipschitz
    {f : ℝ → ℝ} {G : NNReal} (hf_pc : Optimization.PseudoconvexOn Set.univ f)
    (hf_lip : LipschitzWith G f) (hG : 0 < (G : ℝ))
    (θ_target θ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ k ≤ Nat.ceil (|θ₀ - θ_target| * (G : ℝ) / ε),
      f (ngdIter f (ε / (G : ℝ)) θ₀ k) ≤ f θ_target + ε := by
  let η : ℝ := ε / (G : ℝ)
  let T : ℕ := Nat.ceil (|θ₀ - θ_target| * (G : ℝ) / ε)
  have hη_pos : 0 < η := div_pos hε hG
  by_contra hnone
  push Not at hnone
  have hpc_deriv := (pseudoconvexOn_univ_real_iff.mp hf_pc).2
  have hstep : ∀ k ≤ T,
      η < |ngdIter f η θ₀ k - θ_target| ∧
        |ngdIter f η θ₀ (k + 1) - θ_target| = |ngdIter f η θ₀ k - θ_target| - η := by
    intro k hk
    have hfk : f θ_target + ε < f (ngdIter f η θ₀ k) := hnone k hk
    have hfar : η < |ngdIter f η θ₀ k - θ_target| := by
      by_contra hnear
      rw [not_lt] at hnear
      have hdist := hf_lip.dist_le_mul (ngdIter f η θ₀ k) θ_target
      simp only [Real.dist_eq] at hdist
      have hle : |f (ngdIter f η θ₀ k) - f θ_target| ≤ ε := by
        calc |f (ngdIter f η θ₀ k) - f θ_target|
            ≤ (G : ℝ) * |ngdIter f η θ₀ k - θ_target| := hdist
          _ ≤ (G : ℝ) * η := mul_le_mul_of_nonneg_left hnear hG.le
          _ = ε := by dsimp [η]; field_simp [hG.ne']
      have hupper := (abs_sub_le_iff.mp hle).1
      linarith
    refine ⟨hfar, ?_⟩
    have hlt_f : f θ_target < f (ngdIter f η θ₀ k) := by linarith
    have hdir := hpc_deriv (ngdIter f η θ₀ k) θ_target hlt_f
    rw [ngdIter_succ, ngdStep_apply]
    rcases lt_trichotomy (ngdIter f η θ₀ k) θ_target with hlt | heq | hgt
    · have hsub_pos : 0 < θ_target - ngdIter f η θ₀ k := sub_pos.mpr hlt
      have hd_neg : deriv f (ngdIter f η θ₀ k) < 0 := by nlinarith
      rw [Real.sign_of_neg hd_neg, mul_neg_one, sub_neg_eq_add]
      have hdist_pos : θ_target - ngdIter f η θ₀ k = |ngdIter f η θ₀ k - θ_target| := by
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hstill : ngdIter f η θ₀ k + η < θ_target := by linarith
      rw [abs_of_neg (sub_neg.mpr hstill), abs_of_neg (sub_neg.mpr hlt)]
      ring
    · rw [heq] at hlt_f
      exact absurd hlt_f (lt_irrefl _)
    · have hsub_neg : θ_target - ngdIter f η θ₀ k < 0 := sub_neg.mpr hgt
      have hd_pos : 0 < deriv f (ngdIter f η θ₀ k) := by nlinarith
      rw [Real.sign_of_pos hd_pos, mul_one]
      have hdist_pos : ngdIter f η θ₀ k - θ_target = |ngdIter f η θ₀ k - θ_target| :=
        (abs_of_pos (sub_pos.mpr hgt)).symm
      have hstill : θ_target < ngdIter f η θ₀ k - η := by linarith
      rw [abs_of_pos (sub_pos.mpr hstill), abs_of_pos (sub_pos.mpr hgt)]
      ring
  have hdist_eq : ∀ k ≤ T, |ngdIter f η θ₀ k - θ_target| = |θ₀ - θ_target| - (k : ℝ) * η := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      rw [(hstep k hk').2, ih hk']
      push_cast
      ring
  have hT_far : η < |ngdIter f η θ₀ T - θ_target| := (hstep T le_rfl).1
  rw [hdist_eq T le_rfl] at hT_far
  have hceil : |θ₀ - θ_target| * (G : ℝ) / ε ≤ (T : ℝ) := Nat.le_ceil _
  have hT_bound : |θ₀ - θ_target| ≤ (T : ℝ) * η := by
    have heq : |θ₀ - θ_target| * (G : ℝ) / ε = |θ₀ - θ_target| / η := by
      dsimp [η]
      field_simp [hG.ne', hε.ne']
    rw [heq] at hceil
    exact (div_le_iff₀ hη_pos).mp hceil
  linarith

/-- When `f : ℝ → ℝ` attains a global minimum at `θ_star`, NGD reaches within `ε` of `f θ_star`
in at most `⌈|θ₀ - θ_star| * G / ε⌉` (`O(1 / ε)`) iterations. -/
theorem ngd_convergence_of_isMinOn
    {f : ℝ → ℝ} {G : NNReal} (hf_pc : Optimization.PseudoconvexOn Set.univ f)
    (hf_lip : LipschitzWith G f) (hG : 0 < (G : ℝ))
    {θ_star : ℝ} (hmin : IsMinOn f Set.univ θ_star)
    (θ₀ ε : ℝ) (hε : 0 < ε) :
    ∃ k ≤ Nat.ceil (|θ₀ - θ_star| * (G : ℝ) / ε),
      f θ_star ≤ f (ngdIter f (ε / (G : ℝ)) θ₀ k) ∧
        f (ngdIter f (ε / (G : ℝ)) θ₀ k) ≤ f θ_star + ε := by
  obtain ⟨k, hk, hle⟩ := ngd_convergence_of_pseudoconvex_lipschitz hf_pc hf_lip hG θ_star θ₀ ε hε
  exact ⟨k, hk, hmin (Set.mem_univ _), hle⟩

section LUEConvergence

variable {A W H D : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]

private lemma ExogenousLUE.exists_exp_tail_unique
    (M : ExogenousLUE A W H D) (s : ℝ) :
    ∃ (L C Δ : ℝ), 0 ≤ C ∧ 0 < Δ ∧
      ∀ t : ℝ, 0 ≤ t → |M.lueObjective (fun _ : D => s * t) - L| ≤ C * Real.exp (-(t * Δ)) := by
  classical
  let z : H → ℝ := fun h => s * M.pathAttr h default
  let zMax : W → ℝ := fun w => (M.pathsOf w).sup' (M.pathsOf_nonempty w) z
  let S_max : W → Finset H := fun w => (M.pathsOf w).filter (fun h => z h = zMax w)
  let S_rest : W → Finset H := fun w => (M.pathsOf w).filter (fun h => ¬ z h = zMax w)
  let pLim : H → ℝ := fun h =>
    if z h = zMax (M.od h) then 1 / ((S_max (M.od h)).card : ℝ) else 0
  let xLim : A → ℝ := fun a => ∑ h : H, M.delta a h * (M.demand (M.od h) * pLim h)
  let L : ℝ := ∑ a ∈ M.obsLinks, (xLim a - M.obsCount a) ^ 2
  have hz_le : ∀ h : H, z h ≤ zMax (M.od h) := fun h => Finset.le_sup' z (M.mem_pathsOf_self h)
  have hm_ge_one : ∀ w : W, (1 : ℝ) ≤ ((S_max w).card : ℝ) := fun w => by
    obtain ⟨h, hh, hzh⟩ := Finset.exists_mem_eq_sup' (M.pathsOf_nonempty w) z
    have hne : (S_max w).Nonempty := ⟨h, Finset.mem_filter.mpr ⟨hh, hzh.symm⟩⟩
    exact_mod_cast Nat.one_le_of_lt hne.card_pos
  have hutil : ∀ t : ℝ, ∀ h : H, M.pathUtility (fun _ : D => s * t) h = t * z h := fun t h => by
    rw [ExogenousLUE.pathUtility_def, Fintype.sum_unique]; dsimp [z]; ring
  let R : W → ℝ → ℝ := fun w t => ∑ j ∈ S_rest w, Real.exp (t * (z j - zMax w))
  have hR_nonneg : ∀ w t, 0 ≤ R w t :=
    fun w t => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hprob_eq : ∀ t : ℝ, ∀ h : H,
      M.pathProb (fun _ : D => s * t) h =
        Real.exp (t * (z h - zMax (M.od h))) / (((S_max (M.od h)).card : ℝ) + R (M.od h) t) := by
    intro t h
    set w := M.od h
    rw [ExogenousLUE.pathProb_def,
      ← Finset.softmax_add_const (M.pathsOf w) (M.pathUtility (fun _ : D => s * t)) (-(t * zMax w)),
      Finset.softmax_apply]
    have harg : ∀ j : H,
        M.pathUtility (fun _ : D => s * t) j + -(t * zMax w) = t * (z j - zMax w) :=
      fun j => by rw [hutil t j]; ring
    simp_rw [harg]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (M.pathsOf w) (fun j => z j = zMax w)]
    have hmax_sum : ∑ j ∈ S_max w, Real.exp (t * (z j - zMax w)) = ((S_max w).card : ℝ) := by
      have : ∀ j ∈ S_max w, Real.exp (t * (z j - zMax w)) = (1 : ℝ) := fun j hj => by
        rw [(Finset.mem_filter.mp hj).2, sub_self, mul_zero, Real.exp_zero]
      rw [Finset.sum_congr rfl this]; simp
    exact congrArg (· + R w t) hmax_sum
  have hprob_bound : ∀ t : ℝ, ∀ h : H,
      |M.pathProb (fun _ : D => s * t) h - pLim h| ≤ R (M.od h) t := by
    intro t h
    set w := M.od h
    set m : ℝ := ((S_max w).card : ℝ)
    have hm1 : 1 ≤ m := hm_ge_one w
    have hR0 : 0 ≤ R w t := hR_nonneg w t
    have hm_pos : 0 < m := by linarith
    have hmR_pos : 0 < m + R w t := by linarith
    rw [hprob_eq t h]; dsimp [pLim]
    split_ifs with hzeq
    · rw [hzeq, sub_self, mul_zero, Real.exp_zero]
      have hdiff : 1 / (m + R w t) - 1 / m = -(R w t / (m * (m + R w t))) := by
        field_simp [hm_pos.ne', hmR_pos.ne']; ring
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hR0 (mul_pos hm_pos hmR_pos).le)]
      exact div_le_self hR0 (by nlinarith)
    · rw [sub_zero, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hmR_pos.le)]
      have hh_rest : h ∈ S_rest w := Finset.mem_filter.mpr ⟨M.mem_pathsOf_self h, hzeq⟩
      have hexp_le : Real.exp (t * (z h - zMax w)) ≤ R w t :=
        Finset.single_le_sum (f := fun j => Real.exp (t * (z j - zMax w)))
          (fun _ _ => (Real.exp_pos _).le) hh_rest
      exact (div_le_div_of_nonneg_right hexp_le hmR_pos.le).trans (div_le_self hR0 (by linarith))
  let gaps : Finset ℝ :=
    (Finset.univ.filter fun h : H => z h < zMax (M.od h)).image (fun h => zMax (M.od h) - z h)
  let Δ : ℝ := if hne : gaps.Nonempty then gaps.min' hne else 1
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; split_ifs with hne
    · obtain ⟨h, hh, hgap⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
      linarith [(Finset.mem_filter.mp hh).2]
    · norm_num
  have hR_le : ∀ (w : W) (t : ℝ), 0 ≤ t →
      R w t ≤ (Fintype.card H : ℝ) * Real.exp (-(t * Δ)) := by
    intro w t ht
    calc R w t ≤ ∑ _j ∈ S_rest w, Real.exp (-(t * Δ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hod : M.od j = w := M.mem_pathsOf.mp (Finset.mem_filter.mp hj).1
          have hj_lt : z j < zMax (M.od j) :=
            lt_of_le_of_ne (hz_le j) (by rw [hod]; exact (Finset.mem_filter.mp hj).2)
          have hj_gap : zMax (M.od j) - z j ∈ gaps :=
            Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩, rfl⟩
          have hΔ_le : Δ ≤ zMax w - z j := by
            dsimp [Δ]; split_ifs with hne
            · rw [← hod]; exact Finset.min'_le gaps _ hj_gap
            · exact absurd ⟨_, hj_gap⟩ hne
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = ((S_rest w).card : ℝ) * Real.exp (-(t * Δ)) := by simp
      _ ≤ (Fintype.card H : ℝ) * Real.exp (-(t * Δ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (S_rest w).card_le_univ) (Real.exp_pos _).le
  let K_x : ℝ := (∑ h : H, M.demand (M.od h)) * (Fintype.card H : ℝ)
  have hK_x_nonneg : 0 ≤ K_x :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => (M.demand_pos _).le) (Nat.cast_nonneg _)
  have hlink_bound : ∀ (a : A) (t : ℝ), 0 ≤ t →
      |M.linkFlow (fun _ : D => s * t) a - xLim a| ≤ K_x * Real.exp (-(t * Δ)) := by
    intro a t ht
    rw [ExogenousLUE.linkFlow_def]; dsimp [xLim]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ h : H, |M.delta a h * (M.demand (M.od h) * M.pathProb (fun _ : D => s * t) h) -
            M.delta a h * (M.demand (M.od h) * pLim h)|
        = ∑ h : H, M.delta a h * M.demand (M.od h) *
            |M.pathProb (fun _ : D => s * t) h - pLim h| := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [show M.delta a h * (M.demand (M.od h) * M.pathProb (fun _ : D => s * t) h) -
              M.delta a h * (M.demand (M.od h) * pLim h) = (M.delta a h * M.demand (M.od h)) *
                (M.pathProb (fun _ : D => s * t) h - pLim h) by ring,
            abs_mul, abs_of_nonneg (mul_nonneg (M.delta_nonneg a h) (M.demand_pos _).le)]
      _ ≤ ∑ h : H, (1 * M.demand (M.od h)) * ((Fintype.card H : ℝ) * Real.exp (-(t * Δ))) :=
          Finset.sum_le_sum fun h _ => mul_le_mul
            (mul_le_mul_of_nonneg_right (M.delta_le_one a h) (M.demand_pos _).le)
            ((hprob_bound t h).trans (hR_le (M.od h) t ht)) (abs_nonneg _)
            (mul_nonneg zero_le_one (M.demand_pos _).le)
      _ = K_x * Real.exp (-(t * Δ)) := by simp only [one_mul, ← Finset.sum_mul, K_x, mul_assoc]
  let C : ℝ := (∑ a ∈ M.obsLinks, (M.totalDemand + |xLim a - 2 * M.obsCount a|)) * K_x
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg M.totalDemand_nonneg (abs_nonneg _))
      hK_x_nonneg
  refine ⟨L, C, Δ, hC_nonneg, hΔ_pos, fun t ht => ?_⟩
  rw [ExogenousLUE.lueObjective_def]; dsimp [L]; rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ M.obsLinks,
          |(M.linkFlow (fun _ : D => s * t) a - M.obsCount a) ^ 2 - (xLim a - M.obsCount a) ^ 2|
      = ∑ a ∈ M.obsLinks,
          |M.linkFlow (fun _ : D => s * t) a + (xLim a - 2 * M.obsCount a)| *
            |M.linkFlow (fun _ : D => s * t) a - xLim a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show (M.linkFlow (fun _ : D => s * t) a - M.obsCount a) ^ 2 -
            (xLim a - M.obsCount a) ^ 2 =
            (M.linkFlow (fun _ : D => s * t) a + (xLim a - 2 * M.obsCount a)) *
              (M.linkFlow (fun _ : D => s * t) a - xLim a) by ring, abs_mul]
    _ ≤ ∑ a ∈ M.obsLinks,
          (M.totalDemand + |xLim a - 2 * M.obsCount a|) * (K_x * Real.exp (-(t * Δ))) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul ?_ (hlink_bound a t ht) (abs_nonneg _)
          (add_nonneg M.totalDemand_nonneg (abs_nonneg _))
        have htri := abs_add_le (M.linkFlow (fun _ : D => s * t) a) (xLim a - 2 * M.obsCount a)
        rw [abs_of_nonneg (M.linkFlow_nonneg _ a)] at htri
        linarith [M.linkFlow_le_totalDemand (fun _ : D => s * t) a]
    _ = C * Real.exp (-(t * Δ)) := by rw [← Finset.sum_mul, ← mul_assoc]

private lemma ExogenousLUE.exists_poly_target_unique
    (M : ExogenousLUE A W H D) :
    ∃ (R₀ K : ℝ), 0 ≤ R₀ ∧ 0 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ∃ θ_target : ℝ,
        |θ_target| ≤ R₀ + K / ε ∧
        M.lueObjective (fun _ : D => θ_target) ≤
          sInf (Set.range (fun t : ℝ => M.lueObjective (fun _ : D => t))) + ε / 2 := by
  let g : ℝ → ℝ := fun t => M.lueObjective (fun _ : D => t)
  let L_inf : ℝ := sInf (Set.range g)
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact M.lueObjective_nonneg _⟩
  obtain ⟨L_pos, C_pos, Δ_pos, hC_pos, hΔ_pos, htail_pos⟩ := M.exists_exp_tail_unique 1
  obtain ⟨L_neg, C_neg, Δ_neg, hC_neg, hΔ_neg, htail_neg⟩ := M.exists_exp_tail_unique (-1)
  have hexp_bound : ∀ {C Δ η t : ℝ}, 0 ≤ C → 0 < Δ → 0 < η → C / (Δ * η) ≤ t →
      C * Real.exp (-(t * Δ)) ≤ η := by
    intro C Δ η t _ hΔ hη ht
    have h1 : C ≤ t * (Δ * η) := (div_le_iff₀ (mul_pos hΔ hη)).mp ht
    have h2 : t * Δ + 1 ≤ Real.exp (t * Δ) := Real.add_one_le_exp (t * Δ)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos (t * Δ))).mpr (by nlinarith)
  have hinf_le : ∀ {s L C Δ : ℝ}, 0 ≤ C → 0 < Δ →
      (∀ t : ℝ, 0 ≤ t → |g (s * t) - L| ≤ C * Real.exp (-(t * Δ))) → L_inf ≤ L := by
    intro s L C Δ hC hΔ htail
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let t : ℝ := C / (Δ * δ)
    have h1 := (abs_sub_le_iff.mp (htail t (div_nonneg hC (mul_pos hΔ hδ).le))).1
    have h2 := hexp_bound hC hΔ hδ le_rfl
    exact (csInf_le hbdd ⟨s * t, rfl⟩).trans (by linarith)
  have htail_case : ∀ {s L C Δ : ℝ}, |s| = 1 → 0 ≤ C → 0 < Δ → L_inf = L →
      (∀ t : ℝ, 0 ≤ t → |g (s * t) - L| ≤ C * Real.exp (-(t * Δ))) →
      ∃ R₀ K : ℝ, 0 ≤ R₀ ∧ 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
        ∃ θ : ℝ, |θ| ≤ R₀ + K / ε ∧ g θ ≤ L_inf + ε / 2 := by
    intro s L C Δ hs hC hΔ hEq htail
    refine ⟨0, 2 * C / Δ, le_rfl,
      div_nonneg (mul_nonneg (by norm_num) hC) hΔ.le, fun ε hε => ?_⟩
    let t : ℝ := (2 * C / Δ) / ε
    have ht0 : 0 ≤ t := div_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hΔ.le) hε.le
    have ht_eq : C / (Δ * (ε / 2)) = t := by dsimp [t]; field_simp [hΔ.ne', hε.ne']
    have h1 := (abs_sub_le_iff.mp (htail t ht0)).1
    have h2 := hexp_bound hC hΔ (half_pos hε) ht_eq.le
    refine ⟨s * t, ?_, by linarith⟩
    rw [abs_mul, hs, one_mul, abs_of_nonneg ht0, zero_add]
  rcases eq_or_lt_of_le (hinf_le hC_pos hΔ_pos htail_pos) with hpos_eq | hpos_lt
  · exact htail_case (by norm_num) hC_pos hΔ_pos hpos_eq htail_pos
  · rcases eq_or_lt_of_le (hinf_le hC_neg hΔ_neg htail_neg) with hneg_eq | hneg_lt
    · exact htail_case (by norm_num) hC_neg hΔ_neg hneg_eq htail_neg
    · let δ : ℝ := min (L_pos - L_inf) (L_neg - L_inf) / 2
      have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hpos_lt) (sub_pos.mpr hneg_lt))
      let R : ℝ := max (C_pos / (Δ_pos * δ)) (C_neg / (Δ_neg * δ))
      have hR0 : 0 ≤ R := (div_nonneg hC_pos (mul_pos hΔ_pos hδ).le).trans (le_max_left _ _)
      have hfar : ∀ t : ℝ, R ≤ |t| → L_inf + δ ≤ g t := by
        intro t htR
        rcases le_or_gt 0 t with ht0 | ht_neg
        · rw [abs_of_nonneg ht0] at htR
          have htail := htail_pos t ht0; simp only [one_mul] at htail
          have hbound := hexp_bound hC_pos hΔ_pos hδ ((le_max_left _ _).trans htR)
          have h1 := (abs_sub_le_iff.mp htail).2
          have h2 : 2 * δ ≤ L_pos - L_inf := by
            dsimp [δ]; linarith [min_le_left (L_pos - L_inf) (L_neg - L_inf)]
          linarith
        · rw [abs_of_neg ht_neg] at htR
          have htail := htail_neg (-t) (by linarith); simp only [neg_one_mul, neg_neg] at htail
          have hbound := hexp_bound hC_neg hΔ_neg hδ ((le_max_right _ _).trans htR)
          have h1 := (abs_sub_le_iff.mp htail).2
          have h2 : 2 * δ ≤ L_neg - L_inf := by
            dsimp [δ]; linarith [min_le_right (L_pos - L_inf) (L_neg - L_inf)]
          linarith
      obtain ⟨_, _, hlip⟩ := M.exists_lipschitzWith_lueObjective_unique
      have hne_Icc : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith [hR0], by linarith [hR0]⟩
      obtain ⟨θ_star, _, hθ_min⟩ :=
        isCompact_Icc.exists_isMinOn hne_Icc hlip.continuous.continuousOn
      have hne_range : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
      obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ :=
        exists_lt_of_csInf_lt hne_range (by linarith : L_inf < L_inf + δ)
      have ht₀_mem : t₀ ∈ Set.Icc (-R) R := abs_le.mp <| le_of_not_gt fun hgt =>
        not_le.mpr ht₀ (hfar t₀ hgt.le)
      have hstar_lt : g θ_star < L_inf + δ := (hθ_min ht₀_mem).trans_lt ht₀
      have hstar_le : g θ_star ≤ L_inf := by
        refine le_csInf hne_range ?_
        rintro _ ⟨t, rfl⟩
        by_cases ht : t ∈ Set.Icc (-R) R
        · exact hθ_min ht
        · have hge : R ≤ |t| := le_of_not_gt fun hlt => ht (abs_le.mp hlt.le)
          linarith [hstar_lt, hfar t hge]
      refine ⟨|θ_star|, 0, abs_nonneg _, le_rfl, fun ε hε => ⟨θ_star, by simp, ?_⟩⟩
      change g θ_star ≤ L_inf + ε / 2; linarith

/-- Proposition `prop:convergence-ngd-uncongested-network` (single-attribute uncongested LUE,
without assuming existence of a global minimizer): if `[Unique D]` and `M.lueObjective` is
coordinate-wise pseudoconvex, then there exist uniform constants `G > 0` (Lipschitz constant of
the scalar objective), `C₁ ≥ 0`, and `C₂ ≥ 0` such that for every `ε > 0`, 1D NGD with fixed
Lipschitz step size `η = ε / (2 G)` reaches `sInf (Set.range M.lueObjective) + ε` within
`⌈C₁ / ε + C₂ / ε²⌉` (`poly(1/ε)`) iterations. -/
theorem ExogenousLUE.ngd_convergence_lueObjective_unique
    (M : ExogenousLUE A W H D)
    (hpc : CoordinateWisePseudoconvex M.lueObjective)
    (θ₀ : ℝ) :
    ∃ (G : NNReal) (C₁ C₂ : ℝ),
      0 < (G : ℝ) ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      LipschitzWith G (fun t : ℝ => M.lueObjective (fun _ : D => t)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ k ≤ Nat.ceil (C₁ / ε + C₂ / ε ^ 2),
          M.lueObjective
            (fun _ : D => ngdIter (fun t : ℝ => M.lueObjective (fun _ : D => t))
              (ε / (2 * (G : ℝ))) θ₀ k) ≤
            sInf (Set.range M.lueObjective) + ε := by
  let g : ℝ → ℝ := fun t => M.lueObjective (fun _ : D => t)
  have hslice_eq : g = coordSlice M.lueObjective 0 default := by
    funext t
    simp only [g, coordSlice_apply]
    congr 1
    ext j
    rw [Unique.eq_default j, Function.update_self]
  have hpc_g : Optimization.PseudoconvexOn Set.univ g := by
    rw [hslice_eq]
    exact coordinateWisePseudoconvex_iff_pseudoconvexOn.mp hpc 0 default
  obtain ⟨G, hG, hlip⟩ := M.exists_lipschitzWith_lueObjective_unique
  have hrange_eq : Set.range g = Set.range M.lueObjective := by
    ext y
    simp only [Set.mem_range, g]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨fun _ => t, rfl⟩
    · rintro ⟨θ, rfl⟩
      refine ⟨θ default, ?_⟩
      congr 1
      ext j
      rw [Unique.eq_default j]
  obtain ⟨R₀, K, hR₀, hK, htarget⟩ := M.exists_poly_target_unique
  let C₁ : ℝ := 2 * (G : ℝ) * (|θ₀| + R₀)
  let C₂ : ℝ := 2 * (G : ℝ) * K
  have hC₁ : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg (by norm_num) hG.le) (add_nonneg (abs_nonneg _) hR₀)
  have hC₂ : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg (by norm_num) hG.le) hK
  refine ⟨G, C₁, C₂, hG, hC₁, hC₂, hlip, fun ε hε => ?_⟩
  obtain ⟨θ_target, hθ_abs, hθ_val⟩ := htarget ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hk, hconv⟩ := ngd_convergence_of_pseudoconvex_lipschitz hpc_g hlip hG θ_target θ₀
    (ε / 2) hhalf
  have hstep_eq : (ε / 2) / (G : ℝ) = ε / (2 * (G : ℝ)) := div_div ε 2 (G : ℝ)
  have hbound : |θ₀ - θ_target| * (G : ℝ) / (ε / 2) ≤ C₁ / ε + C₂ / ε ^ 2 := by
    have habs : |θ₀ - θ_target| ≤ |θ₀| + R₀ + K / ε := by
      have htri : |θ₀ - θ_target| ≤ |θ₀| + |θ_target| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le θ₀ 0 θ_target
      linarith
    have hcoeff : 0 ≤ 2 * (G : ℝ) / ε :=
      div_nonneg (mul_nonneg (by norm_num) hG.le) hε.le
    have hmul := mul_le_mul_of_nonneg_left habs hcoeff
    have hlhs : 2 * (G : ℝ) / ε * |θ₀ - θ_target| = |θ₀ - θ_target| * (G : ℝ) / (ε / 2) := by
      field_simp [hε.ne']
    have hrhs : 2 * (G : ℝ) / ε * (|θ₀| + R₀ + K / ε) = C₁ / ε + C₂ / ε ^ 2 := by
      dsimp [C₁, C₂]
      field_simp [hε.ne']
    linarith
  refine ⟨k, hk.trans (Nat.ceil_mono hbound), ?_⟩
  rw [← hrange_eq]
  rw [hstep_eq] at hconv
  change g (ngdIter g (ε / (2 * (G : ℝ))) θ₀ k) ≤ sInf (Set.range g) + ε
  linarith [hconv, hθ_val]

/-- Proposition `prop:convergence-ngd-uncongested-network` (`O(1/ε)` convergence rate when a
global minimizer `θ_star` exists on the single-attribute uncongested LUE objective). -/
theorem ExogenousLUE.ngd_convergence_lueObjective_unique_of_isMinOn
    (M : ExogenousLUE A W H D)
    (hpc : CoordinateWisePseudoconvex M.lueObjective)
    {θ_star : D → ℝ} (hmin : IsMinOn M.lueObjective Set.univ θ_star)
    (θ₀ : ℝ) :
    ∃ G : NNReal, 0 < (G : ℝ) ∧
      LipschitzWith G (fun t : ℝ => M.lueObjective (fun _ : D => t)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ k ≤ Nat.ceil (|θ₀ - θ_star default| * (G : ℝ) / ε),
          M.lueObjective θ_star ≤
            M.lueObjective
              (fun _ : D =>
                ngdIter (fun t : ℝ => M.lueObjective (fun _ : D => t)) (ε / (G : ℝ)) θ₀ k) ∧
          M.lueObjective
            (fun _ : D =>
              ngdIter (fun t : ℝ => M.lueObjective (fun _ : D => t)) (ε / (G : ℝ)) θ₀ k) ≤
            sInf (Set.range M.lueObjective) + ε := by
  let g : ℝ → ℝ := fun t => M.lueObjective (fun _ : D => t)
  have hpc_joint : Optimization.PseudoconvexOn Set.univ M.lueObjective :=
    coordinateWisePseudoconvex_iff_pseudoconvexOn_of_unique.mp hpc
  have hslice_eq : g = coordSlice M.lueObjective 0 default := by
    funext t
    simp only [g, coordSlice_apply]
    congr 1
    ext j
    rw [Unique.eq_default j, Function.update_self]
  have hpc_g : Optimization.PseudoconvexOn Set.univ g := by
    rw [hslice_eq]
    exact coordinateWisePseudoconvex_iff_pseudoconvexOn.mp
      (pseudoconvexOn_imp_coordinateWise hpc_joint) 0 default
  obtain ⟨G, hG, hlip⟩ := M.exists_lipschitzWith_lueObjective_unique
  have hstar_eq : M.lueObjective θ_star = g (θ_star default) := by
    dsimp [g]
    congr 1
    ext j
    rw [Unique.eq_default j]
  have hle_inf : M.lueObjective θ_star ≤ sInf (Set.range M.lueObjective) := by
    refine le_csInf (Set.range_nonempty M.lueObjective) ?_
    rintro _ ⟨θ, rfl⟩
    exact hmin (Set.mem_univ θ)
  refine ⟨G, hG, hlip, fun ε hε => ?_⟩
  obtain ⟨k, hk, hconv⟩ := ngd_convergence_of_pseudoconvex_lipschitz hpc_g hlip hG
    (θ_star default) θ₀ ε hε
  refine ⟨k, hk, hmin (Set.mem_univ _), ?_⟩
  change g (ngdIter g (ε / (G : ℝ)) θ₀ k) ≤ sInf (Set.range M.lueObjective) + ε
  linarith [hconv, hstar_eq, hle_inf]

end LUEConvergence

end NGDConvergence

end Papers.arxiv_2204_10964
