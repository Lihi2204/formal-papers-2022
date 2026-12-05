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
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Counterexamples and Refutations for Coordinate-Wise LUE Optimization Claims

This module constructs five concrete `ExogenousLUE` network instances satisfying all standing
hypotheses of the paper (finite links, O-D pairs, and paths; nonempty path sets `H_w`; strictly
positive demands `q_w > 0`; nonnegative observed counts `x̄_a ≥ 0`; linear utilities;
multinomial logit path probabilities via `Finset.softmax`) and proves 0-`sorry` refutations under
standard Lean axioms for the five false coordinate-wise optimization propositions:

1. `counterexNet1D` (`refute_prop_pseudoconvexity_uncongested_network`): refutes
   `prop:pseudoconvexity-uncongested-network` even in 1D with 2 paths per O-D pair, strictly
   monotone link flows, and every observed count in range.
2. `counterexNetZeroErr2D` (`refute_prop_pseudoconvexity_zero_error`): refutes
   `prop:pseudoconvexity-uncongested-network` even under zero measurement error (`x(θ⋆) = x̄`).
3. `counterexNet2D3Link`: simultaneously satisfies `CoordinateWisePseudoconvex`,
   `CoordinateWiseMonotone`, exact range attainment, and existence of a global minimum, while
   refuting `prop:global-optimality-pseudo-convexity-uncongested-network` (a stationary point
   need not be globally optimal), `prop:uniqueness-uncongested-network` (two distinct global
   minima exist), and `prop:gradients-direction-small-uncongested-network` (`-∇ℓ` need not point
   toward any global minimum).
4. `counterexNetJointPC2D`: refutes `prop:uniqueness-uncongested-network` and the coordinate-wise
   descent inequality `eq:coordinate-wise-pseudoconvexity-congested-case` even for jointly
   pseudo-convex LUE objectives (`Optimization.PseudoconvexOn Set.univ`).
5. `counterexNetNoZeroGrad2D` (`refute_prop_existence_local_optima_multidim`): refutes
   `prop:existence-local-optima-uncongested-network-with-error` in 2D (every observed link flow is
   coordinate-wise monotone and reaches its observed count, yet `∂ℓ/∂θ₀ < 0` everywhere).
-/

public section

namespace Papers.arxiv_2204_10964

open scoped BigOperators
open Finset
open PaperLib

section PrivateHelpers

private lemma sigmoid_strictMono_linear {a b : ℝ} (ha : a ≠ 0) :
    StrictMono (fun t : ℝ => Real.sigmoid (a * t + b)) ∨
      StrictAnti (fun t : ℝ => Real.sigmoid (a * t + b)) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · right
    intro t₁ t₂ ht
    exact Real.sigmoid_strictMono (by nlinarith)
  · left
    intro t₁ t₂ ht
    exact Real.sigmoid_strictMono (by nlinarith)

private lemma sigmoid_one_bounds :
    (2 / 3 : ℝ) < Real.sigmoid 1 ∧ Real.sigmoid 1 < (3 / 4 : ℝ) := by
  have hlt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hgt27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ hexp_pos hlt3
  have hinv_lt : Real.exp (-1) < (1 / 2.7 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hgt27
  rw [Real.sigmoid_def]
  constructor
  · rw [lt_inv_comm₀ (by positivity) (by positivity)]
    linarith
  · rw [inv_lt_comm₀ (by positivity) (by positivity)]
    linarith

private lemma sigmoid_ten_gt : (999 / 1000 : ℝ) < Real.sigmoid 10 := by
  have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h10 : (1024 : ℝ) < Real.exp 10 := by
    have he : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ < (Real.exp 1) ^ 10 := by gcongr
  have hneg : Real.exp (-10) < (1 / 1024 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h10
  rw [Real.sigmoid_def, lt_inv_comm₀ (by positivity) (by positivity)]
  linarith

private lemma sigmoid_three_gt : (9 / 10 : ℝ) < Real.sigmoid 3 := by
  have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (19 : ℝ) < Real.exp 3 := by
    have he : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    calc (19 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := by gcongr
  have hneg : Real.exp (-3) < (1 / 19 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h3
  rw [Real.sigmoid_def, lt_inv_comm₀ (by positivity) (by positivity)]
  linarith

private lemma pseudoconvexOn_quadratic_real {A B C : ℝ} (hA : 0 < A) :
    Optimization.PseudoconvexOn Set.univ (fun u : ℝ => A * u ^ 2 + B * u + C) := by
  rw [pseudoconvexOn_univ_real_iff]
  have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ => A * x ^ 2 + B * x + C) (2 * A * u + B) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => A * x ^ 2) (A * (2 * u)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul A)
    have h2 : HasDerivAt (fun x : ℝ => B * x) B u := by
      simpa using (hasDerivAt_id u).const_mul B
    exact ((h1.add h2).add_const C).congr_deriv (by ring)
  refine ⟨fun u => (hd u).differentiableAt, fun x y hlt => ?_⟩
  rw [(hd x).deriv]
  nlinarith [sq_nonneg (y - x)]

private lemma pseudoconvexOn_comp_strictMono_deriv_pos {q g : ℝ → ℝ}
    (hq : Optimization.PseudoconvexOn Set.univ q) (hg : Differentiable ℝ g)
    (hpos : ∀ x : ℝ, 0 < deriv g x) :
    Optimization.PseudoconvexOn Set.univ (q ∘ g) := by
  rw [pseudoconvexOn_univ_real_iff] at hq ⊢
  rcases hq with ⟨hqdiff, hqpc⟩
  have hmono : StrictMono g := strictMono_of_deriv_pos hpos
  refine ⟨hqdiff.comp hg, fun x y hlt => ?_⟩
  have hcomp : HasDerivAt (q ∘ g) (deriv q (g x) * deriv g x) x :=
    (hqdiff (g x)).hasDerivAt.comp x (hg x).hasDerivAt
  rw [hcomp.deriv]
  have hqneg : deriv q (g x) * (g y - g x) < 0 := hqpc (g x) (g y) hlt
  have hgx_pos : 0 < deriv g x := hpos x
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hgy : g y < g x := hmono hyx
    have hqpos : 0 < deriv q (g x) := by nlinarith
    have hmul : 0 < deriv q (g x) * deriv g x := mul_pos hqpos hgx_pos
    nlinarith
  · exact absurd hlt (lt_irrefl _)
  · have hgy : g x < g y := hmono hxy
    have hqneg' : deriv q (g x) < 0 := by nlinarith
    have hmul : deriv q (g x) * deriv g x < 0 := mul_neg_of_neg_of_pos hqneg' hgx_pos
    nlinarith

private lemma sigmoid_log_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) :
    Real.sigmoid (Real.log (a / b)) = a / c := by
  rw [← hc, Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos ha hb)]
  field_simp

private lemma sigmoid_log_nine : Real.sigmoid (Real.log 9) = 9 / 10 := by
  simpa using sigmoid_log_div 9 1 10 (by norm_num) (by norm_num) (by norm_num)

private lemma sigmoid_eq_exp_div (t : ℝ) :
    Real.sigmoid t = Real.exp t / (1 + Real.exp t) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have h : 0 < Real.exp t := Real.exp_pos t
  field_simp
  ring

private lemma sigmoid_div_one_sub (t : ℝ) :
    Real.sigmoid t / (1 - Real.sigmoid t) = Real.exp t := by
  rw [sigmoid_eq_exp_div]
  have h : 0 < Real.exp t := Real.exp_pos t
  field_simp
  ring

private lemma singleLink_delta {A W D : Type*} [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W A D) (hin : ∀ a h, M.inPath a h = (a == h)) (a h : A) :
    M.delta a h = if a = h then 1 else 0 := by
  simp [Network.delta_def, hin]

private lemma singleLink_pathAttr {A W D : Type*} [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W A D) (hin : ∀ a h, M.inPath a h = (a == h)) (h : A) (d : D) :
    M.pathAttr h d = M.linkAttr h d := by
  simp [ExogenousLUE.pathAttr_def, singleLink_delta M hin, eq_comm]

private lemma singleLink_linkFlow {A W D : Type*} [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W A D) (hin : ∀ a h, M.inPath a h = (a == h))
    (θ : D → ℝ) (a : A) :
    M.linkFlow θ a = M.demand (M.od a) * M.pathProb θ a := by
  simp [ExogenousLUE.linkFlow_def, singleLink_delta M hin]

private lemma not_pseudoconvexOn_two_sigmoid_sq {c0 c1 : ℝ}
    (hc0_ge : 9 / 10 ≤ c0) (hc0_lt : c0 < 1) (hc1_pos : 0 < c1) (hc1_le : c1 ≤ 1 / 10) :
    ¬ Optimization.PseudoconvexOn Set.univ
      (fun t : ℝ => (Real.sigmoid t - c0) ^ 2 + (Real.sigmoid (10 * t) - c1) ^ 2) := by
  intro hpc
  rw [pseudoconvexOn_univ_real_iff] at hpc
  have hsig1 := sigmoid_one_bounds
  have hsig10 := sigmoid_ten_gt
  have hsig10_lt : Real.sigmoid 10 < 1 := Real.sigmoid_lt_one 10
  have h0 : (Real.sigmoid 0 - c0) ^ 2 + (Real.sigmoid (10 * 0) - c1) ^ 2 < 1 / 2 := by
    rw [mul_zero, Real.sigmoid_zero]
    have h1 : (1 / 2 - c0) ^ 2 < 1 / 4 := by nlinarith
    have h2 : (1 / 2 - c1) ^ 2 < 1 / 4 := by nlinarith
    linarith
  have h1 : (8 / 10 : ℝ) < (Real.sigmoid 1 - c0) ^ 2 + (Real.sigmoid (10 * 1) - c1) ^ 2 := by
    rw [mul_one]
    have h1sq : 0 ≤ (Real.sigmoid 1 - c0) ^ 2 := sq_nonneg _
    have h2 : (899 / 1000 : ℝ) < Real.sigmoid 10 - c1 := by linarith
    nlinarith
  have hlt : (Real.sigmoid 0 - c0) ^ 2 + (Real.sigmoid (10 * 0) - c1) ^ 2 <
      (Real.sigmoid 1 - c0) ^ 2 + (Real.sigmoid (10 * 1) - c1) ^ 2 :=
    lt_trans h0 (lt_trans (by norm_num) h1)
  have hderiv_neg := hpc.2 1 0 hlt
  have hd1 : HasDerivAt (fun t : ℝ => (Real.sigmoid t - c0) ^ 2)
      (2 * (Real.sigmoid 1 - c0) * (Real.sigmoid 1 * (1 - Real.sigmoid 1))) 1 := by
    refine (((Real.hasDerivAt_sigmoid 1).sub_const c0).pow 2).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun t : ℝ => (Real.sigmoid (10 * t) - c1) ^ 2)
      (2 * (Real.sigmoid 10 - c1) * (Real.sigmoid 10 * (1 - Real.sigmoid 10) * 10)) 1 := by
    have hlin : HasDerivAt (fun t : ℝ => 10 * t) 10 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul 10
    have hsig : HasDerivAt (fun t : ℝ => Real.sigmoid (10 * t))
        (Real.sigmoid (10 * 1) * (1 - Real.sigmoid (10 * 1)) * 10) 1 :=
      (Real.hasDerivAt_sigmoid (10 * 1)).comp 1 hlin
    refine ((hsig.sub_const c1).pow 2).congr_deriv ?_
    rw [mul_one]
    ring
  rw [(hd1.fun_add hd2).deriv] at hderiv_neg
  have ht1 : 2 * (Real.sigmoid 1 - c0) * (Real.sigmoid 1 * (1 - Real.sigmoid 1)) ≤
      -(1 / 20 : ℝ) := by
    have ha : Real.sigmoid 1 - c0 ≤ -(3 / 20 : ℝ) := by linarith [hsig1.2]
    have hb : (1 / 6 : ℝ) ≤ Real.sigmoid 1 * (1 - Real.sigmoid 1) := by
      nlinarith [hsig1.1, hsig1.2]
    nlinarith
  have ht2 : 2 * (Real.sigmoid 10 - c1) * (Real.sigmoid 10 * (1 - Real.sigmoid 10) * 10) ≤
      (1 / 50 : ℝ) := by
    have ha0 : 0 ≤ Real.sigmoid 10 - c1 := by linarith
    have ha1 : Real.sigmoid 10 - c1 ≤ 1 := by linarith
    have hb0 : 0 ≤ Real.sigmoid 10 * (1 - Real.sigmoid 10) * 10 := by
      have hp : 0 ≤ Real.sigmoid 10 := Real.sigmoid_nonneg 10
      nlinarith
    have hb1 : Real.sigmoid 10 * (1 - Real.sigmoid 10) * 10 ≤ 1 / 100 := by nlinarith
    nlinarith
  linarith

end PrivateHelpers

section Counterexample1_Pseudoconvexity1D

/-- 1D counterexample network with 2 O-D pairs, 4 disjoint links/paths, 1 attribute (`D = Unit`),
demands `q = 1`, link attributes `(1, 0, 10, 0)`, observed links `{0, 2}`, and observed counts
`x̄₀ = 9/10`, `x̄₂ = 1/10`. -/
noncomputable def counterexNet1D : ExogenousLUE (Fin 4) (Fin 2) (Fin 4) Unit where
  od h := if h.val < 2 then 0 else 1
  paths_nonempty w := by
    fin_cases w
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  inPath a h := a == h
  obsLinks := {0, 2}
  demand _ := 1
  demand_pos _ := one_pos
  obsCount a := if a = 0 then (9 / 10 : ℝ) else if a = 2 then (1 / 10 : ℝ) else 0
  obsCount_nonneg a ha := by
    fin_cases a <;> simp at ha
    · norm_num
    · norm_num
  linkAttr a _ := if a = 0 then 1 else if a = 2 then 10 else 0

lemma counterexNet1D_pathsOf_zero : counterexNet1D.pathsOf 0 = {0, 1} := by
  ext h
  fin_cases h <;> simp [Network.pathsOf_def, counterexNet1D]

lemma counterexNet1D_pathsOf_one : counterexNet1D.pathsOf 1 = {2, 3} := by
  ext h
  fin_cases h <;> simp [Network.pathsOf_def, counterexNet1D]

theorem counterexNet1D_pathsOf_card (w : Fin 2) : (counterexNet1D.pathsOf w).card = 2 := by
  fin_cases w <;> dsimp
  · rw [counterexNet1D_pathsOf_zero]
    decide
  · rw [counterexNet1D_pathsOf_one]
    decide

lemma counterexNet1D_linkFlow_zero (θ : Unit → ℝ) :
    counterexNet1D.linkFlow θ 0 = Real.sigmoid (θ ()) := by
  rw [singleLink_linkFlow counterexNet1D (fun _ _ => rfl),
    show counterexNet1D.demand (counterexNet1D.od 0) = 1 from rfl, one_mul,
    counterexNet1D.pathProb_eq_sigmoid_of_pair θ (by decide : (0 : Fin 4) ≠ 1)
      counterexNet1D_pathsOf_zero]
  congr 1
  simp only [ExogenousLUE.pathUtility_def, Fintype.sum_unique,
    singleLink_pathAttr counterexNet1D (fun _ _ => rfl)]
  simp [counterexNet1D]

lemma counterexNet1D_linkFlow_two (θ : Unit → ℝ) :
    counterexNet1D.linkFlow θ 2 = Real.sigmoid (10 * θ ()) := by
  rw [singleLink_linkFlow counterexNet1D (fun _ _ => rfl),
    show counterexNet1D.demand (counterexNet1D.od 2) = 1 from rfl, one_mul,
    counterexNet1D.pathProb_eq_sigmoid_of_pair θ (by decide : (2 : Fin 4) ≠ 3)
      counterexNet1D_pathsOf_one]
  congr 1
  simp only [ExogenousLUE.pathUtility_def, Fintype.sum_unique,
    singleLink_pathAttr counterexNet1D (fun _ _ => rfl)]
  simp [counterexNet1D]
  ring

lemma counterexNet1D_lueObjective_eq (θ : Unit → ℝ) :
    counterexNet1D.lueObjective θ =
      (Real.sigmoid (θ ()) - 9 / 10) ^ 2 + (Real.sigmoid (10 * θ ()) - 1 / 10) ^ 2 := by
  rw [ExogenousLUE.lueObjective_def]
  have hobs : counterexNet1D.obsLinks = {0, 2} := rfl
  rw [hobs, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    counterexNet1D_linkFlow_zero, counterexNet1D_linkFlow_two]
  simp [counterexNet1D]

theorem counterexNet1D_obsLinkFlow_strictMono :
    ∀ a ∈ counterexNet1D.obsLinks,
      CoordinateWiseStrictMono (fun θ => counterexNet1D.linkFlow θ a) := by
  intro a ha
  rw [coordinateWiseStrictMono_iff]
  intro θ d
  have hd : d = () := rfl
  subst hd
  have hupd : ∀ t : ℝ, Function.update θ () t () = t := fun t => by simp
  have ha' : a = 0 ∨ a = 2 := by simpa [counterexNet1D] using ha
  rcases ha' with rfl | rfl
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNet1D_linkFlow_zero, hupd]
    exact Real.sigmoid_strictMono ht
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNet1D_linkFlow_two, hupd]
    exact Real.sigmoid_strictMono (by linarith)

theorem counterexNet1D_obsLinkFlow_monotone :
    ∀ a ∈ counterexNet1D.obsLinks,
      CoordinateWiseMonotone (fun θ => counterexNet1D.linkFlow θ a) :=
  fun a ha => (counterexNet1D_obsLinkFlow_strictMono a ha).coordinateWiseMonotone

theorem counterexNet1D_obsCount_in_range :
    ∀ a ∈ counterexNet1D.obsLinks,
      counterexNet1D.obsCount a ∈ Set.range (fun θ => counterexNet1D.linkFlow θ a) := by
  intro a ha
  have ha' : a = 0 ∨ a = 2 := by simpa [counterexNet1D] using ha
  rcases ha' with rfl | rfl
  · refine ⟨fun _ => Real.log 9, ?_⟩
    dsimp only; rw [counterexNet1D_linkFlow_zero, sigmoid_log_nine]; simp [counterexNet1D]
  · refine ⟨fun _ => Real.log (1 / 9) / 10, ?_⟩
    have hs1 : Real.sigmoid (Real.log (1 / 9)) = 1 / 10 :=
      sigmoid_log_div 1 9 10 (by norm_num) (by norm_num) (by norm_num)
    dsimp only
    rw [counterexNet1D_linkFlow_two,
      show 10 * (Real.log (1 / 9) / 10) = Real.log (1 / 9) by ring, hs1]
    simp [counterexNet1D]

theorem counterexNet1D_not_coordinateWisePseudoconvex :
    ¬ CoordinateWisePseudoconvex counterexNet1D.lueObjective := by
  intro hpc
  have hslice : coordSlice counterexNet1D.lueObjective (fun _ => 0) () =
      fun t : ℝ => (Real.sigmoid t - 9 / 10) ^ 2 + (Real.sigmoid (10 * t) - 1 / 10) ^ 2 := by
    funext t
    simp [coordSlice_apply, counterexNet1D_lueObjective_eq]
  have hnot := not_pseudoconvexOn_two_sigmoid_sq (c0 := 9 / 10) (c1 := 1 / 10)
    le_rfl (by norm_num) (by norm_num) le_rfl
  rw [← hslice] at hnot
  exact hnot (coordinateWisePseudoconvex_iff_pseudoconvexOn.mp hpc (fun _ => 0) ())

theorem counterexNet1D_not_pseudoconvexOn :
    ¬ Optimization.PseudoconvexOn Set.univ counterexNet1D.lueObjective := fun hpc =>
  counterexNet1D_not_coordinateWisePseudoconvex (pseudoconvexOn_imp_coordinateWise hpc)

/-- Formal refutation of `prop:pseudoconvexity-uncongested-network` even in 1D with 2 paths per
O-D pair, strictly monotone observed link flows, and every observed count in range. -/
theorem refute_prop_pseudoconvexity_uncongested_network :
    ¬ (∀ (M : ExogenousLUE (Fin 4) (Fin 2) (Fin 4) Unit),
        (∀ w, (M.pathsOf w).card = 2) →
        (∀ a ∈ M.obsLinks, CoordinateWiseStrictMono (fun θ => M.linkFlow θ a)) →
        (∀ a ∈ M.obsLinks, M.obsCount a ∈ Set.range (fun θ => M.linkFlow θ a)) →
        CoordinateWisePseudoconvex M.lueObjective) := by
  intro h
  exact counterexNet1D_not_coordinateWisePseudoconvex
    (h counterexNet1D counterexNet1D_pathsOf_card counterexNet1D_obsLinkFlow_strictMono
      counterexNet1D_obsCount_in_range)

end Counterexample1_Pseudoconvexity1D

section Counterexample2_ZeroError2D

/-- 2D counterexample network with zero measurement error: `A = Fin 4`, `W = Fin 2`, `H = Fin 4`,
`D = Fin 2`, demands `q = 1`, link 0 attr `(1, 3)`, link 2 attr `(10, -3)`, observed links
`{0, 2}`, and observed counts `x̄₀ = σ(3)`, `x̄₂ = σ(-3)` realized exactly at `θ⋆ = ![0, 1]`. -/
noncomputable def counterexNetZeroErr2D : ExogenousLUE (Fin 4) (Fin 2) (Fin 4) (Fin 2) where
  od h := if h.val < 2 then 0 else 1
  paths_nonempty w := by
    fin_cases w
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  inPath a h := a == h
  obsLinks := {0, 2}
  demand _ := 1
  demand_pos _ := one_pos
  obsCount a := if a = 0 then Real.sigmoid 3 else if a = 2 then Real.sigmoid (-3) else 0
  obsCount_nonneg a ha := by
    fin_cases a <;> simp at ha
    · exact Real.sigmoid_nonneg 3
    · exact Real.sigmoid_nonneg (-3)
  linkAttr a d :=
    if a = 0 then (if d = 0 then 1 else 3)
    else if a = 2 then (if d = 0 then 10 else -3)
    else 0

lemma counterexNetZeroErr2D_pathsOf_zero : counterexNetZeroErr2D.pathsOf 0 = {0, 1} := by
  ext h
  fin_cases h <;> simp [Network.pathsOf_def, counterexNetZeroErr2D]

lemma counterexNetZeroErr2D_pathsOf_one : counterexNetZeroErr2D.pathsOf 1 = {2, 3} := by
  ext h
  fin_cases h <;> simp [Network.pathsOf_def, counterexNetZeroErr2D]

theorem counterexNetZeroErr2D_pathsOf_card (w : Fin 2) :
    (counterexNetZeroErr2D.pathsOf w).card = 2 := by
  fin_cases w <;> dsimp
  · rw [counterexNetZeroErr2D_pathsOf_zero]
    decide
  · rw [counterexNetZeroErr2D_pathsOf_one]
    decide

lemma counterexNetZeroErr2D_linkFlow_zero (θ : Fin 2 → ℝ) :
    counterexNetZeroErr2D.linkFlow θ 0 = Real.sigmoid (θ 0 + 3 * θ 1) := by
  rw [singleLink_linkFlow counterexNetZeroErr2D (fun _ _ => rfl),
    show counterexNetZeroErr2D.demand (counterexNetZeroErr2D.od 0) = 1 from rfl, one_mul,
    counterexNetZeroErr2D.pathProb_eq_sigmoid_of_pair θ (by decide : (0 : Fin 4) ≠ 1)
      counterexNetZeroErr2D_pathsOf_zero]
  congr 1
  simp only [ExogenousLUE.pathUtility_def, Fin.sum_univ_two,
    singleLink_pathAttr counterexNetZeroErr2D (fun _ _ => rfl)]
  simp [counterexNetZeroErr2D]
  ring

lemma counterexNetZeroErr2D_linkFlow_two (θ : Fin 2 → ℝ) :
    counterexNetZeroErr2D.linkFlow θ 2 = Real.sigmoid (10 * θ 0 - 3 * θ 1) := by
  rw [singleLink_linkFlow counterexNetZeroErr2D (fun _ _ => rfl),
    show counterexNetZeroErr2D.demand (counterexNetZeroErr2D.od 2) = 1 from rfl, one_mul,
    counterexNetZeroErr2D.pathProb_eq_sigmoid_of_pair θ (by decide : (2 : Fin 4) ≠ 3)
      counterexNetZeroErr2D_pathsOf_one]
  congr 1
  simp only [ExogenousLUE.pathUtility_def, Fin.sum_univ_two,
    singleLink_pathAttr counterexNetZeroErr2D (fun _ _ => rfl)]
  simp [counterexNetZeroErr2D]
  ring

lemma counterexNetZeroErr2D_lueObjective_eq (θ : Fin 2 → ℝ) :
    counterexNetZeroErr2D.lueObjective θ =
      (Real.sigmoid (θ 0 + 3 * θ 1) - Real.sigmoid 3) ^ 2 +
        (Real.sigmoid (10 * θ 0 - 3 * θ 1) - Real.sigmoid (-3)) ^ 2 := by
  rw [ExogenousLUE.lueObjective_def]
  have hobs : counterexNetZeroErr2D.obsLinks = {0, 2} := rfl
  rw [hobs, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    counterexNetZeroErr2D_linkFlow_zero, counterexNetZeroErr2D_linkFlow_two]
  simp [counterexNetZeroErr2D]

theorem counterexNetZeroErr2D_zero_error :
    ∃ θStar : Fin 2 → ℝ,
      (∀ a ∈ counterexNetZeroErr2D.obsLinks,
        counterexNetZeroErr2D.linkFlow θStar a = counterexNetZeroErr2D.obsCount a) ∧
      counterexNetZeroErr2D.lueObjective θStar = 0 := by
  refine ⟨![0, 1], fun a ha => ?_, ?_⟩
  · have ha' : a = 0 ∨ a = 2 := by simpa [counterexNetZeroErr2D] using ha
    rcases ha' with rfl | rfl
    · rw [counterexNetZeroErr2D_linkFlow_zero]; norm_num [counterexNetZeroErr2D]
    · rw [counterexNetZeroErr2D_linkFlow_two]; norm_num [counterexNetZeroErr2D]
  · rw [counterexNetZeroErr2D_lueObjective_eq]; norm_num

theorem counterexNetZeroErr2D_obsLinkFlow_strictMono :
    ∀ a ∈ counterexNetZeroErr2D.obsLinks,
      CoordinateWiseStrictMono (fun θ => counterexNetZeroErr2D.linkFlow θ a) := by
  intro a ha
  rw [coordinateWiseStrictMono_iff]
  intro θ d
  have ha' : a = 0 ∨ a = 2 := by simpa [counterexNetZeroErr2D] using ha
  rcases ha' with rfl | rfl <;> fin_cases d <;> dsimp
  · rw [show coordSlice (fun θ' => counterexNetZeroErr2D.linkFlow θ' 0) θ 0 =
        fun t : ℝ => Real.sigmoid (1 * t + 3 * θ 1) from by
          funext t
          simp only [coordSlice_apply, counterexNetZeroErr2D_linkFlow_zero, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          exact congrArg Real.sigmoid (by ring)]
    exact sigmoid_strictMono_linear one_ne_zero
  · rw [show coordSlice (fun θ' => counterexNetZeroErr2D.linkFlow θ' 0) θ 1 =
        fun t : ℝ => Real.sigmoid (3 * t + θ 0) from by
          funext t
          simp only [coordSlice_apply, counterexNetZeroErr2D_linkFlow_zero, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          exact congrArg Real.sigmoid (by ring)]
    exact sigmoid_strictMono_linear (by norm_num)
  · rw [show coordSlice (fun θ' => counterexNetZeroErr2D.linkFlow θ' 2) θ 0 =
        fun t : ℝ => Real.sigmoid (10 * t + (-3 * θ 1)) from by
          funext t
          simp only [coordSlice_apply, counterexNetZeroErr2D_linkFlow_two, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          exact congrArg Real.sigmoid (by ring)]
    exact sigmoid_strictMono_linear (by norm_num)
  · rw [show coordSlice (fun θ' => counterexNetZeroErr2D.linkFlow θ' 2) θ 1 =
        fun t : ℝ => Real.sigmoid ((-3) * t + 10 * θ 0) from by
          funext t
          simp only [coordSlice_apply, counterexNetZeroErr2D_linkFlow_two, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          exact congrArg Real.sigmoid (by ring)]
    exact sigmoid_strictMono_linear (by norm_num)

theorem counterexNetZeroErr2D_obsLinkFlow_monotone :
    ∀ a ∈ counterexNetZeroErr2D.obsLinks,
      CoordinateWiseMonotone (fun θ => counterexNetZeroErr2D.linkFlow θ a) :=
  fun a ha => (counterexNetZeroErr2D_obsLinkFlow_strictMono a ha).coordinateWiseMonotone

theorem counterexNetZeroErr2D_not_coordinateWisePseudoconvex :
    ¬ CoordinateWisePseudoconvex counterexNetZeroErr2D.lueObjective := by
  intro hpc
  have hslice : coordSlice counterexNetZeroErr2D.lueObjective 0 0 =
      fun t : ℝ => (Real.sigmoid t - Real.sigmoid 3) ^ 2 +
        (Real.sigmoid (10 * t) - Real.sigmoid (-3)) ^ 2 := by
    funext t
    simp [coordSlice_apply, counterexNetZeroErr2D_lueObjective_eq]
  have h3 : (9 / 10 : ℝ) ≤ Real.sigmoid 3 := sigmoid_three_gt.le
  have h3lt : Real.sigmoid 3 < 1 := Real.sigmoid_lt_one 3
  have hn3_pos : 0 < Real.sigmoid (-3) := Real.sigmoid_pos (-3)
  have hn3_le : Real.sigmoid (-3) ≤ 1 / 10 := by
    rw [Real.sigmoid_neg]
    linarith
  have hnot := not_pseudoconvexOn_two_sigmoid_sq h3 h3lt hn3_pos hn3_le
  rw [← hslice] at hnot
  exact hnot (coordinateWisePseudoconvex_iff_pseudoconvexOn.mp hpc 0 0)

/-- Formal refutation of `prop:pseudoconvexity-uncongested-network` even when there exists a zero
measurement-error parameter `θStar` satisfying `x_a(θStar) = x̄_a` for all observed links `a`. -/
theorem refute_prop_pseudoconvexity_zero_error :
    ¬ (∀ (M : ExogenousLUE (Fin 4) (Fin 2) (Fin 4) (Fin 2)),
        (∀ w, (M.pathsOf w).card = 2) →
        (∀ a ∈ M.obsLinks, CoordinateWiseStrictMono (fun θ => M.linkFlow θ a)) →
        (∃ θStar, ∀ a ∈ M.obsLinks, M.linkFlow θStar a = M.obsCount a) →
        CoordinateWisePseudoconvex M.lueObjective) := by
  intro h
  obtain ⟨θStar, hzero, _⟩ := counterexNetZeroErr2D_zero_error
  exact counterexNetZeroErr2D_not_coordinateWisePseudoconvex
    (h counterexNetZeroErr2D counterexNetZeroErr2D_pathsOf_card
      counterexNetZeroErr2D_obsLinkFlow_strictMono ⟨θStar, hzero⟩)

end Counterexample2_ZeroError2D

section Counterexample3_2D3Link

/-- 2D counterexample network with 3 O-D pairs, 8 disjoint links/paths, 2 attributes
(`D = Fin 2`), demands `(10, 1, 1)`, observed links `{3, 5, 7}`, and observed counts
`x̄₃ = 7/10`, `x̄₅ = 9/10`, `x̄₇ = 9/10`. -/
noncomputable def counterexNet2D3Link : ExogenousLUE (Fin 8) (Fin 3) (Fin 8) (Fin 2) where
  od h := if h.val < 4 then 0 else if h.val < 6 then 1 else 2
  paths_nonempty w := by
    fin_cases w
    · exact ⟨0, by simp⟩
    · exact ⟨4, by simp⟩
    · exact ⟨6, by simp⟩
  inPath a h := a == h
  obsLinks := {3, 5, 7}
  demand w := if w = 0 then 10 else 1
  demand_pos w := by
    fin_cases w <;> norm_num
  obsCount a :=
    if a = 3 then (7 / 10 : ℝ) else if a = 5 then (9 / 10 : ℝ) else if a = 7 then (9 / 10 : ℝ)
    else 0
  obsCount_nonneg a ha := by
    fin_cases a <;> simp at ha
    all_goals norm_num
  linkAttr a d :=
    if d = 0 then (if a = 1 ∨ a = 3 ∨ a = 5 then 1 else 0)
    else (if a = 2 ∨ a = 3 ∨ a = 7 then 1 else 0)

lemma counterexNet2D3Link_pathsOf_zero : counterexNet2D3Link.pathsOf 0 = {0, 1, 2, 3} := by
  ext h; fin_cases h <;> simp [Network.pathsOf_def, counterexNet2D3Link]

lemma counterexNet2D3Link_pathsOf_one : counterexNet2D3Link.pathsOf 1 = {4, 5} := by
  ext h; fin_cases h <;> simp [Network.pathsOf_def, counterexNet2D3Link]

lemma counterexNet2D3Link_pathsOf_two : counterexNet2D3Link.pathsOf 2 = {6, 7} := by
  ext h; fin_cases h <;> simp [Network.pathsOf_def, counterexNet2D3Link]

private lemma counterexNet2D3Link_pathUtility (θ : Fin 2 → ℝ) (h : Fin 8) :
    counterexNet2D3Link.pathUtility θ h =
      θ 0 * counterexNet2D3Link.linkAttr h 0 + θ 1 * counterexNet2D3Link.linkAttr h 1 := by
  rw [ExogenousLUE.pathUtility_def, Fin.sum_univ_two,
    singleLink_pathAttr counterexNet2D3Link (fun _ _ => rfl),
    singleLink_pathAttr counterexNet2D3Link (fun _ _ => rfl)]

lemma counterexNet2D3Link_pathProb_three (θ : Fin 2 → ℝ) :
    counterexNet2D3Link.pathProb θ 3 = Real.sigmoid (θ 0) * Real.sigmoid (θ 1) := by
  rw [ExogenousLUE.pathProb_eq_div, show counterexNet2D3Link.od 3 = 0 from rfl,
    counterexNet2D3Link_pathsOf_zero, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [counterexNet2D3Link_pathUtility]
  simp only [Fin.isValue, counterexNet2D3Link, ↓reduceIte, Fin.reduceEq, or_false, or_true,
    mul_one, one_ne_zero, zero_ne_one, or_self, mul_zero, add_zero, Real.exp_zero, zero_add]
  rw [Real.exp_add, sigmoid_eq_exp_div, sigmoid_eq_exp_div]
  have h1 : 1 + Real.exp (θ 0) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (θ 1) ≠ 0 := by positivity
  field_simp; ring

lemma counterexNet2D3Link_linkFlow_three (θ : Fin 2 → ℝ) :
    counterexNet2D3Link.linkFlow θ 3 = 10 * Real.sigmoid (θ 0) * Real.sigmoid (θ 1) := by
  rw [singleLink_linkFlow counterexNet2D3Link (fun _ _ => rfl),
    show counterexNet2D3Link.demand (counterexNet2D3Link.od 3) = 10 by simp [counterexNet2D3Link],
    counterexNet2D3Link_pathProb_three]
  ring

lemma counterexNet2D3Link_linkFlow_five (θ : Fin 2 → ℝ) :
    counterexNet2D3Link.linkFlow θ 5 = Real.sigmoid (θ 0) := by
  have hpair' : counterexNet2D3Link.pathsOf (counterexNet2D3Link.od 5) = {5, 4} := by
    rw [show counterexNet2D3Link.od 5 = 1 from rfl, counterexNet2D3Link_pathsOf_one,
      Finset.pair_comm]
  rw [singleLink_linkFlow counterexNet2D3Link (fun _ _ => rfl),
    show counterexNet2D3Link.demand (counterexNet2D3Link.od 5) = 1 by simp [counterexNet2D3Link],
    one_mul,
    counterexNet2D3Link.pathProb_eq_sigmoid_of_pair θ (by decide : (5 : Fin 8) ≠ 4) hpair']
  congr 1
  rw [counterexNet2D3Link_pathUtility, counterexNet2D3Link_pathUtility]
  simp [counterexNet2D3Link]

lemma counterexNet2D3Link_linkFlow_seven (θ : Fin 2 → ℝ) :
    counterexNet2D3Link.linkFlow θ 7 = Real.sigmoid (θ 1) := by
  have hpair' : counterexNet2D3Link.pathsOf (counterexNet2D3Link.od 7) = {7, 6} := by
    rw [show counterexNet2D3Link.od 7 = 2 from rfl, counterexNet2D3Link_pathsOf_two,
      Finset.pair_comm]
  rw [singleLink_linkFlow counterexNet2D3Link (fun _ _ => rfl),
    show counterexNet2D3Link.demand (counterexNet2D3Link.od 7) = 1 by simp [counterexNet2D3Link],
    one_mul,
    counterexNet2D3Link.pathProb_eq_sigmoid_of_pair θ (by decide : (7 : Fin 8) ≠ 6) hpair']
  congr 1
  rw [counterexNet2D3Link_pathUtility, counterexNet2D3Link_pathUtility]
  simp [counterexNet2D3Link]

private noncomputable def q3 (u v : ℝ) : ℝ :=
  100 * (u * v - 7 / 100) ^ 2 + (u - 9 / 10) ^ 2 + (v - 9 / 10) ^ 2

lemma counterexNet2D3Link_lueObjective_eq (θ : Fin 2 → ℝ) :
    counterexNet2D3Link.lueObjective θ =
      100 * (Real.sigmoid (θ 0) * Real.sigmoid (θ 1) - 7 / 100) ^ 2 +
        (Real.sigmoid (θ 0) - 9 / 10) ^ 2 + (Real.sigmoid (θ 1) - 9 / 10) ^ 2 := by
  rw [ExogenousLUE.lueObjective_def]
  have hobs : counterexNet2D3Link.obsLinks = {3, 5, 7} := rfl
  rw [hobs, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    counterexNet2D3Link_linkFlow_three, counterexNet2D3Link_linkFlow_five,
    counterexNet2D3Link_linkFlow_seven]
  simp [counterexNet2D3Link]
  ring

private lemma counterexNet2D3Link_lueObjective_q3 (θ : Fin 2 → ℝ) :
    counterexNet2D3Link.lueObjective θ = q3 (Real.sigmoid (θ 0)) (Real.sigmoid (θ 1)) := by
  rw [counterexNet2D3Link_lueObjective_eq, q3]

theorem counterexNet2D3Link_coordinateWisePseudoconvex :
    CoordinateWisePseudoconvex counterexNet2D3Link.lueObjective := by
  rw [coordinateWisePseudoconvex_iff_pseudoconvexOn]
  intro θ d
  have hsig_pos : ∀ x : ℝ, 0 < deriv Real.sigmoid x := fun x => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))
  fin_cases d <;> dsimp
  · set v : ℝ := Real.sigmoid (θ 1)
    have hslice : coordSlice counterexNet2D3Link.lueObjective θ 0 =
        (fun u : ℝ => (100 * v ^ 2 + 1) * u ^ 2 + (-14 * v - 9 / 5) * u +
          (49 / 100 + 81 / 100 + (v - 9 / 10) ^ 2)) ∘ Real.sigmoid := by
      funext t
      simp only [coordSlice_apply, Function.comp_apply, counterexNet2D3Link_lueObjective_eq,
        Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      dsimp [v]; ring
    rw [hslice]
    exact pseudoconvexOn_comp_strictMono_deriv_pos
      (pseudoconvexOn_quadratic_real (by positivity)) differentiable_sigmoid hsig_pos
  · set u : ℝ := Real.sigmoid (θ 0)
    have hslice : coordSlice counterexNet2D3Link.lueObjective θ 1 =
        (fun v : ℝ => (100 * u ^ 2 + 1) * v ^ 2 + (-14 * u - 9 / 5) * v +
          (49 / 100 + 81 / 100 + (u - 9 / 10) ^ 2)) ∘ Real.sigmoid := by
      funext t
      simp only [coordSlice_apply, Function.comp_apply, counterexNet2D3Link_lueObjective_eq,
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      dsimp [u]; ring
    rw [hslice]
    exact pseudoconvexOn_comp_strictMono_deriv_pos
      (pseudoconvexOn_quadratic_real (by positivity)) differentiable_sigmoid hsig_pos

theorem counterexNet2D3Link_obsLinkFlow_monotone :
    ∀ a ∈ counterexNet2D3Link.obsLinks,
      CoordinateWiseMonotone (fun θ => counterexNet2D3Link.linkFlow θ a) := by
  intro a ha
  rw [coordinateWiseMonotone_iff]
  intro θ d
  have ha' : a = 3 ∨ a = 5 ∨ a = 7 := by simpa [counterexNet2D3Link] using ha
  rcases ha' with rfl | rfl | rfl <;> fin_cases d <;> dsimp
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNet2D3Link_linkFlow_three, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    gcongr; exact Real.sigmoid_nonneg _
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNet2D3Link_linkFlow_three, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    gcongr; exact mul_nonneg (by norm_num) (Real.sigmoid_nonneg _)
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNet2D3Link_linkFlow_five, Function.update_self]
    exact Real.sigmoid_monotone ht
  · left; intro t₁ t₂ _
    simp only [coordSlice_apply, counterexNet2D3Link_linkFlow_five,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), le_rfl]
  · left; intro t₁ t₂ _
    simp only [coordSlice_apply, counterexNet2D3Link_linkFlow_seven,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), le_rfl]
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNet2D3Link_linkFlow_seven, Function.update_self]
    exact Real.sigmoid_monotone ht

theorem counterexNet2D3Link_obsCount_in_range :
    ∀ a ∈ counterexNet2D3Link.obsLinks,
      counterexNet2D3Link.obsCount a ∈ Set.range (fun θ => counterexNet2D3Link.linkFlow θ a) := by
  intro a ha
  have ha' : a = 3 ∨ a = 5 ∨ a = 7 := by simpa [counterexNet2D3Link] using ha
  rcases ha' with rfl | rfl | rfl
  · refine ⟨![Real.log (7 / 43), 0], ?_⟩
    dsimp only
    rw [counterexNet2D3Link_linkFlow_three]
    have hs0 : Real.sigmoid (Real.log (7 / 43)) = 7 / 50 :=
      sigmoid_log_div 7 43 50 (by norm_num) (by norm_num) (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hs0, Real.sigmoid_zero]
    norm_num [counterexNet2D3Link]
  · refine ⟨![Real.log 9, 0], ?_⟩
    dsimp only
    rw [counterexNet2D3Link_linkFlow_five]
    simpa [counterexNet2D3Link] using sigmoid_log_nine
  · refine ⟨![0, Real.log 9], ?_⟩
    dsimp only
    rw [counterexNet2D3Link_linkFlow_seven]
    simpa [counterexNet2D3Link] using sigmoid_log_nine

private lemma q3_eval_anchor : q3 (9 / 10) (8 / 100) = 6728 / 10000 := by
  rw [q3]; norm_num

private lemma counterexNet2D3Link_anchor_val :
    counterexNet2D3Link.lueObjective ![Real.log 9, Real.log (8 / 92)] = 6728 / 10000 := by
  have hs8 : Real.sigmoid (Real.log (8 / 92)) = 8 / 100 :=
    sigmoid_log_div 8 92 100 (by norm_num) (by norm_num) (by norm_num)
  rw [counterexNet2D3Link_lueObjective_q3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sigmoid_log_nine, hs8]
  exact q3_eval_anchor

private lemma q3_boundary_bounds {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hle : q3 u v ≤ 6728 / 10000) :
    u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [q3] at hle
    nlinarith [sq_nonneg (v - 9 / 10)]
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [q3] at hle
    nlinarith [sq_nonneg (u - 9 / 10)]
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [q3] at hle
    have hid : 101 * (100 * (1 * v - 7 / 100) ^ 2 + (1 - 9 / 10) ^ 2 + (v - 9 / 10) ^ 2) =
        (101 * v - 79 / 10) ^ 2 + 699 / 10 := by ring
    nlinarith [sq_nonneg (101 * v - 79 / 10)]
  have hv1 : v ≠ 1 := by
    rintro rfl
    rw [q3] at hle
    have hid : 101 * (100 * (u * 1 - 7 / 100) ^ 2 + (u - 9 / 10) ^ 2 + (1 - 9 / 10) ^ 2) =
        (101 * u - 79 / 10) ^ 2 + 699 / 10 := by ring
    nlinarith [sq_nonneg (101 * u - 79 / 10)]
  exact ⟨⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩,
    ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩⟩

theorem counterexNet2D3Link_exists_global_min :
    ∃ θStar : Fin 2 → ℝ, IsMinOn counterexNet2D3Link.lueObjective Set.univ θStar := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty :=
    ⟨((0 : ℝ), (0 : ℝ)), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ => q3 p.1 p.2) := by
    unfold q3
    fun_prop
  obtain ⟨⟨uStar, vStar⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hanc : ((9 / 10 : ℝ), (8 / 100 : ℝ)) ∈ S :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hle : q3 uStar vStar ≤ 6728 / 10000 := by
    calc q3 uStar vStar ≤ q3 (9 / 10) (8 / 100) := hmin hanc
      _ = 6728 / 10000 := q3_eval_anchor
  obtain ⟨hu, hv⟩ := q3_boundary_bounds hmem.1 hmem.2 hle
  rw [← Real.range_sigmoid] at hu hv
  rcases hu with ⟨t0, ht0⟩
  rcases hv with ⟨t1, ht1⟩
  refine ⟨![t0, t1], fun θ _ => ?_⟩
  change counterexNet2D3Link.lueObjective ![t0, t1] ≤ counterexNet2D3Link.lueObjective θ
  rw [counterexNet2D3Link_lueObjective_q3, counterexNet2D3Link_lueObjective_q3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ht0, ht1]
  have hmemθ : (Real.sigmoid (θ 0), Real.sigmoid (θ 1)) ∈ S :=
    ⟨⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩,
      ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩⟩
  exact hmin hmemθ

private lemma deriv_q3_sigmoid_slice (c x : ℝ) :
    deriv (fun t : ℝ => 100 * (Real.sigmoid t * c - 7 / 100) ^ 2 +
      (Real.sigmoid t - 9 / 10) ^ 2 + (c - 9 / 10) ^ 2) x =
      (200 * (Real.sigmoid x * c - 7 / 100) * c + 2 * (Real.sigmoid x - 9 / 10)) *
        (Real.sigmoid x * (1 - Real.sigmoid x)) := by
  have hd1 : HasDerivAt (fun t : ℝ => 100 * (Real.sigmoid t * c - 7 / 100) ^ 2)
      (200 * (Real.sigmoid x * c - 7 / 100) * c * (Real.sigmoid x * (1 - Real.sigmoid x))) x := by
    have hlin : HasDerivAt (fun t : ℝ => Real.sigmoid t * c - 7 / 100)
        (Real.sigmoid x * (1 - Real.sigmoid x) * c) x :=
      ((Real.hasDerivAt_sigmoid x).mul_const c).sub_const _
    refine ((hlin.pow 2).const_mul 100).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun t : ℝ => (Real.sigmoid t - 9 / 10) ^ 2)
      (2 * (Real.sigmoid x - 9 / 10) * (Real.sigmoid x * (1 - Real.sigmoid x))) x := by
    refine (((Real.hasDerivAt_sigmoid x).sub_const (9 / 10 : ℝ)).pow 2).congr_deriv ?_
    ring
  rw [((hd1.fun_add hd2).add_const ((c - 9 / 10) ^ 2)).deriv]
  ring

private lemma counterexNet2D3Link_partialDeriv_zero (θ : Fin 2 → ℝ) :
    partialDeriv counterexNet2D3Link.lueObjective θ 0 =
      (200 * (Real.sigmoid (θ 0) * Real.sigmoid (θ 1) - 7 / 100) * Real.sigmoid (θ 1) +
        2 * (Real.sigmoid (θ 0) - 9 / 10)) *
        (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0))) := by
  rw [partialDeriv_def, show coordSlice counterexNet2D3Link.lueObjective θ 0 =
      fun t : ℝ => 100 * (Real.sigmoid t * Real.sigmoid (θ 1) - 7 / 100) ^ 2 +
        (Real.sigmoid t - 9 / 10) ^ 2 + (Real.sigmoid (θ 1) - 9 / 10) ^ 2 from by
      funext t; simp [coordSlice_apply, counterexNet2D3Link_lueObjective_eq]]
  exact deriv_q3_sigmoid_slice (Real.sigmoid (θ 1)) (θ 0)

private lemma counterexNet2D3Link_partialDeriv_one (θ : Fin 2 → ℝ) :
    partialDeriv counterexNet2D3Link.lueObjective θ 1 =
      (200 * (Real.sigmoid (θ 0) * Real.sigmoid (θ 1) - 7 / 100) * Real.sigmoid (θ 0) +
        2 * (Real.sigmoid (θ 1) - 9 / 10)) *
        (Real.sigmoid (θ 1) * (1 - Real.sigmoid (θ 1))) := by
  rw [partialDeriv_def, show coordSlice counterexNet2D3Link.lueObjective θ 1 =
      fun t : ℝ => 100 * (Real.sigmoid t * Real.sigmoid (θ 0) - 7 / 100) ^ 2 +
        (Real.sigmoid t - 9 / 10) ^ 2 + (Real.sigmoid (θ 0) - 9 / 10) ^ 2 from by
      funext t; simp [coordSlice_apply, counterexNet2D3Link_lueObjective_eq]; ring]
  rw [deriv_q3_sigmoid_slice (Real.sigmoid (θ 0)) (θ 1)]
  ring

theorem counterexNet2D3Link_stationary_not_global_min :
    ∃ θ0 : Fin 2 → ℝ,
      fderiv ℝ counterexNet2D3Link.lueObjective θ0 = 0 ∧
      ¬ IsMinOn counterexNet2D3Link.lueObjective Set.univ θ0 := by
  let θ0 : Fin 2 → ℝ := ![Real.log (3 / 7), Real.log (3 / 7)]
  have hs : Real.sigmoid (Real.log (3 / 7)) = 3 / 10 :=
    sigmoid_log_div 3 7 10 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨θ0, ?_, ?_⟩
  · rw [fderiv_eq_zero_iff_forall_partialDeriv_eq_zero
      (counterexNet2D3Link.differentiable_lueObjective θ0)]
    intro d
    fin_cases d <;> dsimp
    · rw [counterexNet2D3Link_partialDeriv_zero]
      simp [θ0, hs]
      norm_num
    · rw [counterexNet2D3Link_partialDeriv_one]
      simp [θ0, hs]
      norm_num
  · intro hmin
    let θ1 : Fin 2 → ℝ := ![Real.log 9, Real.log (8 / 92)]
    have hle : counterexNet2D3Link.lueObjective θ0 ≤ counterexNet2D3Link.lueObjective θ1 :=
      hmin (Set.mem_univ θ1)
    rw [counterexNet2D3Link_anchor_val, counterexNet2D3Link_lueObjective_q3] at hle
    simp only [θ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs] at hle
    rw [q3] at hle
    norm_num at hle

/-- Formal refutation of `prop:global-optimality-pseudo-convexity-uncongested-network`:
a stationary point of a coordinate-wise pseudo-convex LUE objective with monotone link flows and
counts in range need not be a global minimum. -/
theorem refute_prop_global_optimality_coordinate_wise_pseudoconvex :
    ¬ (∀ (M : ExogenousLUE (Fin 8) (Fin 3) (Fin 8) (Fin 2)),
        CoordinateWisePseudoconvex M.lueObjective →
        (∀ a ∈ M.obsLinks, CoordinateWiseMonotone (fun θ => M.linkFlow θ a)) →
        (∀ a ∈ M.obsLinks, M.obsCount a ∈ Set.range (fun θ => M.linkFlow θ a)) →
        ∀ θ0 : Fin 2 → ℝ, fderiv ℝ M.lueObjective θ0 = 0 →
          IsMinOn M.lueObjective Set.univ θ0) := by
  intro h
  obtain ⟨θ0, hf0, hnotmin⟩ := counterexNet2D3Link_stationary_not_global_min
  exact hnotmin (h counterexNet2D3Link counterexNet2D3Link_coordinateWisePseudoconvex
    counterexNet2D3Link_obsLinkFlow_monotone counterexNet2D3Link_obsCount_in_range θ0 hf0)

theorem counterexNet2D3Link_two_distinct_global_mins :
    ∃ θ₁ θ₂ : Fin 2 → ℝ, θ₁ ≠ θ₂ ∧
      IsMinOn counterexNet2D3Link.lueObjective Set.univ θ₁ ∧
      IsMinOn counterexNet2D3Link.lueObjective Set.univ θ₂ := by
  obtain ⟨θStar, hmin⟩ := counterexNet2D3Link_exists_global_min
  let θSwap : Fin 2 → ℝ := ![θStar 1, θStar 0]
  have hval_lt : counterexNet2D3Link.lueObjective θStar < 76 / 100 := by
    let θ1 : Fin 2 → ℝ := ![Real.log 9, Real.log (8 / 92)]
    have hle : counterexNet2D3Link.lueObjective θStar ≤ counterexNet2D3Link.lueObjective θ1 :=
      hmin (Set.mem_univ θ1)
    rw [counterexNet2D3Link_anchor_val] at hle
    linarith
  have hdiag_ge : ∀ u : ℝ, 76 / 100 ≤ q3 u u := by
    intro u
    rw [q3]
    have hid : 100 * (u * u - 7 / 100) ^ 2 + (u - 9 / 10) ^ 2 + (u - 9 / 10) ^ 2 - 76 / 100 =
        (u - 3 / 10) ^ 2 * ((10 * u + 3) ^ 2 + 6) := by ring
    nlinarith [sq_nonneg (u - 3 / 10), sq_nonneg (10 * u + 3)]
  have hne_coord : θStar 0 ≠ θStar 1 := by
    intro heq
    have hle := hdiag_ge (Real.sigmoid (θStar 0))
    have hq_eq : counterexNet2D3Link.lueObjective θStar =
        q3 (Real.sigmoid (θStar 0)) (Real.sigmoid (θStar 0)) := by
      rw [counterexNet2D3Link_lueObjective_q3, heq]
    linarith
  have hne : θStar ≠ θSwap := fun h => hne_coord (congrFun h 0)
  have hmin_swap : IsMinOn counterexNet2D3Link.lueObjective Set.univ θSwap := by
    intro θ _
    have hsymm :
        counterexNet2D3Link.lueObjective θSwap = counterexNet2D3Link.lueObjective θStar := by
      rw [counterexNet2D3Link_lueObjective_q3, counterexNet2D3Link_lueObjective_q3, q3, q3]
      simp only [θSwap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hsymm]
    exact hmin (Set.mem_univ θ)
  exact ⟨θStar, θSwap, hne, hmin, hmin_swap⟩

/-- Formal refutation of `prop:uniqueness-uncongested-network`: a coordinate-wise pseudo-convex
LUE objective with monotone link flows, counts in range, and a global minimum need not have a
unique global minimum. -/
theorem refute_prop_uniqueness_coordinate_wise_pseudoconvex :
    ¬ (∀ (M : ExogenousLUE (Fin 8) (Fin 3) (Fin 8) (Fin 2)),
        CoordinateWisePseudoconvex M.lueObjective →
        (∀ a ∈ M.obsLinks, CoordinateWiseMonotone (fun θ => M.linkFlow θ a)) →
        (∀ a ∈ M.obsLinks, M.obsCount a ∈ Set.range (fun θ => M.linkFlow θ a)) →
        (∃ θStar, IsMinOn M.lueObjective Set.univ θStar) →
        ∀ θ₁ θ₂ : Fin 2 → ℝ, IsMinOn M.lueObjective Set.univ θ₁ →
          IsMinOn M.lueObjective Set.univ θ₂ → θ₁ = θ₂) := by
  intro h
  obtain ⟨θ₁, θ₂, hne, h1, h2⟩ := counterexNet2D3Link_two_distinct_global_mins
  exact hne (h counterexNet2D3Link counterexNet2D3Link_coordinateWisePseudoconvex
    counterexNet2D3Link_obsLinkFlow_monotone counterexNet2D3Link_obsCount_in_range
    counterexNet2D3Link_exists_global_min θ₁ θ₂ h1 h2)

theorem counterexNet2D3Link_gradient_wrong_direction :
    ∃ θBar : Fin 2 → ℝ,
      ¬ IsMinOn counterexNet2D3Link.lueObjective Set.univ θBar ∧
      ∀ θStar : Fin 2 → ℝ, IsMinOn counterexNet2D3Link.lueObjective Set.univ θStar →
        0 < fderiv ℝ counterexNet2D3Link.lueObjective θBar (θStar - θBar) ∧
        ∃ d : Fin 2, 0 < partialDeriv counterexNet2D3Link.lueObjective θBar d *
          (θStar d - θBar d) := by
  let θBar : Fin 2 → ℝ := ![Real.log (31 / 69), Real.log (31 / 69)]
  have hs31 : Real.sigmoid (Real.log (31 / 69)) = 31 / 100 :=
    sigmoid_log_div 31 69 100 (by norm_num) (by norm_num) (by norm_num)
  have hpd0 : partialDeriv counterexNet2D3Link.lueObjective θBar 0 =
      (4382 / 10000 : ℝ) * (2139 / 10000) := by
    rw [counterexNet2D3Link_partialDeriv_zero]
    simp only [θBar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs31]
    norm_num
  have hpd1 : partialDeriv counterexNet2D3Link.lueObjective θBar 1 =
      (4382 / 10000 : ℝ) * (2139 / 10000) := by
    rw [counterexNet2D3Link_partialDeriv_one]
    simp only [θBar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs31]
    norm_num
  have hc_pos : 0 < (4382 / 10000 : ℝ) * (2139 / 10000) := by norm_num
  refine ⟨θBar, ?_, ?_⟩
  · intro hmin
    let θ1 : Fin 2 → ℝ := ![Real.log 9, Real.log (8 / 92)]
    have hle : counterexNet2D3Link.lueObjective θBar ≤ counterexNet2D3Link.lueObjective θ1 :=
      hmin (Set.mem_univ θ1)
    rw [counterexNet2D3Link_anchor_val, counterexNet2D3Link_lueObjective_q3] at hle
    simp only [θBar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hs31] at hle
    rw [q3] at hle
    norm_num at hle
  · intro θStar hmin
    let θ1 : Fin 2 → ℝ := ![Real.log 9, Real.log (8 / 92)]
    have hle : counterexNet2D3Link.lueObjective θStar ≤ 6728 / 10000 := by
      calc counterexNet2D3Link.lueObjective θStar
          ≤ counterexNet2D3Link.lueObjective θ1 := hmin (Set.mem_univ θ1)
        _ = 6728 / 10000 := counterexNet2D3Link_anchor_val
    set u : ℝ := Real.sigmoid (θStar 0)
    set v : ℝ := Real.sigmoid (θStar 1)
    have hq_le : q3 u v ≤ 6728 / 10000 := by
      rwa [← counterexNet2D3Link_lueObjective_q3]
    have hid : q3 u v = 100 * (u * v - 8 / 100) ^ 2 + (u + v - 9 / 10) ^ 2 + 66 / 100 := by
      rw [q3]; ring
    rw [hid] at hq_le
    have hp_sq : (u * v - 8 / 100) ^ 2 ≤ 128 / 1000000 := by
      nlinarith [sq_nonneg (u + v - 9 / 10)]
    have hs_sq : (u + v - 9 / 10) ^ 2 ≤ 128 / 10000 := by
      nlinarith [sq_nonneg (u * v - 8 / 100)]
    have hp_gt : 68 / 1000 < u * v := by nlinarith
    have hp_lt : u * v < 92 / 1000 := by nlinarith
    have hs_gt : 78 / 100 < u + v := by nlinarith
    have hprod_lt : (1 - u) * (1 - v) < 312 / 1000 := by nlinarith
    have hineq : (31 / 69 : ℝ) ^ 2 * ((1 - u) * (1 - v)) < u * v := by nlinarith
    have h1mu : 0 < 1 - u := sub_pos.mpr (Real.sigmoid_lt_one _)
    have h1mv : 0 < 1 - v := sub_pos.mpr (Real.sigmoid_lt_one _)
    have hden_pos : 0 < (1 - u) * (1 - v) := mul_pos h1mu h1mv
    have hdiv_lt : (31 / 69 : ℝ) ^ 2 < (u / (1 - u)) * (v / (1 - v)) := by
      rw [div_mul_div_comm, lt_div_iff₀ hden_pos]
      exact hineq
    have hexp_lt : (31 / 69 : ℝ) ^ 2 < Real.exp (θStar 0 + θStar 1) := by
      rw [Real.exp_add, ← sigmoid_div_one_sub (θStar 0), ← sigmoid_div_one_sub (θStar 1)]
      exact hdiv_lt
    have hlog_lt : 2 * Real.log (31 / 69) < θStar 0 + θStar 1 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (31 / 69) ^ 2) hexp_lt
      rwa [Real.log_pow, Nat.cast_ofNat, Real.log_exp] at h
    have hsum_pos : 0 < (θStar 0 - θBar 0) + (θStar 1 - θBar 1) := by
      simp only [θBar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    refine ⟨?_, ?_⟩
    · rw [fderiv_apply_eq_sum_partialDeriv
        (counterexNet2D3Link.differentiable_lueObjective θBar), Fin.sum_univ_two, hpd0, hpd1]
      simp only [Pi.sub_apply]
      nlinarith
    · by_cases h0 : 0 < θStar 0 - θBar 0
      · exact ⟨0, by rw [hpd0]; exact mul_pos hc_pos h0⟩
      · have h1 : 0 < θStar 1 - θBar 1 := by linarith
        exact ⟨1, by rw [hpd1]; exact mul_pos hc_pos h1⟩

/-- Formal refutation of `prop:gradients-direction-small-uncongested-network`: even when a
coordinate-wise pseudo-convex LUE objective has monotone link flows, counts in range, and a global
minimum, there exist non-optimal points where the negative gradient does not point toward ANY
global minimum (failing both the inner-product and coordinate-wise sign conditions). -/
theorem refute_prop_gradients_direction_coordinate_wise_pseudoconvex :
    ¬ (∀ (M : ExogenousLUE (Fin 8) (Fin 3) (Fin 8) (Fin 2)),
        CoordinateWisePseudoconvex M.lueObjective →
        (∀ a ∈ M.obsLinks, CoordinateWiseMonotone (fun θ => M.linkFlow θ a)) →
        (∀ a ∈ M.obsLinks, M.obsCount a ∈ Set.range (fun θ => M.linkFlow θ a)) →
        (∃ θStar, IsMinOn M.lueObjective Set.univ θStar) →
        ∀ θBar : Fin 2 → ℝ, ¬ IsMinOn M.lueObjective Set.univ θBar →
          ∃ θStar : Fin 2 → ℝ, IsMinOn M.lueObjective Set.univ θStar ∧
            0 ≤ -(fderiv ℝ M.lueObjective θBar (θStar - θBar)) ∧
            ∀ d : Fin 2, partialDeriv M.lueObjective θBar d * (θStar d - θBar d) ≤ 0) := by
  intro h
  obtain ⟨θBar, hnotmin, hbad⟩ := counterexNet2D3Link_gradient_wrong_direction
  obtain ⟨θStar, hmin, hinner, _⟩ := h counterexNet2D3Link
    counterexNet2D3Link_coordinateWisePseudoconvex counterexNet2D3Link_obsLinkFlow_monotone
    counterexNet2D3Link_obsCount_in_range counterexNet2D3Link_exists_global_min θBar hnotmin
  have hpos := (hbad θStar hmin).1
  linarith

end Counterexample3_2D3Link

section Counterexample4_JointPseudoconvex2D

/-- 2D jointly pseudo-convex counterexample network: 1 O-D pair (`Unit`), 2 parallel links/paths,
2 attributes (`D = Fin 2`), demand `q = 1`, link 0 attribute `(1, 1)`, link 1 attribute `(0, 0)`,
observed link `{0}`, and observed count `x̄₀ = 1/2`. -/
noncomputable def counterexNetJointPC2D : ExogenousLUE (Fin 2) Unit (Fin 2) (Fin 2) where
  od _ := ()
  paths_nonempty _ := ⟨0, by simp⟩
  inPath a h := a == h
  obsLinks := {0}
  demand _ := 1
  demand_pos _ := one_pos
  obsCount a := if a = 0 then (1 / 2 : ℝ) else 0
  obsCount_nonneg a ha := by
    fin_cases a <;> simp at ha
    norm_num
  linkAttr a _ := if a = 0 then 1 else 0

lemma counterexNetJointPC2D_pathsOf : counterexNetJointPC2D.pathsOf () = {0, 1} := by
  ext h; fin_cases h <;> simp [Network.pathsOf_def, counterexNetJointPC2D]

lemma counterexNetJointPC2D_linkFlow_zero (θ : Fin 2 → ℝ) :
    counterexNetJointPC2D.linkFlow θ 0 = Real.sigmoid (θ 0 + θ 1) := by
  rw [singleLink_linkFlow counterexNetJointPC2D (fun _ _ => rfl),
    show counterexNetJointPC2D.demand (counterexNetJointPC2D.od 0) = 1 from rfl, one_mul,
    counterexNetJointPC2D.pathProb_eq_sigmoid_of_pair θ (by decide : (0 : Fin 2) ≠ 1)
      counterexNetJointPC2D_pathsOf]
  congr 1
  simp only [ExogenousLUE.pathUtility_def, Fin.sum_univ_two,
    singleLink_pathAttr counterexNetJointPC2D (fun _ _ => rfl)]
  simp [counterexNetJointPC2D]

lemma counterexNetJointPC2D_lueObjective_eq (θ : Fin 2 → ℝ) :
    counterexNetJointPC2D.lueObjective θ = (Real.sigmoid (θ 0 + θ 1) - 1 / 2) ^ 2 := by
  rw [ExogenousLUE.lueObjective_def]
  have hobs : counterexNetJointPC2D.obsLinks = {0} := rfl
  rw [hobs, Finset.sum_singleton, counterexNetJointPC2D_linkFlow_zero]
  simp [counterexNetJointPC2D]

private lemma counterexNetJointPC2D_partialDeriv (θ : Fin 2 → ℝ) (d : Fin 2) :
    partialDeriv counterexNetJointPC2D.lueObjective θ d =
      2 * (Real.sigmoid (θ 0 + θ 1) - 1 / 2) *
        (Real.sigmoid (θ 0 + θ 1) * (1 - Real.sigmoid (θ 0 + θ 1))) := by
  rw [partialDeriv_def]
  have hslice : coordSlice counterexNetJointPC2D.lueObjective θ d =
      fun t : ℝ => (Real.sigmoid (t + θ (1 - d)) - 1 / 2) ^ 2 := by
    funext t
    rw [coordSlice_apply, counterexNetJointPC2D_lueObjective_eq]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp [add_comm]
  rw [hslice]
  have hlin : HasDerivAt (fun t : ℝ => t + θ (1 - d)) 1 (θ d) :=
    (hasDerivAt_id (θ d)).add_const (θ (1 - d))
  have hsig :=
    HasDerivAt.comp (h₂ := Real.sigmoid) (θ d) (Real.hasDerivAt_sigmoid (θ d + θ (1 - d))) hlin
  have hpow := (hsig.sub_const (1 / 2 : ℝ)).pow 2
  rw [show (fun t : ℝ => (Real.sigmoid (t + θ (1 - d)) - 1 / 2) ^ 2) =
      ((fun t => (Real.sigmoid ∘ fun s => s + θ (1 - d)) t - 1 / 2) ^ 2) from rfl, hpow.deriv]
  simp only [Function.comp_apply]
  have hsum : θ d + θ (1 - d) = θ 0 + θ 1 := by
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp [add_comm]
  rw [hsum]
  ring

theorem counterexNetJointPC2D_pseudoconvexOn :
    Optimization.PseudoconvexOn Set.univ counterexNetJointPC2D.lueObjective := by
  rw [Optimization.pseudoconvexOn_def, differentiableOn_univ]
  refine ⟨counterexNetJointPC2D.differentiable_lueObjective, fun x _ y _ hlt => ?_⟩
  rw [counterexNetJointPC2D_lueObjective_eq, counterexNetJointPC2D_lueObjective_eq] at hlt
  set u : ℝ := Real.sigmoid (x 0 + x 1)
  set v : ℝ := Real.sigmoid (y 0 + y 1)
  have hu : 0 < u * (1 - u) :=
    mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  have hprod : 2 * (u - 1 / 2) * (v - u) < 0 := by nlinarith [sq_nonneg (v - u)]
  have hpair : fderiv ℝ counterexNetJointPC2D.lueObjective x (y - x) =
      2 * (u - 1 / 2) * (u * (1 - u)) * ((y 0 + y 1) - (x 0 + x 1)) := by
    rw [fderiv_apply_eq_sum_partialDeriv (counterexNetJointPC2D.differentiable_lueObjective x),
      Fin.sum_univ_two, counterexNetJointPC2D_partialDeriv, counterexNetJointPC2D_partialDeriv]
    simp only [Pi.sub_apply]
    dsimp [u]
    ring
  rw [hpair]
  rcases lt_trichotomy (y 0 + y 1) (x 0 + x 1) with hlt_s | heq_s | hgt_s
  · have hvu : v < u := Real.sigmoid_strictMono hlt_s
    have hcoeff : 0 < 2 * (u - 1 / 2) := by nlinarith
    have hpos : 0 < 2 * (u - 1 / 2) * (u * (1 - u)) := mul_pos hcoeff hu
    nlinarith
  · have : v = u := congrArg Real.sigmoid heq_s
    rw [this] at hlt
    exact absurd hlt (lt_irrefl _)
  · have huv : u < v := Real.sigmoid_strictMono hgt_s
    have hcoeff : 2 * (u - 1 / 2) < 0 := by nlinarith
    have hneg : 2 * (u - 1 / 2) * (u * (1 - u)) < 0 := mul_neg_of_neg_of_pos hcoeff hu
    nlinarith

theorem counterexNetJointPC2D_coordinateWisePseudoconvex :
    CoordinateWisePseudoconvex counterexNetJointPC2D.lueObjective :=
  pseudoconvexOn_imp_coordinateWise counterexNetJointPC2D_pseudoconvexOn

theorem counterexNetJointPC2D_obsLinkFlow_strictMono :
    ∀ a ∈ counterexNetJointPC2D.obsLinks,
      CoordinateWiseStrictMono (fun θ => counterexNetJointPC2D.linkFlow θ a) := by
  intro a ha
  rw [coordinateWiseStrictMono_iff]
  intro θ d
  have ha' : a = 0 := by simpa [counterexNetJointPC2D] using ha
  subst ha'
  fin_cases d <;> dsimp
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNetJointPC2D_linkFlow_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact Real.sigmoid_strictMono (by linarith)
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNetJointPC2D_linkFlow_zero, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact Real.sigmoid_strictMono (by linarith)

theorem counterexNetJointPC2D_obsCount_in_range :
    ∀ a ∈ counterexNetJointPC2D.obsLinks,
      counterexNetJointPC2D.obsCount a ∈
        Set.range (fun θ => counterexNetJointPC2D.linkFlow θ a) := by
  intro a ha
  have ha' : a = 0 := by simpa [counterexNetJointPC2D] using ha
  subst ha'
  refine ⟨0, ?_⟩
  dsimp only
  rw [counterexNetJointPC2D_linkFlow_zero]
  simp [counterexNetJointPC2D]

theorem counterexNetJointPC2D_distinct_global_mins :
    (0 : Fin 2 → ℝ) ≠ ![1, -1] ∧
      IsMinOn counterexNetJointPC2D.lueObjective Set.univ (0 : Fin 2 → ℝ) ∧
      IsMinOn counterexNetJointPC2D.lueObjective Set.univ ![1, -1] := by
  have hne : (0 : Fin 2 → ℝ) ≠ ![1, -1] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have h0 : counterexNetJointPC2D.lueObjective 0 = 0 := by
    rw [counterexNetJointPC2D_lueObjective_eq]; simp
  have h1 : counterexNetJointPC2D.lueObjective ![1, -1] = 0 := by
    rw [counterexNetJointPC2D_lueObjective_eq]; norm_num
  refine ⟨hne, fun θ _ => ?_, fun θ _ => ?_⟩
  · change counterexNetJointPC2D.lueObjective 0 ≤ counterexNetJointPC2D.lueObjective θ
    rw [h0]
    exact counterexNetJointPC2D.lueObjective_nonneg θ
  · change counterexNetJointPC2D.lueObjective ![1, -1] ≤ counterexNetJointPC2D.lueObjective θ
    rw [h1]
    exact counterexNetJointPC2D.lueObjective_nonneg θ

/-- Formal refutation of `prop:uniqueness-uncongested-network` even under joint pseudo-convexity
(`Optimization.PseudoconvexOn Set.univ`), strictly monotone link flows, and counts in range. -/
theorem refute_prop_uniqueness_jointly_pseudoconvex :
    ¬ (∀ (M : ExogenousLUE (Fin 2) Unit (Fin 2) (Fin 2)),
        Optimization.PseudoconvexOn Set.univ M.lueObjective →
        (∀ a ∈ M.obsLinks, CoordinateWiseStrictMono (fun θ => M.linkFlow θ a)) →
        (∀ a ∈ M.obsLinks, M.obsCount a ∈ Set.range (fun θ => M.linkFlow θ a)) →
        ∀ θ₁ θ₂ : Fin 2 → ℝ, IsMinOn M.lueObjective Set.univ θ₁ →
          IsMinOn M.lueObjective Set.univ θ₂ → θ₁ = θ₂) := by
  intro h
  obtain ⟨hne, h0, h1⟩ := counterexNetJointPC2D_distinct_global_mins
  exact hne (h counterexNetJointPC2D counterexNetJointPC2D_pseudoconvexOn
    counterexNetJointPC2D_obsLinkFlow_strictMono counterexNetJointPC2D_obsCount_in_range
    0 ![1, -1] h0 h1)

/-- Refutes the coordinate-wise descent inequality
`eq:coordinate-wise-pseudoconvexity-congested-case` even for the jointly pseudo-convex LUE
objective `counterexNetJointPC2D.lueObjective`. -/
theorem counterexNetJointPC2D_coordinateWise_descent_counterexample :
    let θStar : Fin 2 → ℝ := ![1, -1]
    let θBar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    counterexNetJointPC2D.lueObjective θStar < counterexNetJointPC2D.lueObjective θBar ∧
      0 < partialDeriv counterexNetJointPC2D.lueObjective θBar 0 * (θStar 0 - θBar 0) := by
  dsimp
  rw [counterexNetJointPC2D_lueObjective_eq, counterexNetJointPC2D_lueObjective_eq,
    counterexNetJointPC2D_partialDeriv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsum0 : (1 : ℝ) + -1 = 0 := by norm_num
  have hsum1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [hsum0, hsum1, Real.sigmoid_zero]
  have hsig1_gt : (1 / 2 : ℝ) < Real.sigmoid 1 := by linarith [sigmoid_one_bounds.1]
  have hsig1_lt : Real.sigmoid 1 < 1 := Real.sigmoid_lt_one 1
  have hsig1_pos : 0 < Real.sigmoid 1 := Real.sigmoid_pos 1
  constructor
  · norm_num
    exact sq_pos_of_pos (sub_pos.mpr hsig1_gt)
  · have hpos1 :
        0 < 2 * (Real.sigmoid 1 - 1 / 2) * (Real.sigmoid 1 * (1 - Real.sigmoid 1)) := by
      positivity
    nlinarith

end Counterexample4_JointPseudoconvex2D

section Counterexample5_NoZeroGrad2D

/-- 2D counterexample network with 4 O-D pairs, 8 links/paths, 2 attributes (`D = Fin 2`),
demands `q = 1`, observed links `{0, 1}`, and observed counts `x̄₀ = x̄₁ = 19/10`. -/
noncomputable def counterexNetNoZeroGrad2D : ExogenousLUE (Fin 8) (Fin 4) (Fin 8) (Fin 2) where
  od h := ⟨h.val / 2, by omega⟩
  paths_nonempty w := by
    fin_cases w
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨4, by simp⟩
    · exact ⟨6, by simp⟩
  inPath a h :=
    if h = 0 then (a == 0) || (a == 2)
    else if h = 1 then a == 3
    else if h = 2 then (a == 0) || (a == 4)
    else if h = 3 then a == 5
    else if h = 4 then (a == 1) || (a == 2)
    else if h = 5 then a == 3
    else if h = 6 then (a == 1) || (a == 6)
    else a == 7
  obsLinks := {0, 1}
  demand _ := 1
  demand_pos _ := one_pos
  obsCount a := if a = 0 ∨ a = 1 then (19 / 10 : ℝ) else 0
  obsCount_nonneg a ha := by
    fin_cases a <;> simp at ha
    all_goals norm_num
  linkAttr a d :=
    if d = 0 then (if a = 2 then 1 else 0)
    else (if a = 4 then 1 else if a = 6 then -1 else 0)

private lemma counterexNetNoZeroGrad2D_pathsOf_eq (w : Fin 4) :
    (w = 0 → counterexNetNoZeroGrad2D.pathsOf w = {0, 1}) ∧
    (w = 1 → counterexNetNoZeroGrad2D.pathsOf w = {2, 3}) ∧
    (w = 2 → counterexNetNoZeroGrad2D.pathsOf w = {4, 5}) ∧
    (w = 3 → counterexNetNoZeroGrad2D.pathsOf w = {6, 7}) := by
  fin_cases w <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hw <;>
    first
    | exact absurd hw (by decide)
    | (ext h; fin_cases h <;> simp [Network.pathsOf_def, counterexNetNoZeroGrad2D])

theorem counterexNetNoZeroGrad2D_pathsOf_card (w : Fin 4) :
    (counterexNetNoZeroGrad2D.pathsOf w).card = 2 := by
  have h := counterexNetNoZeroGrad2D_pathsOf_eq w
  fin_cases w
  · rw [h.1 rfl]; decide
  · rw [h.2.1 rfl]; decide
  · rw [h.2.2.1 rfl]; decide
  · rw [h.2.2.2 rfl]; decide

private lemma counterexNetNoZeroGrad2D_pathUtility (θ : Fin 2 → ℝ) (h : Fin 8) :
    (h = 0 → counterexNetNoZeroGrad2D.pathUtility θ h = θ 0) ∧
    (h = 1 → counterexNetNoZeroGrad2D.pathUtility θ h = 0) ∧
    (h = 2 → counterexNetNoZeroGrad2D.pathUtility θ h = θ 1) ∧
    (h = 3 → counterexNetNoZeroGrad2D.pathUtility θ h = 0) ∧
    (h = 4 → counterexNetNoZeroGrad2D.pathUtility θ h = θ 0) ∧
    (h = 5 → counterexNetNoZeroGrad2D.pathUtility θ h = 0) ∧
    (h = 6 → counterexNetNoZeroGrad2D.pathUtility θ h = -θ 1) ∧
    (h = 7 → counterexNetNoZeroGrad2D.pathUtility θ h = 0) := by
  fin_cases h <;>
    simp only [ExogenousLUE.pathUtility_def, ExogenousLUE.pathAttr_def, Fin.sum_univ_two,
      Fin.sum_univ_eight, Network.delta_def, counterexNetNoZeroGrad2D] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;>
    first
    | exact absurd hh (by decide)
    | norm_num

private lemma counterexNetNoZeroGrad2D_delta_zero (h : Fin 8) :
    counterexNetNoZeroGrad2D.delta 0 h = if h = 0 ∨ h = 2 then 1 else 0 := by
  fin_cases h <;> simp [Network.delta_def, counterexNetNoZeroGrad2D]

private lemma counterexNetNoZeroGrad2D_delta_one (h : Fin 8) :
    counterexNetNoZeroGrad2D.delta 1 h = if h = 4 ∨ h = 6 then 1 else 0 := by
  fin_cases h <;> simp [Network.delta_def, counterexNetNoZeroGrad2D]

lemma counterexNetNoZeroGrad2D_linkFlow_zero (θ : Fin 2 → ℝ) :
    counterexNetNoZeroGrad2D.linkFlow θ 0 = Real.sigmoid (θ 0) + Real.sigmoid (θ 1) := by
  rw [ExogenousLUE.linkFlow_def, Fin.sum_univ_eight]
  simp only [counterexNetNoZeroGrad2D_delta_zero, Fin.ext_iff]
  norm_num
  have hdem : ∀ h : Fin 8, counterexNetNoZeroGrad2D.demand (counterexNetNoZeroGrad2D.od h) = 1 :=
    fun _ => rfl
  rw [hdem 0, hdem 2, one_mul, one_mul]
  have hp0 : counterexNetNoZeroGrad2D.pathProb θ 0 = Real.sigmoid (θ 0) := by
    rw [counterexNetNoZeroGrad2D.pathProb_eq_sigmoid_of_pair θ (by decide : (0 : Fin 8) ≠ 1)
        ((counterexNetNoZeroGrad2D_pathsOf_eq 0).1 rfl),
      (counterexNetNoZeroGrad2D_pathUtility θ 0).1 rfl,
      (counterexNetNoZeroGrad2D_pathUtility θ 1).2.1 rfl, sub_zero]
  have hp2 : counterexNetNoZeroGrad2D.pathProb θ 2 = Real.sigmoid (θ 1) := by
    rw [counterexNetNoZeroGrad2D.pathProb_eq_sigmoid_of_pair θ (by decide : (2 : Fin 8) ≠ 3)
        ((counterexNetNoZeroGrad2D_pathsOf_eq 1).2.1 rfl),
      (counterexNetNoZeroGrad2D_pathUtility θ 2).2.2.1 rfl,
      (counterexNetNoZeroGrad2D_pathUtility θ 3).2.2.2.1 rfl, sub_zero]
  rw [hp0, hp2]

lemma counterexNetNoZeroGrad2D_linkFlow_one (θ : Fin 2 → ℝ) :
    counterexNetNoZeroGrad2D.linkFlow θ 1 = Real.sigmoid (θ 0) + Real.sigmoid (-θ 1) := by
  rw [ExogenousLUE.linkFlow_def, Fin.sum_univ_eight]
  simp only [counterexNetNoZeroGrad2D_delta_one, Fin.ext_iff]
  norm_num
  have hdem : ∀ h : Fin 8, counterexNetNoZeroGrad2D.demand (counterexNetNoZeroGrad2D.od h) = 1 :=
    fun _ => rfl
  rw [hdem 4, hdem 6, one_mul, one_mul]
  have hp4 : counterexNetNoZeroGrad2D.pathProb θ 4 = Real.sigmoid (θ 0) := by
    rw [counterexNetNoZeroGrad2D.pathProb_eq_sigmoid_of_pair θ (by decide : (4 : Fin 8) ≠ 5)
        ((counterexNetNoZeroGrad2D_pathsOf_eq 2).2.2.1 rfl),
      (counterexNetNoZeroGrad2D_pathUtility θ 4).2.2.2.2.1 rfl,
      (counterexNetNoZeroGrad2D_pathUtility θ 5).2.2.2.2.2.1 rfl, sub_zero]
  have hp6 : counterexNetNoZeroGrad2D.pathProb θ 6 = Real.sigmoid (-θ 1) := by
    rw [counterexNetNoZeroGrad2D.pathProb_eq_sigmoid_of_pair θ (by decide : (6 : Fin 8) ≠ 7)
        ((counterexNetNoZeroGrad2D_pathsOf_eq 3).2.2.2 rfl),
      (counterexNetNoZeroGrad2D_pathUtility θ 6).2.2.2.2.2.2.1 rfl,
      (counterexNetNoZeroGrad2D_pathUtility θ 7).2.2.2.2.2.2.2 rfl, sub_zero]
  rw [hp4, hp6]

lemma counterexNetNoZeroGrad2D_lueObjective_eq (θ : Fin 2 → ℝ) :
    counterexNetNoZeroGrad2D.lueObjective θ =
      (Real.sigmoid (θ 0) + Real.sigmoid (θ 1) - 19 / 10) ^ 2 +
        (Real.sigmoid (θ 0) + Real.sigmoid (-θ 1) - 19 / 10) ^ 2 := by
  rw [ExogenousLUE.lueObjective_def]
  have hobs : counterexNetNoZeroGrad2D.obsLinks = {0, 1} := rfl
  rw [hobs, Finset.sum_pair (by decide : (0 : Fin 8) ≠ 1),
    counterexNetNoZeroGrad2D_linkFlow_zero, counterexNetNoZeroGrad2D_linkFlow_one]
  simp [counterexNetNoZeroGrad2D]

theorem counterexNetNoZeroGrad2D_obsLinkFlow_strictMono :
    ∀ a ∈ counterexNetNoZeroGrad2D.obsLinks,
      CoordinateWiseStrictMono (fun θ => counterexNetNoZeroGrad2D.linkFlow θ a) := by
  intro a ha
  rw [coordinateWiseStrictMono_iff]
  intro θ d
  have ha' : a = 0 ∨ a = 1 := by simpa [counterexNetNoZeroGrad2D] using ha
  rcases ha' with rfl | rfl <;> fin_cases d <;> dsimp
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNetNoZeroGrad2D_linkFlow_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    linarith [Real.sigmoid_strictMono ht]
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNetNoZeroGrad2D_linkFlow_zero, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    linarith [Real.sigmoid_strictMono ht]
  · left; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNetNoZeroGrad2D_linkFlow_one, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    linarith [Real.sigmoid_strictMono ht]
  · right; intro t₁ t₂ ht
    simp only [coordSlice_apply, counterexNetNoZeroGrad2D_linkFlow_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    linarith [Real.sigmoid_strictMono (neg_lt_neg ht)]

theorem counterexNetNoZeroGrad2D_obsLinkFlow_monotone :
    ∀ a ∈ counterexNetNoZeroGrad2D.obsLinks,
      CoordinateWiseMonotone (fun θ => counterexNetNoZeroGrad2D.linkFlow θ a) :=
  fun a ha => (counterexNetNoZeroGrad2D_obsLinkFlow_strictMono a ha).coordinateWiseMonotone

theorem counterexNetNoZeroGrad2D_obsCount_in_range :
    ∀ a ∈ counterexNetNoZeroGrad2D.obsLinks,
      counterexNetNoZeroGrad2D.obsCount a ∈
        Set.range (fun θ => counterexNetNoZeroGrad2D.linkFlow θ a) := by
  intro a ha
  have hs19 : Real.sigmoid (Real.log 19) = 19 / 20 := by
    simpa using sigmoid_log_div 19 1 20 (by norm_num) (by norm_num) (by norm_num)
  have ha' : a = 0 ∨ a = 1 := by simpa [counterexNetNoZeroGrad2D] using ha
  rcases ha' with rfl | rfl
  · refine ⟨![Real.log 19, Real.log 19], ?_⟩
    dsimp only
    rw [counterexNetNoZeroGrad2D_linkFlow_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs19]
    norm_num [counterexNetNoZeroGrad2D]
  · refine ⟨![Real.log 19, -Real.log 19], ?_⟩
    dsimp only
    rw [counterexNetNoZeroGrad2D_linkFlow_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg, hs19]
    norm_num [counterexNetNoZeroGrad2D]

theorem counterexNetNoZeroGrad2D_partialDeriv_zero_neg (θ : Fin 2 → ℝ) :
    partialDeriv counterexNetNoZeroGrad2D.lueObjective θ 0 < 0 := by
  rw [partialDeriv_def]
  set s1 : ℝ := Real.sigmoid (θ 1)
  set sn1 : ℝ := Real.sigmoid (-θ 1)
  have hslice : coordSlice counterexNetNoZeroGrad2D.lueObjective θ 0 =
      fun t : ℝ => (Real.sigmoid t + s1 - 19 / 10) ^ 2 +
        (Real.sigmoid t + sn1 - 19 / 10) ^ 2 := by
    funext t
    simp only [coordSlice_apply, counterexNetNoZeroGrad2D_lueObjective_eq, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), s1, sn1]
  rw [hslice]
  have hd1 : HasDerivAt (fun t : ℝ => (Real.sigmoid t + s1 - 19 / 10) ^ 2)
      (2 * (Real.sigmoid (θ 0) + s1 - 19 / 10) *
        (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0)))) (θ 0) := by
    refine ((((Real.hasDerivAt_sigmoid (θ 0)).add_const s1).sub_const _).pow 2).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun t : ℝ => (Real.sigmoid t + sn1 - 19 / 10) ^ 2)
      (2 * (Real.sigmoid (θ 0) + sn1 - 19 / 10) *
        (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0)))) (θ 0) := by
    refine ((((Real.hasDerivAt_sigmoid (θ 0)).add_const sn1).sub_const _).pow 2).congr_deriv ?_
    ring
  rw [(hd1.fun_add hd2).deriv]
  have hsum_sig : s1 + sn1 = 1 := by
    dsimp [s1, sn1]
    rw [Real.sigmoid_neg]
    ring
  have hfac : 2 * (Real.sigmoid (θ 0) + s1 - 19 / 10) *
      (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0))) +
      2 * (Real.sigmoid (θ 0) + sn1 - 19 / 10) *
        (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0))) =
      2 * (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0))) *
        (2 * Real.sigmoid (θ 0) - 14 / 5) := by
    linear_combination 2 * (Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0))) * hsum_sig
  rw [hfac]
  have hsig_pos : 0 < Real.sigmoid (θ 0) * (1 - Real.sigmoid (θ 0)) :=
    mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  have hlt : 2 * Real.sigmoid (θ 0) - 14 / 5 < 0 := by linarith [Real.sigmoid_lt_one (θ 0)]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos hsig_pos) hlt

theorem counterexNetNoZeroGrad2D_no_vanishing_partialDeriv :
    ∀ θ : Fin 2 → ℝ, partialDeriv counterexNetNoZeroGrad2D.lueObjective θ 0 ≠ 0 :=
  fun θ => (counterexNetNoZeroGrad2D_partialDeriv_zero_neg θ).ne

theorem counterexNetNoZeroGrad2D_no_vanishing_fderiv :
    ∀ θ : Fin 2 → ℝ, fderiv ℝ counterexNetNoZeroGrad2D.lueObjective θ ≠ 0 := by
  intro θ h0
  rw [fderiv_eq_zero_iff_forall_partialDeriv_eq_zero
    (counterexNetNoZeroGrad2D.differentiable_lueObjective θ)] at h0
  exact counterexNetNoZeroGrad2D_no_vanishing_partialDeriv θ (h0 0)

/-- Formal refutation of `prop:existence-local-optima-uncongested-network-with-error` in 2D:
even when every O-D pair has 2 paths, every observed link flow is coordinate-wise strictly
monotone, and every observed link count lies in the range of its link flow function, the
`0`-th partial derivative of the LUE objective is strictly negative everywhere (hence `fderiv ≠ 0`
everywhere). -/
theorem refute_prop_existence_local_optima_multidim :
    ¬ (∀ (M : ExogenousLUE (Fin 8) (Fin 4) (Fin 8) (Fin 2)),
        (∀ w, (M.pathsOf w).card = 2) →
        (∀ a ∈ M.obsLinks, CoordinateWiseStrictMono (fun θ => M.linkFlow θ a)) →
        (∀ a ∈ M.obsLinks, M.obsCount a ∈ Set.range (fun θ => M.linkFlow θ a)) →
        ∀ d : Fin 2, ∃ θ : Fin 2 → ℝ, partialDeriv M.lueObjective θ d = 0) := by
  intro h
  obtain ⟨θ, h0⟩ := h counterexNetNoZeroGrad2D counterexNetNoZeroGrad2D_pathsOf_card
    counterexNetNoZeroGrad2D_obsLinkFlow_strictMono counterexNetNoZeroGrad2D_obsCount_in_range 0
  exact counterexNetNoZeroGrad2D_no_vanishing_partialDeriv θ h0

end Counterexample5_NoZeroGrad2D

end Papers.arxiv_2204_10964
