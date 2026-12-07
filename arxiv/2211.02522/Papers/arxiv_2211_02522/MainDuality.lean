module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import Papers.arxiv_2211_02522.GeneralizedFarkas

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Main Duality Theorems and Optimal Solution Characterizations

This module formalizes the main conic duality and geometric characterization results of Sections 1,
2, and 3 of `arXiv:2211.02522v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_02522.sdp_slater_optVal_eq`,
  `Papers.arxiv_2211_02522.sdp_slater_strong_duality`,
  `Papers.arxiv_2211_02522.errata_section1_slater_attainment_counterexample`,
  `Papers.arxiv_2211_02522.errata_section1_cone_restricted_dual_counterexample`: dual Slater
  zero-gap equality, primal attainment under primal feasibility, and counterexamples to primal
  attainment when `(P^*)` is infeasible and to restricting `y ∈ T` in `(D^*)`.
- `Papers.arxiv_2211_02522.exists_primal_eq_of_dualOptimal_mem_interior`,
  `Papers.arxiv_2211_02522.exists_dual_eq_of_primalOptimal_mem_interior`,
  `Papers.arxiv_2211_02522.strong_duality_of_interior_optimal`: interior-optimal linear system
  solvability and strong duality, together with maximum-attainment variants
  `exists_primal_eq_of_dualOptimal_mem_interior_of_attainsMax`,
  `exists_dual_eq_of_primalOptimal_mem_interior_of_attainsMax`,
  `strong_duality_of_interior_optimal_of_attainsMax_min`,
  `strong_duality_of_interior_optimal_of_attainsMin_max`, and
  `strong_duality_of_interior_optimal_of_attainsMax_max`.
- `Papers.arxiv_2211_02522.dualOptimalSet_subset_frontier_of_not_exists_eq`,
  `Papers.arxiv_2211_02522.primalOptimalSet_subset_frontier_of_not_exists_eq`,
  `Papers.arxiv_2211_02522.strictRecessionDualSet_nonneg_eq_empty_of_not_exists_eq`,
  `Papers.arxiv_2211_02522.strictRecessionPrimalSet_nonpos_eq_empty_of_not_exists_eq`: geometric
  boundary and recession-emptiness characterizations when `A x = b` or `A_adj y = c` has no cone
  solution.
- `Papers.arxiv_2211_02522.not_both_inner_le_and_dual_neg`,
  `Papers.arxiv_2211_02522.exists_primal_eq_of_strictRecessionDual`,
  `Papers.arxiv_2211_02522.exists_primal_eq_of_strictRecessionDual_of_mem_posDualCone`,
  `Papers.arxiv_2211_02522.exists_dual_eq_of_strictRecessionPrimal`,
  `Papers.arxiv_2211_02522.exists_dual_eq_of_strictRecessionPrimal_of_neg_mem_posDualCone`,
  `Papers.arxiv_2211_02522.strong_duality_of_strictRecession`,
  `Papers.arxiv_2211_02522.errata_theorem38_theorem39_theorem22_counterexample`,
  `Papers.arxiv_2211_02522.exists_joint_witness_strictRecession`,
  `Papers.arxiv_2211_02522.exists_joint_witness_theorem38_nonzero`: cone-complement alternative,
  repaired strict-recession duality theorems, counterexample, and non-degenerate witnesses.

## Source correspondence

- Section 1 textbook theorem (`arXiv:2211.02522v2`, `main.tex` lines 99–118):
  `sdp_slater_optVal_eq`, `sdp_slater_strong_duality`,
  `errata_section1_slater_attainment_counterexample`,
  `errata_section1_cone_restricted_dual_counterexample`.
- `Theorem 3.1` (`arXiv:2211.02522v2`, `main.tex` lines 205–207, 269–282):
  `exists_primal_eq_of_dualOptimal_mem_interior`,
  `exists_primal_eq_of_dualOptimal_mem_interior_of_attainsMax`.
- `Theorem 3.2` (`arXiv:2211.02522v2`, `main.tex` lines 208–210):
  `exists_dual_eq_of_primalOptimal_mem_interior`,
  `exists_dual_eq_of_primalOptimal_mem_interior_of_attainsMax`.
- `Theorem 2.1` / `Corollary 3.7` and `(1.2)a–c` (`arXiv:2211.02522v2`, `main.tex` lines 137, 179,
  192–194, 298–300): `strong_duality_of_interior_optimal`,
  `strong_duality_of_interior_optimal_of_attainsMax_min`,
  `strong_duality_of_interior_optimal_of_attainsMin_max`,
  `strong_duality_of_interior_optimal_of_attainsMax_max`.
- Geometric boundary characterization (`arXiv:2211.02522v2`, `main.tex` line 202):
  `dualOptimalSet_subset_frontier_of_not_exists_eq`,
  `primalOptimalSet_subset_frontier_of_not_exists_eq`,
  `strictRecessionDualSet_nonneg_eq_empty_of_not_exists_eq`,
  `strictRecessionPrimalSet_nonpos_eq_empty_of_not_exists_eq`.
- `Lemma 3.10` (`arXiv:2211.02522v2`, `main.tex` lines 309–327): `not_both_inner_le_and_dual_neg`.
- Repaired `Theorem 3.8`, `Theorem 3.9`, and `Theorem 2.2` / `Corollary 3.11`
  (`arXiv:2211.02522v2`, `main.tex` lines 197–199, 302–307, 329–361):
  `exists_primal_eq_of_strictRecessionDual`,
  `exists_primal_eq_of_strictRecessionDual_of_mem_posDualCone`,
  `exists_dual_eq_of_strictRecessionPrimal`,
  `exists_dual_eq_of_strictRecessionPrimal_of_neg_mem_posDualCone`,
  `strong_duality_of_strictRecession`, `errata_theorem38_theorem39_theorem22_counterexample`,
  `exists_joint_witness_strictRecession`, `exists_joint_witness_theorem38_nonzero`.

## Formalization Notes

- In Section 1 (`main.tex` lines 99–118), `(P^*)` imposes the equality constraint `A x = b`
  (corresponding to `T^* = {0}` and unconstrained `y ∈ F` in `(D^*)`, as in Gärtner–Matoušek 2012
  and Shapiro–Scheinberg 2000), whereas `(D^*)` (`main.tex` line 110) restricts `y ∈ T` for a
  polyhedral cone `T` and line 117 omits primal feasibility for primal attainment. Restricting
  `y ∈ T` in `(D^*)` breaks `val(P^*) = val(D^*)` even when `(P^*)` is feasible and dual strict
  feasibility holds (`errata_section1_cone_restricted_dual_counterexample`: `S = T = ℝ_+`,
  `A = -id, b = -1, c = 1`), and primal attainment for unconstrained `y : F`
  (`sdp_slater_optVal_eq`) requires `(P^*)` to be feasible (`sdp_slater_strong_duality`,
  `errata_section1_slater_attainment_counterexample`).
- In `Theorem 3.8`, `Theorem 3.9`, and `Theorem 2.2` / `Corollary 3.11` (`main.tex` lines 197–199,
  302–307, 329–361), the proof of `Theorem 3.8` (`main.tex` lines 351–355) exchanges the universal
  quantifier over `n ∈ ℕ` with the existential choice of `y^* ∈ \tilde{\mathcal{S}}(D)`. As shown
  by `errata_theorem38_theorem39_theorem22_counterexample` (`A = 0, b = -1, c = 1` on `ℝ_+`), all
  printed hypotheses hold while neither `A x = b` nor `A^T y = c` has a solution. Requiring
  `0 ≤ B_Y y_star b` for some `y_star ∈ \hat{\mathcal{S}}(D)` (e.g. `b ∈ T^*`) and symmetrically
  `B_X c x_star ≤ 0` for some `x_star ∈ \hat{\mathcal{S}}(P)` (e.g. `-c ∈ S^*`) repairs all three
  theorems without needing `(F4)` or `\tilde{\mathcal{S}} \setminus \hat{\mathcal{S}} ≠ ∅`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_02522

section InteriorOptimalTheorems

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]

private lemma not_mem_interior_of_forall_nat_add_inv_smul_not_mem
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {u v : E}
    (hnot : ∀ n : ℕ, u + (1 / ((n : ℝ) + 1)) • v ∉ K) : u ∉ interior K := by
  intro hu
  have hcompl : ∀ n : ℕ, u + (1 / ((n : ℝ) + 1)) • v ∈ (interior K)ᶜ :=
    fun n hmem ↦ hnot n (interior_subset hmem)
  have htend : Tendsto (fun n : ℕ ↦ u + (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 (u + (0 : ℝ) • v)) :=
    tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul tendsto_const_nhds)
  rw [zero_smul, add_zero] at htend
  exact isClosed_compl_iff.mpr isOpen_interior |>.mem_of_tendsto htend
    (Eventually.of_forall hcompl) hu

omit [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X] in
/-- If `B_Y` is positive-definite and attains a minimum on `coneImageShift A S b`, and the dual
problem admits an optimal solution in `interior T`, then the primal problem admits a feasible
solution `x_hat` satisfying `A x_hat = b`. -/
theorem exists_primal_eq_of_dualOptimal_mem_interior
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF3 : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hD : (dualOptimalSet S T B_X B_Y A_adj b c ∩ interior (T : Set Y)).Nonempty) :
    ∃ x_hat ∈ primalFeasible S T B_Y A b, A x_hat = b := by
  obtain ⟨y_star, hy_opt, hy_int⟩ := hD
  have hex : ∃ x ∈ S, A x = b := by
    by_contra hnot
    rcases farkas_first hBX hBY hadj hF2 hF3 with ⟨hI, _⟩ | ⟨⟨y_hat, hy_dual, hy_neg⟩, _⟩
    · exact hnot hI
    · have hy_pos : 0 < B_Y y_hat b := by
        simpa only [LinearMap.BilinForm.neg_right, neg_lt_zero] using hy_neg
      refine not_mem_interior_of_forall_nat_add_inv_smul_not_mem (K := (T : Set Y))
        (u := y_star) (v := y_hat) (fun n hmem ↦ ?_) hy_int
      set t : ℝ := 1 / ((n : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have hfeas : y_star + t • y_hat ∈ dualFeasible S T B_X A_adj c := by
        refine ⟨hmem, ?_⟩
        have hdecomp : -A_adj (y_star + t • y_hat) + c =
            (-A_adj y_star + c) + t • (-A_adj y_hat) := by
          rw [map_add, map_smul]; module
        rw [hdecomp]
        exact (posDualCone B_X (S : Set X)).add_mem hy_opt.1.2
          ((posDualCone B_X (S : Set X)).smul_mem ht_pos.le hy_dual)
      have hle := hy_opt.2 (y_star + t • y_hat) hfeas
      rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left] at hle
      nlinarith
  obtain ⟨x_hat, hxS, hAx⟩ := hex
  exact ⟨x_hat, ⟨hxS, by simp [hAx]⟩, hAx⟩

omit [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- If `B_X` is positive-definite and attains a minimum on `coneImageShift A_adj T c`, and the
primal problem admits an optimal solution in `interior S`, then the dual problem admits a feasible
solution `y_hat` satisfying `A_adj y_hat = c`. -/
theorem exists_dual_eq_of_primalOptimal_mem_interior
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3 : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (primalOptimalSet S T B_X B_Y A b c ∩ interior (S : Set X)).Nonempty) :
    ∃ y_hat ∈ dualFeasible S T B_X A_adj c, A_adj y_hat = c := by
  obtain ⟨x_star, hx_opt, hx_int⟩ := hP
  have hex : ∃ y ∈ T, A_adj y = c := by
    by_contra hnot
    rcases farkas_second hBX hBY hadj hF2 hF3 with ⟨hI, _⟩ | ⟨⟨x_hat, hx_dual, hx_neg⟩, _⟩
    · exact hnot hI
    · refine not_mem_interior_of_forall_nat_add_inv_smul_not_mem (K := (S : Set X))
        (u := x_star) (v := x_hat) (fun n hmem ↦ ?_) hx_int
      set t : ℝ := 1 / ((n : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have hfeas : x_star + t • x_hat ∈ primalFeasible S T B_Y A b := by
        refine ⟨hmem, ?_⟩
        have hdecomp : A (x_star + t • x_hat) - b = (A x_star - b) + t • A x_hat := by
          rw [map_add, map_smul]; module
        rw [hdecomp]
        exact (posDualCone B_Y (T : Set Y)).add_mem hx_opt.1.2
          ((posDualCone B_Y (T : Set Y)).smul_mem ht_pos.le hx_dual)
      have hle := hx_opt.2 (x_star + t • x_hat) hfeas
      rw [LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hBX.eq c x_hat] at hle
      nlinarith
  obtain ⟨y_hat, hyT, hAy⟩ := hex
  exact ⟨y_hat, ⟨hyT, by simp [hAy]⟩, hAy⟩

/-- Strong duality from interior optimal solutions: if `B_Y` and `B_X` are positive-definite and
attain minima on `coneImageShift A S b` and `coneImageShift A_adj T c`, and both primal and dual
problems admit optimal solutions in `interior S` and `interior T` respectively, then
`primalVal = dualVal` and there exist optimal solutions `x_hat` and `y_hat` satisfying
`A x_hat = b` and `A_adj y_hat = c`. -/
theorem strong_duality_of_interior_optimal
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2Y : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF2X : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3Y : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hF3X : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (primalOptimalSet S T B_X B_Y A b c ∩ interior (S : Set X)).Nonempty)
    (hD : (dualOptimalSet S T B_X B_Y A_adj b c ∩ interior (T : Set Y)).Nonempty) :
    primalVal S T B_X B_Y A b c = dualVal S T B_X B_Y A_adj b c ∧
      ∃ x_hat ∈ primalOptimalSet S T B_X B_Y A b c,
      ∃ y_hat ∈ dualOptimalSet S T B_X B_Y A_adj b c,
        A x_hat = b ∧ A_adj y_hat = c := by
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_dualOptimal_mem_interior hBX hBY hadj hF2Y hF3Y hD
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_primalOptimal_mem_interior hBX hBY hadj hF2X hF3X hP
  obtain ⟨hxOpt, hyOpt, hval⟩ :=
    mem_optimalSet_and_val_eq_of_eq hBX hBY hadj hxP.1 hyD.1 hAx hAy
  exact ⟨hval, x_hat, hxOpt, y_hat, hyOpt, hAx, hAy⟩

omit [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X] in
/-- Dual boundary characterization: if `B_Y` is positive-definite and attains a minimum on
`coneImageShift A S b`, and `A x = b` has no solution in `S`, then every dual optimal solution lies
on the topological boundary `frontier T`. -/
theorem dualOptimalSet_subset_frontier_of_not_exists_eq
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF3 : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hno : ¬ ∃ x ∈ S, A x = b) :
    dualOptimalSet S T B_X B_Y A_adj b c ⊆ frontier (T : Set Y) := by
  intro y hy
  refine ⟨subset_closure hy.1.1, fun hy_int ↦ ?_⟩
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_dualOptimal_mem_interior hBX hBY hadj hF2 hF3 ⟨y, hy, hy_int⟩
  exact hno ⟨x_hat, hxP.1, hAx⟩

omit [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- Primal boundary characterization: if `B_X` is positive-definite and attains a minimum on
`coneImageShift A_adj T c`, and `A_adj y = c` has no solution in `T`, then every primal optimal
solution lies on the topological boundary `frontier S`. -/
theorem primalOptimalSet_subset_frontier_of_not_exists_eq
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3 : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hno : ¬ ∃ y ∈ T, A_adj y = c) :
    primalOptimalSet S T B_X B_Y A b c ⊆ frontier (S : Set X) := by
  intro x hx
  refine ⟨subset_closure hx.1.1, fun hx_int ↦ ?_⟩
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_primalOptimal_mem_interior hBX hBY hadj hF2 hF3 ⟨x, hx, hx_int⟩
  exact hno ⟨y_hat, hyD.1, hAy⟩

end InteriorOptimalTheorems

section RecessionDuality

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- For arbitrary sets `S : Set X` and `T : Set Y`, the inequalities
`∃ x ∈ S, ∀ y ∈ T, B_Y (A x - b) y ≤ 0` and `∃ y ∈ T, A_adj y ∈ S^* ∧ B_Y y b < 0` cannot
simultaneously admit solutions. -/
theorem not_both_inner_le_and_dual_neg (S : Set X) (T : Set Y)
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm) {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) (b : Y) :
    ¬ ((∃ x ∈ S, ∀ y ∈ T, B_Y (A x - b) y ≤ 0) ∧
      (∃ y ∈ T, A_adj y ∈ posDualCone B_X S ∧ B_Y y b < 0)) := by
  rintro ⟨⟨x, hxS, hxT⟩, ⟨y, hyT, hyS, hyb⟩⟩
  have h1 : B_Y (A x - b) y ≤ 0 := hxT y hyT
  rw [LinearMap.BilinForm.sub_left, hadj x y, hBX.eq x (A_adj y)] at h1
  have h2 : 0 ≤ B_X (A_adj y) x := hyS x hxS
  have h3 : B_Y y b = B_Y b y := hBY.eq y b
  linarith

/-- In a topological vector space `Y`, if `B_Y` is positive-definite and attains a minimum on
`coneImageShift A S b`, there exists `y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c` with
`0 ≤ B_Y y_star b`, and `dualVal < ⊤`, then there exists `x_hat ∈ primalFeasible S T B_Y A b`
satisfying `A x_hat = b`. -/
theorem exists_primal_eq_of_strictRecessionDual
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF3 : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hD : ∃ y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c, 0 ≤ B_Y y_star b)
    (hfin : dualVal S T B_X B_Y A_adj b c < ⊤) :
    ∃ x_hat ∈ primalFeasible S T B_Y A b, A x_hat = b := by
  obtain ⟨y_star, hy_hat, hy_nonneg⟩ := hD
  rw [mem_strictRecessionDualSet_iff] at hy_hat
  rcases hy_hat with ⟨hy_int, hy_feas_cone, hy_rec⟩
  have hex : ∃ x ∈ S, A x = b := by
    by_contra hnot
    rcases farkas_first hBX hBY hadj hF2 hF3 with ⟨hI, _⟩ | ⟨⟨y_hat, hy_dual, hy_neg⟩, _⟩
    · exact hnot hI
    · have hy_pos : 0 < B_Y y_hat b := by
        simpa only [LinearMap.BilinForm.neg_right, neg_lt_zero] using hy_neg
      have hex_lam : ∃ n : ℕ, (1 / ((n : ℝ) + 1)) • y_hat + y_star ∈ interior (T : Set Y) := by
        by_contra hno_n
        push Not at hno_n
        have hnot_T : ∀ n : ℕ, y_star + (1 / ((n : ℝ) + 1)) • y_hat ∉ interior (T : Set Y) := by
          intro n; rw [add_comm]; exact hno_n n
        exact not_mem_interior_of_forall_nat_add_inv_smul_not_mem hnot_T
          ((interior_interior (s := (T : Set Y))).symm ▸ hy_int)
      obtain ⟨n₀, hn₀⟩ := hex_lam
      set lam : ℝ := (n₀ : ℝ) + 1
      have hlam_pos : 0 < lam := by positivity
      set d : Y := y_hat + lam • y_star
      have hd_int : d ∈ interior (T : Set Y) := by
        have hd_eq : y_hat + lam • y_star = lam • ((1 / lam) • y_hat + y_star) := by
          rw [smul_add, smul_smul, mul_one_div_cancel hlam_pos.ne', one_smul, add_comm]
        have hopen : IsOpen ((fun z : Y ↦ lam • z) '' interior (T : Set Y)) :=
          (Homeomorph.smulOfNeZero lam hlam_pos.ne').isOpen_image.mpr isOpen_interior
        have hsub : (fun z : Y ↦ lam • z) '' interior (T : Set Y) ⊆ (T : Set Y) := by
          rintro _ ⟨z, hz, rfl⟩
          exact T.smul_mem hlam_pos.le (interior_subset hz)
        exact interior_maximal hsub hopen ⟨(1 / lam) • y_hat + y_star, hn₀, hd_eq.symm⟩
      have hd_T : d ∈ T := interior_subset hd_int
      have hd_rec : -A_adj d ∈ posDualCone B_X (S : Set X) := by
        have hdecomp : -A_adj d = -A_adj y_hat + lam • (-A_adj y_star) := by
          dsimp [d]; rw [map_add, map_smul]; module
        rw [hdecomp]
        exact (posDualCone B_X (S : Set X)).add_mem hy_dual
          ((posDualCone B_X (S : Set X)).smul_mem hlam_pos.le hy_rec)
      have hd_pos : 0 < B_Y d b := by
        dsimp [d]
        rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left]
        nlinarith
      have hdiv : ∀ k : ℕ, (((k : ℝ) * B_Y d b : ℝ) : EReal) ≤
          dualVal S T B_X B_Y A_adj b c := by
        intro k
        set y_k : Y := y_star + (k : ℝ) • d
        have hyk_feas : y_k ∈ dualFeasible S T B_X A_adj c := by
          refine ⟨T.add_mem (interior_subset hy_int) (T.smul_mem (Nat.cast_nonneg k) hd_T), ?_⟩
          have hdecomp : -A_adj y_k + c = (-A_adj y_star + c) + (k : ℝ) • (-A_adj d) := by
            dsimp [y_k]; rw [map_add, map_smul]; module
          rw [hdecomp]
          exact (posDualCone B_X (S : Set X)).add_mem hy_feas_cone
            ((posDualCone B_X (S : Set X)).smul_mem (Nat.cast_nonneg k) hd_rec)
        have hval_le : (((k : ℝ) * B_Y d b : ℝ) : EReal) ≤ (B_Y y_k b : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have hyk_eq : B_Y y_k b = B_Y y_star b + (k : ℝ) * B_Y d b := by
            dsimp [y_k]
            rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left]
          rw [hyk_eq]
          linarith
        rw [dualVal_eq_ineqDualOptVal S T hBX hBY A_adj b c]
        rw [dualFeasible_eq_ineqDualFeasible S T hBX A_adj c] at hyk_feas
        exact hval_le.trans (by
          simpa only [hBY.eq b y_k] using
            ProperCone.le_ineqDualOptVal_of_mem (p₂ := B_Y) (b := b) hyk_feas)
      rcases lt_top_iff_ne_top.mp hfin with hne_top
      lift dualVal S T B_X B_Y A_adj b c to ℝ using ⟨hne_top,
        (EReal.bot_lt_coe 0).trans_le (by simpa using hdiv 0) |>.ne'⟩ with v
      obtain ⟨k, hk⟩ := exists_nat_gt (v / B_Y d b)
      have hk_lt : v < (k : ℝ) * B_Y d b := (div_lt_iff₀ hd_pos).mp hk
      have hle_k := EReal.coe_le_coe_iff.mp (hdiv k)
      linarith
  obtain ⟨x_hat, hxS, hAx⟩ := hex
  exact ⟨x_hat, ⟨hxS, by simp [hAx]⟩, hAx⟩

/-- Specialization of `exists_primal_eq_of_strictRecessionDual` when `b ∈ posDualCone B_Y T` and
`strictRecessionDualSet S T B_X B_Y A_adj b c` is nonempty. -/
theorem exists_primal_eq_of_strictRecessionDual_of_mem_posDualCone
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hb : b ∈ posDualCone B_Y (T : Set Y))
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF3 : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hD : (strictRecessionDualSet S T B_X B_Y A_adj b c).Nonempty)
    (hfin : dualVal S T B_X B_Y A_adj b c < ⊤) :
    ∃ x_hat ∈ primalFeasible S T B_Y A b, A x_hat = b := by
  obtain ⟨y_star, hy⟩ := hD
  have hy_T : y_star ∈ T := interior_subset (mem_strictRecessionDualSet_iff.mp hy).1
  exact exists_primal_eq_of_strictRecessionDual hBX hBY hadj hF2 hF3
    ⟨y_star, hy, hBY.eq y_star b ▸ hb y_star hy_T⟩ hfin

/-- In a topological vector space `X`, if `B_X` is positive-definite and attains a minimum on
`coneImageShift A_adj T c`, there exists `x_star ∈ strictRecessionPrimalSet S T B_X B_Y A b c` with
`B_X c x_star ≤ 0`, and `⊥ < primalVal`, then there exists `y_hat ∈ dualFeasible S T B_X A_adj c`
satisfying `A_adj y_hat = c`. -/
theorem exists_dual_eq_of_strictRecessionPrimal
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3 : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : ∃ x_star ∈ strictRecessionPrimalSet S T B_X B_Y A b c, B_X c x_star ≤ 0)
    (hfin : (⊥ : EReal) < primalVal S T B_X B_Y A b c) :
    ∃ y_hat ∈ dualFeasible S T B_X A_adj c, A_adj y_hat = c := by
  obtain ⟨x_star, hx_hat, hx_nonpos⟩ := hP
  rw [mem_strictRecessionPrimalSet_iff] at hx_hat
  rcases hx_hat with ⟨hx_int, hx_feas_cone, hx_rec⟩
  have hex : ∃ y ∈ T, A_adj y = c := by
    by_contra hnot
    rcases farkas_second hBX hBY hadj hF2 hF3 with ⟨hI, _⟩ | ⟨⟨x_hat, hx_dual, hx_neg⟩, _⟩
    · exact hnot hI
    · have hex_lam : ∃ n : ℕ, (1 / ((n : ℝ) + 1)) • x_hat + x_star ∈ interior (S : Set X) := by
        by_contra hno_n
        push Not at hno_n
        have hnot_S : ∀ n : ℕ, x_star + (1 / ((n : ℝ) + 1)) • x_hat ∉ interior (S : Set X) := by
          intro n; rw [add_comm]; exact hno_n n
        exact not_mem_interior_of_forall_nat_add_inv_smul_not_mem hnot_S
          ((interior_interior (s := (S : Set X))).symm ▸ hx_int)
      obtain ⟨n₀, hn₀⟩ := hex_lam
      set lam : ℝ := (n₀ : ℝ) + 1
      have hlam_pos : 0 < lam := by positivity
      set d : X := x_hat + lam • x_star
      have hd_int : d ∈ interior (S : Set X) := by
        have hd_eq : x_hat + lam • x_star = lam • ((1 / lam) • x_hat + x_star) := by
          rw [smul_add, smul_smul, mul_one_div_cancel hlam_pos.ne', one_smul, add_comm]
        have hopen : IsOpen ((fun z : X ↦ lam • z) '' interior (S : Set X)) :=
          (Homeomorph.smulOfNeZero lam hlam_pos.ne').isOpen_image.mpr isOpen_interior
        have hsub : (fun z : X ↦ lam • z) '' interior (S : Set X) ⊆ (S : Set X) := by
          rintro _ ⟨z, hz, rfl⟩
          exact S.smul_mem hlam_pos.le (interior_subset hz)
        exact interior_maximal hsub hopen ⟨(1 / lam) • x_hat + x_star, hn₀, hd_eq.symm⟩
      have hd_S : d ∈ S := interior_subset hd_int
      have hd_rec : A d ∈ posDualCone B_Y (T : Set Y) := by
        have hdecomp : A d = A x_hat + lam • A x_star := by
          dsimp [d]; rw [map_add, map_smul]
        rw [hdecomp]
        exact (posDualCone B_Y (T : Set Y)).add_mem hx_dual
          ((posDualCone B_Y (T : Set Y)).smul_mem hlam_pos.le hx_rec)
      have hd_neg : B_X c d < 0 := by
        dsimp [d]
        rw [LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hBX.eq c x_hat]
        nlinarith
      have hdiv : ∀ k : ℕ, primalVal S T B_X B_Y A b c ≤
          (((k : ℝ) * B_X c d : ℝ) : EReal) := by
        intro k
        set x_k : X := x_star + (k : ℝ) • d
        have hxk_feas : x_k ∈ primalFeasible S T B_Y A b := by
          refine ⟨S.add_mem (interior_subset hx_int) (S.smul_mem (Nat.cast_nonneg k) hd_S), ?_⟩
          have hdecomp : A x_k - b = (A x_star - b) + (k : ℝ) • A d := by
            dsimp [x_k]; rw [map_add, map_smul]; module
          rw [hdecomp]
          exact (posDualCone B_Y (T : Set Y)).add_mem hx_feas_cone
            ((posDualCone B_Y (T : Set Y)).smul_mem (Nat.cast_nonneg k) hd_rec)
        have hval_le : (B_X c x_k : EReal) ≤ (((k : ℝ) * B_X c d : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have hxk_eq : B_X c x_k = B_X c x_star + (k : ℝ) * B_X c d := by
            dsimp [x_k]
            rw [LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right]
          rw [hxk_eq]
          linarith
        rw [primalVal_eq_ineqPrimalOptVal S T hBX hBY A b c]
        rw [primalFeasible_eq_ineqPrimalFeasible S T hBY A b] at hxk_feas
        have hle_opt : ProperCone.ineqPrimalOptVal (S : Set X) (T : Set Y) B_X B_Y A b c ≤
            (B_X x_k c : EReal) :=
          ProperCone.ineqPrimalOptVal_le_of_mem hxk_feas
        rw [hBX.eq x_k c] at hle_opt
        exact hle_opt.trans hval_le
      rcases bot_lt_iff_ne_bot.mp hfin with hne_bot
      lift primalVal S T B_X B_Y A b c to ℝ using ⟨
        (hdiv 0).trans_lt (by simp) |>.ne, hne_bot⟩ with v
      obtain ⟨k, hk⟩ := exists_nat_gt ((-v) / (-B_X c d))
      have hpos : 0 < -B_X c d := neg_pos.mpr hd_neg
      have hk_lt : -v < (k : ℝ) * (-B_X c d) := (div_lt_iff₀ hpos).mp hk
      have hle_k := EReal.coe_le_coe_iff.mp (hdiv k)
      have hneg_eq : (k : ℝ) * (-B_X c d) = -((k : ℝ) * B_X c d) := by ring
      linarith
  obtain ⟨y_hat, hyT, hAy⟩ := hex
  exact ⟨y_hat, ⟨hyT, by simp [hAy]⟩, hAy⟩

/-- Specialization of `exists_dual_eq_of_strictRecessionPrimal` when `-c ∈ posDualCone B_X S` and
`strictRecessionPrimalSet S T B_X B_Y A b c` is nonempty. -/
theorem exists_dual_eq_of_strictRecessionPrimal_of_neg_mem_posDualCone
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hc : -c ∈ posDualCone B_X (S : Set X))
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3 : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (strictRecessionPrimalSet S T B_X B_Y A b c).Nonempty)
    (hfin : (⊥ : EReal) < primalVal S T B_X B_Y A b c) :
    ∃ y_hat ∈ dualFeasible S T B_X A_adj c, A_adj y_hat = c := by
  obtain ⟨x_star, hx⟩ := hP
  have hx_S : x_star ∈ S := interior_subset (mem_strictRecessionPrimalSet_iff.mp hx).1
  have hle : B_X c x_star ≤ 0 := by
    have h0 := hc x_star hx_S
    rw [LinearMap.BilinForm.neg_left] at h0
    linarith
  exact exists_dual_eq_of_strictRecessionPrimal hBX hBY hadj hF2 hF3 ⟨x_star, hx, hle⟩ hfin

/-- Strong duality from primal and dual strict interior recession elements: if `B_Y` and `B_X` are
positive-definite and attain minima on `coneImageShift A S b` and `coneImageShift A_adj T c`,
`∃ x_star ∈ strictRecessionPrimalSet ..., B_X c x_star ≤ 0`,
`∃ y_star ∈ strictRecessionDualSet ..., 0 ≤ B_Y y_star b`, `⊥ < primalVal`, and `dualVal < ⊤`,
then `primalVal = dualVal` and there exist optimal solutions `x_hat` and `y_hat` satisfying
`A x_hat = b` and `A_adj y_hat = c`. -/
theorem strong_duality_of_strictRecession
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2Y : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF2X : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3Y : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hF3X : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : ∃ x_star ∈ strictRecessionPrimalSet S T B_X B_Y A b c, B_X c x_star ≤ 0)
    (hD : ∃ y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c, 0 ≤ B_Y y_star b)
    (hP_bot : (⊥ : EReal) < primalVal S T B_X B_Y A b c)
    (hD_top : dualVal S T B_X B_Y A_adj b c < ⊤) :
    primalVal S T B_X B_Y A b c = dualVal S T B_X B_Y A_adj b c ∧
      ∃ x_hat ∈ primalOptimalSet S T B_X B_Y A b c,
      ∃ y_hat ∈ dualOptimalSet S T B_X B_Y A_adj b c,
        A x_hat = b ∧ A_adj y_hat = c := by
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_strictRecessionDual hBX hBY hadj hF2Y hF3Y hD hD_top
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_strictRecessionPrimal hBX hBY hadj hF2X hF3X hP hP_bot
  obtain ⟨hxOpt, hyOpt, hval⟩ :=
    mem_optimalSet_and_val_eq_of_eq hBX hBY hadj hxP.1 hyD.1 hAx hAy
  exact ⟨hval, x_hat, hxOpt, y_hat, hyOpt, hAx, hAy⟩

/-- Dual strict-recession emptiness characterization: if `B_Y` is positive-definite and attains a
minimum on `coneImageShift A S b`, `dualVal < ⊤`, and `A x = b` has no solution in `S`, then no
`y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c` satisfies `0 ≤ B_Y y_star b`. -/
theorem strictRecessionDualSet_nonneg_eq_empty_of_not_exists_eq
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF3 : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hfin : dualVal S T B_X B_Y A_adj b c < ⊤)
    (hno : ¬ ∃ x ∈ S, A x = b) :
    {y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c | 0 ≤ B_Y y_star b} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun y_star ⟨hy_hat, hy_nn⟩ ↦ ?_
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_strictRecessionDual hBX hBY hadj hF2 hF3 ⟨y_star, hy_hat, hy_nn⟩ hfin
  exact hno ⟨x_hat, hxP.1, hAx⟩

/-- Primal strict-recession emptiness characterization: if `B_X` is positive-definite and attains a
minimum on `coneImageShift A_adj T c`, `⊥ < primalVal`, and `A_adj y = c` has no solution in `T`,
then no `x_star ∈ strictRecessionPrimalSet S T B_X B_Y A b c` satisfies `B_X c x_star ≤ 0`. -/
theorem strictRecessionPrimalSet_nonpos_eq_empty_of_not_exists_eq
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3 : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hfin : (⊥ : EReal) < primalVal S T B_X B_Y A b c)
    (hno : ¬ ∃ y ∈ T, A_adj y = c) :
    {x_star ∈ strictRecessionPrimalSet S T B_X B_Y A b c | B_X c x_star ≤ 0} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x_star ⟨hx_hat, hx_np⟩ ↦ ?_
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_strictRecessionPrimal hBX hBY hadj hF2 hF3 ⟨x_star, hx_hat, hx_np⟩ hfin
  exact hno ⟨y_hat, hyD.1, hAy⟩

end RecessionDuality

section Section1SlaterAndMaxVariants

/-- Dual Slater zero-gap theorem in complete real Hilbert spaces: if `S` is a proper cone in `E`,
`A : E →L[ℝ] F` maps into `F`, and there exists `y_star : F` with `c - A.adjoint y_star` in the
interior of the inner dual cone `S^*`, then `S.dualOptVal A b c = S.primalOptVal A b c` in
`EReal`. -/
theorem sdp_slater_optVal_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {S : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hSlater : ∃ y_star : F,
      c - A.adjoint y_star ∈ interior (ProperCone.innerDual (S : Set E) : Set E)) :
    S.dualOptVal A b c = S.primalOptVal A b c :=
  (ProperCone.hasDualSlater_iff.mpr hSlater).dualOptVal_eq_primalOptVal

/-- Dual Slater strong duality with primal attainment in complete real Hilbert spaces: if `S` is a
proper cone in `E`, `A : E →L[ℝ] F` maps into `F`, `∃ y_star, c - A.adjoint y_star ∈ interior S^*`,
and `S.primalFeasible A b` is nonempty, then `S.dualOptVal A b c = S.primalOptVal A b c` and there
exists an optimal feasible `x_star ∈ S` with `A x_star = b`. -/
theorem sdp_slater_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {S : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hSlater : ∃ y_star : F,
      c - A.adjoint y_star ∈ interior (ProperCone.innerDual (S : Set E) : Set E))
    (hP : (S.primalFeasible A b).Nonempty) :
    S.dualOptVal A b c = S.primalOptVal A b c ∧
      ∃ x_star ∈ S, A x_star = b ∧ S.IsPrimalOptimal A b c x_star := by
  have hD : S.HasDualSlater A c := ProperCone.hasDualSlater_iff.mpr hSlater
  obtain ⟨x_star, hxOpt, _⟩ := hD.exists_isPrimalOptimal_of_primalFeasible_nonempty hP
  exact ⟨hD.dualOptVal_eq_primalOptVal, x_star, hxOpt.1.1, hxOpt.1.2, hxOpt⟩

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]

omit [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X] in
/-- Maximum-attainment variant of `exists_primal_eq_of_dualOptimal_mem_interior`: if `B_Y` is
positive-definite and attains a maximum on `coneImageShift A S b`, and the dual problem admits an
optimal solution in `interior T`, then `∃ x_hat ∈ primalFeasible S T B_Y A b, A x_hat = b`. -/
theorem exists_primal_eq_of_dualOptimal_mem_interior_of_attainsMax
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hmax : AttainsMaxBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hD : (dualOptimalSet S T B_X B_Y A_adj b c ∩ interior (T : Set Y)).Nonempty) :
    ∃ x_hat ∈ primalFeasible S T B_Y A b, A x_hat = b :=
  exists_primal_eq_of_dualOptimal_mem_interior hBX hBY hadj hF2
    (attainsMinBilinOn_of_attainsMaxBilinOn hBY A b hF2 hmax) hD

omit [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y] in
/-- Maximum-attainment variant of `exists_dual_eq_of_primalOptimal_mem_interior`: if `B_X` is
positive-definite and attains a maximum on `coneImageShift A_adj T c`, and the primal problem
admits an optimal solution in `interior S`, then
`∃ y_hat ∈ dualFeasible S T B_X A_adj c, A_adj y_hat = c`. -/
theorem exists_dual_eq_of_primalOptimal_mem_interior_of_attainsMax
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hmax : AttainsMaxBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (primalOptimalSet S T B_X B_Y A b c ∩ interior (S : Set X)).Nonempty) :
    ∃ y_hat ∈ dualFeasible S T B_X A_adj c, A_adj y_hat = c :=
  exists_dual_eq_of_primalOptimal_mem_interior hBX hBY hadj hF2
    (attainsMinBilinOn_of_attainsMaxBilinOn hBX A_adj c hF2 hmax) hP

/-- Strong duality from interior optimal solutions when `B_Y` attains a maximum on
`coneImageShift A S b` and `B_X` attains a minimum on `coneImageShift A_adj T c`. -/
theorem strong_duality_of_interior_optimal_of_attainsMax_min
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2Y : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF2X : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hmaxY : AttainsMaxBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hF3X : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (primalOptimalSet S T B_X B_Y A b c ∩ interior (S : Set X)).Nonempty)
    (hD : (dualOptimalSet S T B_X B_Y A_adj b c ∩ interior (T : Set Y)).Nonempty) :
    primalVal S T B_X B_Y A b c = dualVal S T B_X B_Y A_adj b c ∧
      ∃ x_hat ∈ primalOptimalSet S T B_X B_Y A b c,
      ∃ y_hat ∈ dualOptimalSet S T B_X B_Y A_adj b c,
        A x_hat = b ∧ A_adj y_hat = c := by
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_dualOptimal_mem_interior_of_attainsMax hBX hBY hadj hF2Y hmaxY hD
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_primalOptimal_mem_interior hBX hBY hadj hF2X hF3X hP
  obtain ⟨hxOpt, hyOpt, hval⟩ :=
    mem_optimalSet_and_val_eq_of_eq hBX hBY hadj hxP.1 hyD.1 hAx hAy
  exact ⟨hval, x_hat, hxOpt, y_hat, hyOpt, hAx, hAy⟩

/-- Strong duality from interior optimal solutions when `B_Y` attains a minimum on
`coneImageShift A S b` and `B_X` attains a maximum on `coneImageShift A_adj T c`. -/
theorem strong_duality_of_interior_optimal_of_attainsMin_max
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2Y : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF2X : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3Y : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hmaxX : AttainsMaxBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (primalOptimalSet S T B_X B_Y A b c ∩ interior (S : Set X)).Nonempty)
    (hD : (dualOptimalSet S T B_X B_Y A_adj b c ∩ interior (T : Set Y)).Nonempty) :
    primalVal S T B_X B_Y A b c = dualVal S T B_X B_Y A_adj b c ∧
      ∃ x_hat ∈ primalOptimalSet S T B_X B_Y A b c,
      ∃ y_hat ∈ dualOptimalSet S T B_X B_Y A_adj b c,
        A x_hat = b ∧ A_adj y_hat = c := by
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_dualOptimal_mem_interior hBX hBY hadj hF2Y hF3Y hD
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_primalOptimal_mem_interior_of_attainsMax hBX hBY hadj hF2X hmaxX hP
  obtain ⟨hxOpt, hyOpt, hval⟩ :=
    mem_optimalSet_and_val_eq_of_eq hBX hBY hadj hxP.1 hyD.1 hAx hAy
  exact ⟨hval, x_hat, hxOpt, y_hat, hyOpt, hAx, hAy⟩

/-- Strong duality from interior optimal solutions when both `B_Y` and `B_X` attain maxima on
`coneImageShift A S b` and `coneImageShift A_adj T c`. -/
theorem strong_duality_of_interior_optimal_of_attainsMax_max
    {S : PointedCone ℝ X} {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} {c : X}
    (hF2Y : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF2X : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hmaxY : AttainsMaxBilinOn B_Y (coneImageShift A (S : Set X) b))
    (hmaxX : AttainsMaxBilinOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hP : (primalOptimalSet S T B_X B_Y A b c ∩ interior (S : Set X)).Nonempty)
    (hD : (dualOptimalSet S T B_X B_Y A_adj b c ∩ interior (T : Set Y)).Nonempty) :
    primalVal S T B_X B_Y A b c = dualVal S T B_X B_Y A_adj b c ∧
      ∃ x_hat ∈ primalOptimalSet S T B_X B_Y A b c,
      ∃ y_hat ∈ dualOptimalSet S T B_X B_Y A_adj b c,
        A x_hat = b ∧ A_adj y_hat = c := by
  obtain ⟨x_hat, hxP, hAx⟩ :=
    exists_primal_eq_of_dualOptimal_mem_interior_of_attainsMax hBX hBY hadj hF2Y hmaxY hD
  obtain ⟨y_hat, hyD, hAy⟩ :=
    exists_dual_eq_of_primalOptimal_mem_interior_of_attainsMax hBX hBY hadj hF2X hmaxX hP
  obtain ⟨hxOpt, hyOpt, hval⟩ :=
    mem_optimalSet_and_val_eq_of_eq hBX hBY hadj hxP.1 hyD.1 hAx hAy
  exact ⟨hval, x_hat, hxOpt, y_hat, hyOpt, hAx, hAy⟩

end Section1SlaterAndMaxVariants

section ErrataAndWitnesses

/-- Counterexample showing that dual strict feasibility alone does not guarantee primal attainment
when the primal feasible set is empty: on `EuclideanSpace ℝ (Fin 1)` with
`S = T = ProperCone.nonnegOrthant (Fin 1)`, `A = 0`, `b = 1`, and `c = 1`, there exists
`y_star ∈ T` with `y_star ∈ ProperCone.innerDual (T : Set _)` and
`c - A.adjoint y_star ∈ interior (ProperCone.innerDual (S : Set _) : Set _)`, and
`S.dualOptVal A b c = S.primalOptVal A b c` in `EReal`, yet `S.primalFeasible A b = ∅` and no
`x_star ∈ S` satisfies `A x_star = b`. -/
theorem errata_section1_slater_attainment_counterexample :
    ∃ (S T : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b c : EuclideanSpace ℝ (Fin 1)),
      (∃ y_star ∈ T, y_star ∈ ProperCone.innerDual (T : Set (EuclideanSpace ℝ (Fin 1))) ∧
        c - A.adjoint y_star ∈
          interior (ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1))) :
            Set (EuclideanSpace ℝ (Fin 1)))) ∧
      S.dualOptVal A b c = S.primalOptVal A b c ∧
      S.primalFeasible A b = ∅ ∧
      ¬ ∃ x_star ∈ S, A x_star = b := by
  let S : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)) := ProperCone.nonnegOrthant (Fin 1)
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  let v1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hv1_mem : v1 ∈ S := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i; simp [v1]
  have hv1_dual : v1 ∈ ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1))) := by
    rwa [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq]
  have hv1_int :
      v1 - A.adjoint v1 ∈
        interior (ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq, map_zero, zero_apply,
      sub_zero, ProperCone.mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i; simp [v1]
  have hno : ¬ ∃ x_star ∈ S, A x_star = v1 := by
    rintro ⟨x_star, _, hx⟩
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hx
    simp [A, v1] at h0
  have hemp : S.primalFeasible A v1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hAx⟩ ↦ hno ⟨x, hxS, hAx⟩
  exact ⟨S, S, A, v1, v1, ⟨v1, hv1_mem, hv1_dual, hv1_int⟩,
    sdp_slater_optVal_eq ⟨v1, hv1_int⟩, hemp, hno⟩

/-- Counterexample showing that restricting `y ∈ T` in `(D^*)` (`main.tex` line 110) for a proper
polyhedral cone `T` while `(P^*)` (`main.tex` line 102) has equality constraint `A x = b` violates
`val(P^*) = val(D^*)` even when `(P^*)` is feasible and dual strict feasibility holds: on
`EuclideanSpace ℝ (Fin 1)` with `S = T = ProperCone.nonnegOrthant (Fin 1)`, `A = -id`, `b = -1`,
and `c = 1`, `S.primalFeasible A b` is nonempty with `S.primalOptVal A b c = 1` and `y_star = 1`
lies in `T ∩ T^*` with `c - A.adjoint y_star = 2 ∈ interior S^*`, whereas the `T`-restricted dual
supremum equals `0 ≠ 1`. -/
theorem errata_section1_cone_restricted_dual_counterexample :
    ∃ (S T : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b c : EuclideanSpace ℝ (Fin 1)),
      (S.primalFeasible A b).Nonempty ∧
      (∃ y_star ∈ T, y_star ∈ ProperCone.innerDual (T : Set (EuclideanSpace ℝ (Fin 1))) ∧
        c - A.adjoint y_star ∈
          interior (ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1))) :
            Set (EuclideanSpace ℝ (Fin 1)))) ∧
      sSup ((fun y : EuclideanSpace ℝ (Fin 1) ↦ (inner ℝ b y : EReal)) ''
        {y | y ∈ T ∧ c - A.adjoint y ∈
          ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1)))}) ≠
        S.primalOptVal A b c := by
  let S : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)) := ProperCone.nonnegOrthant (Fin 1)
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let v1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hv1_mem : v1 ∈ S := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i; simp [v1]
  have hv1_dual : v1 ∈ ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1))) := by
    rwa [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq]
  have hv1_feas : v1 ∈ S.primalFeasible A (-v1) :=
    ProperCone.mem_primalFeasible_iff.mpr ⟨hv1_mem, by simp [A]⟩
  have hv1_int :
      v1 - A.adjoint v1 ∈
        interior (ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq, map_neg,
      ContinuousLinearMap.adjoint_id, neg_apply, ContinuousLinearMap.id_apply,
      sub_neg_eq_add, ProperCone.mem_interior_nonnegOrthant_iff]
    intro i; fin_cases i; simp [v1]
  have hv1_inner : inner ℝ v1 v1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
    simp [v1]
  have hv1_opt : S.IsPrimalOptimal A (-v1) v1 v1 := by
    rw [ProperCone.isPrimalOptimal_iff]
    refine ⟨hv1_feas, fun x' hx' ↦ ?_⟩
    have hx'_eq : x' = v1 := by
      have hAx := (ProperCone.mem_primalFeasible_iff.mp hx').2
      simp only [A, neg_apply, ContinuousLinearMap.id_apply, neg_inj] at hAx
      exact hAx
    rw [hx'_eq]
  have hP_val : S.primalOptVal A (-v1) v1 = (1 : EReal) := by
    rw [(ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hv1_opt).2, hv1_inner]
    rfl
  have hD_le : sSup ((fun y : EuclideanSpace ℝ (Fin 1) ↦ (inner ℝ (-v1) y : EReal)) ''
      {y | y ∈ S ∧ v1 - A.adjoint y ∈
        ProperCone.innerDual (S : Set (EuclideanSpace ℝ (Fin 1)))}) ≤ (0 : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨y, ⟨hyS, _⟩, rfl⟩
    have hy0 : 0 ≤ y 0 := (ProperCone.mem_nonnegOrthant_iff.mp hyS) 0
    have hinner_nonpos : inner ℝ (-v1) y ≤ 0 := by
      rw [inner_neg_left, neg_nonpos, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, v1, hy0]
    exact EReal.coe_le_coe_iff.mpr hinner_nonpos
  refine ⟨S, S, A, -v1, v1, ⟨v1, hv1_feas⟩, ⟨v1, hv1_mem, hv1_dual, hv1_int⟩, ?_⟩
  intro heq
  rw [hP_val] at heq
  have h01 : (1 : EReal) ≤ (0 : EReal) := heq ▸ hD_le
  exact not_lt_of_ge h01 (by norm_num)

private noncomputable def euclidBilinMain (d : ℕ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun x :=
    { toFun := fun y ↦ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x y
      map_add' := fun y z ↦ inner_add_right x y z
      map_smul' := fun r y ↦ by simp [inner_smul_right] }
  map_add' x y := by ext z; simp [inner_add_left]
  map_smul' r x := by ext z; simp [inner_smul_left]

private lemma isSymm_euclidBilinMain (d : ℕ) : (euclidBilinMain d).IsSymm :=
  ⟨fun x y ↦ (real_inner_comm x y).symm⟩

private lemma posDef_euclidBilinMain (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsBilinPosDefOn (euclidBilinMain d) K := fun z _ hz ↦ by
  simp only [euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)

private lemma isComplementCone_nonnegOrthant (d : ℕ) :
    IsComplementCone
      ((ProperCone.nonnegOrthant (Fin d)).toPointedCone : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx r hr hrx
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [zero_smul] at hrx
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hrx
    by_cases hd : d = 0
    · subst hd
      apply hx
      have huniv : ((ProperCone.nonnegOrthant (Fin 0)).toPointedCone :
          Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by ext z; simp
      rw [huniv, interior_univ]; exact Set.mem_univ _
    · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      let z : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then -(ε / 2) else 0)
      have hz_norm : ‖z‖ < ε := by
        have hsq : ‖z‖ ^ 2 = (ε / 2) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [z, hi])
            (fun h ↦ False.elim (h (Finset.mem_univ i₀)))).trans ?_
          simp [z, Real.norm_eq_abs, abs_of_pos hε_pos]
        have hlt : ‖z‖ ^ 2 < ε ^ 2 := by rw [hsq]; nlinarith
        exact (sq_lt_sq₀ (norm_nonneg z) hε_pos.le).mp hlt
      have hz_mem := interior_subset (hball (mem_ball_zero_iff.mpr hz_norm))
      have hi0 := hz_mem i₀
      simp only [z, ↓reduceIte] at hi0
      linarith
  · apply hx
    have hopen : IsOpen ((fun z : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • z) ''
        interior ((ProperCone.nonnegOrthant (Fin d)).toPointedCone :
          Set (EuclideanSpace ℝ (Fin d)))) :=
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne')).isOpen_image.mpr isOpen_interior
    have hsub : (fun z : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • z) ''
        interior ((ProperCone.nonnegOrthant (Fin d)).toPointedCone :
          Set (EuclideanSpace ℝ (Fin d))) ⊆
        ((ProperCone.nonnegOrthant (Fin d)).toPointedCone : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ((ProperCone.nonnegOrthant (Fin d)).toPointedCone).smul_mem
        (inv_nonneg.mpr hr_pos.le) (interior_subset hz)
    have hxeq : x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    rw [hxeq]
    exact interior_maximal hsub hopen ⟨r • x, hrx, rfl⟩

/-- Counterexample showing that nonemptiness of `strictRecessionPrimalSet` and
`strictRecessionDualSet` without sign conditions on `B_X c x_star` and `B_Y y_star b` does not
imply solvability of `A x = b` or `A_adj y = c`: on `EuclideanSpace ℝ (Fin 1)` with
`S = T = (ProperCone.nonnegOrthant (Fin 1)).toPointedCone`, standard inner product, `A = 0`,
`b = -1`, and `c = 1`, cone solidity, positive-definiteness, minimum attainment, complement-cone
scaling, nonemptiness of `strictRecessionPrimalSet`, `strictRecessionDualSet`,
`finitePrimalFeasible \ strictRecessionPrimalSet`, and
`finiteDualFeasible \ strictRecessionDualSet`, and finiteness of `primalVal` and `dualVal` all
hold, yet neither `A x = b` nor `A_adj y = c` admits a solution. -/
theorem errata_theorem38_theorem39_theorem22_counterexample :
    ∃ (S : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)))
      (T : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)))
      (B_X : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1)))
      (B_Y : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (A_adj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (b c : EuclideanSpace ℝ (Fin 1)),
      B_X.IsSymm ∧ B_Y.IsSymm ∧
      (∀ x y, B_Y (A x) y = B_X x (A_adj y)) ∧
      IsSolidConePair S T ∧
      IsBilinPosDefOn B_Y (coneImageShift A (S : Set _) b) ∧
      IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set _) c) ∧
      AttainsMinBilinOn B_Y (coneImageShift A (S : Set _) b) ∧
      AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set _) c) ∧
      IsComplementCone (S : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsComplementCone (T : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (strictRecessionPrimalSet S T B_X B_Y A b c).Nonempty ∧
      (strictRecessionDualSet S T B_X B_Y A_adj b c).Nonempty ∧
      (finitePrimalFeasible S T B_X B_Y A b c \
        strictRecessionPrimalSet S T B_X B_Y A b c).Nonempty ∧
      (finiteDualFeasible S T B_X B_Y A_adj b c \
        strictRecessionDualSet S T B_X B_Y A_adj b c).Nonempty ∧
      (⊥ : EReal) < primalVal S T B_X B_Y A b c ∧
      primalVal S T B_X B_Y A b c < ⊤ ∧
      (⊥ : EReal) < dualVal S T B_X B_Y A_adj b c ∧
      dualVal S T B_X B_Y A_adj b c < ⊤ ∧
      (¬ ∃ x ∈ S, A x = b) ∧
      (¬ ∃ y ∈ T, A_adj y = c) := by
  let S : PointedCone ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (ProperCone.nonnegOrthant (Fin 1)).toPointedCone
  let B := euclidBilinMain 1
  let A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx1_int : x1 ∈ interior (S : Set (EuclideanSpace ℝ (Fin 1))) := by
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {z | 0 < z 0}
    have hV_open : IsOpen V := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have hV_sub : V ⊆ (S : Set (EuclideanSpace ℝ (Fin 1))) := fun z hz i ↦ by
      fin_cases i; exact le_of_lt hz
    exact interior_maximal hV_sub hV_open (by simp [V, x1])
  have hS_solid : IsSolidConePair S S := ⟨⟨x1, hx1_int⟩, ⟨x1, hx1_int⟩⟩
  have h0_not_int :
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ interior (S : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -(ε / 2))
    have hz_norm : ‖z‖ < ε := by
      have hnz : ‖z‖ = ε / 2 := by
        rw [PiLp.norm_eq_of_L2]
        simp only [Fin.sum_univ_one, z, Real.norm_eq_abs, abs_neg, abs_div, Nat.abs_ofNat,
          abs_of_pos hε]
        exact Real.sqrt_sq (by positivity)
      linarith
    have hzS := interior_subset (hball (mem_ball_zero_iff.mpr hz_norm))
    have hz0 := hzS 0
    simp only [z] at hz0
    linarith
  have hb_dual : -b ∈ posDualCone B (S : Set (EuclideanSpace ℝ (Fin 1))) := fun z hz ↦ by
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.neg_apply, b]
    have hz0 := hz 0
    linarith
  have hc_dual : c ∈ posDualCone B (S : Set (EuclideanSpace ℝ (Fin 1))) := fun z hz ↦ by
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, c]
    have hz0 := hz 0
    linarith
  have hx1_rec : x1 ∈ strictRecessionPrimalSet S S B B A b c := by
    rw [mem_strictRecessionPrimalSet_iff]
    exact ⟨hx1_int, by simpa [A] using hb_dual, by simp [A]⟩
  have hy1_rec : x1 ∈ strictRecessionDualSet S S B B A b c := by
    rw [mem_strictRecessionDualSet_iff]
    exact ⟨hx1_int, by simpa [A] using hc_dual, by simp [A]⟩
  have hx0_diff : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      finitePrimalFeasible S S B B A b c \ strictRecessionPrimalSet S S B B A b c := by
    refine ⟨?_, fun hx ↦ h0_not_int (mem_strictRecessionPrimalSet_iff.mp hx).1⟩
    rw [mem_finitePrimalFeasible_iff, mem_primalFeasible_iff]
    exact ⟨S.zero_mem, by simpa [A] using hb_dual⟩
  have hy0_diff : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      finiteDualFeasible S S B B A b c \ strictRecessionDualSet S S B B A b c := by
    refine ⟨?_, fun hy ↦ h0_not_int (mem_strictRecessionDualSet_iff.mp hy).1⟩
    rw [mem_finiteDualFeasible_iff, mem_dualFeasible_iff]
    exact ⟨S.zero_mem, by simpa [A] using hc_dual⟩
  have hx0_opt : (0 : EuclideanSpace ℝ (Fin 1)) ∈ primalOptimalSet S S B B A b c := by
    refine ⟨⟨S.zero_mem, by simpa [A] using hb_dual⟩, fun x' hx' ↦ ?_⟩
    rw [LinearMap.BilinForm.zero_right]
    exact hc_dual x' hx'.1
  have hy0_opt : (0 : EuclideanSpace ℝ (Fin 1)) ∈ dualOptimalSet S S B B A b c := by
    refine ⟨⟨S.zero_mem, by simpa [A] using hc_dual⟩, fun y' hy' ↦ ?_⟩
    rw [LinearMap.BilinForm.zero_left, (isSymm_euclidBilinMain 1).eq y' b]
    have hnn := hb_dual y' hy'.1
    rw [LinearMap.BilinForm.neg_left] at hnn
    linarith
  have hP_val : primalVal S S B B A b c = (0 : EReal) := by
    rw [primalVal_eq_of_mem_primalOptimalSet (isSymm_euclidBilinMain 1)
      (isSymm_euclidBilinMain 1) hx0_opt, LinearMap.BilinForm.zero_right]
    rfl
  have hD_val : dualVal S S B B A b c = (0 : EReal) := by
    rw [dualVal_eq_of_mem_dualOptimalSet (isSymm_euclidBilinMain 1)
      (isSymm_euclidBilinMain 1) hy0_opt, LinearMap.BilinForm.zero_left]
    rfl
  refine ⟨S, S, B, B, A, A, b, c, isSymm_euclidBilinMain 1, isSymm_euclidBilinMain 1,
    fun x y ↦ by simp [A], hS_solid, posDef_euclidBilinMain 1 _, posDef_euclidBilinMain 1 _,
    ⟨-b, ⟨0, S.zero_mem, by simp [A]⟩, fun z ⟨x, _, hx⟩ ↦ by
      rw [← hx]; simp [A]⟩,
    ⟨-c, ⟨0, S.zero_mem, by simp [A]⟩, fun w ⟨y, _, hy⟩ ↦ by
      rw [← hy]; simp [A]⟩,
    isComplementCone_nonnegOrthant 1, isComplementCone_nonnegOrthant 1,
    ⟨x1, hx1_rec⟩, ⟨x1, hy1_rec⟩, ⟨0, hx0_diff⟩, ⟨0, hy0_diff⟩,
    by rw [hP_val]; exact EReal.bot_lt_coe 0,
    by rw [hP_val]; exact EReal.coe_lt_top 0,
    by rw [hD_val]; exact EReal.bot_lt_coe 0,
    by rw [hD_val]; exact EReal.coe_lt_top 0,
    ?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
    simp [A, b] at h0
  · rintro ⟨y, _, hy⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hy
    simp [A, c] at h0

/-- Joint non-vacuity witness for `strong_duality_of_strictRecession` on
`EuclideanSpace ℝ (Fin 2)` with the nontrivial self-adjoint operator
`A (x₀, x₁) = (x₀ - x₁, x₁ - x₀)` (`A ≠ 0`). -/
theorem exists_joint_witness_strictRecession :
    ∃ (S : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (B_X : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (B_Y : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (A_adj : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b c : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ B_X.IsSymm ∧ B_Y.IsSymm ∧
      (∀ x y, B_Y (A x) y = B_X x (A_adj y)) ∧
      IsSolidConePair S T ∧
      IsBilinPosDefOn B_Y (coneImageShift A (S : Set _) b) ∧
      IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set _) c) ∧
      AttainsMinBilinOn B_Y (coneImageShift A (S : Set _) b) ∧
      AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set _) c) ∧
      IsComplementCone (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsComplementCone (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∃ x_star ∈ strictRecessionPrimalSet S T B_X B_Y A b c, B_X c x_star ≤ 0) ∧
      (∃ y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c, 0 ≤ B_Y y_star b) ∧
      (⊥ : EReal) < primalVal S T B_X B_Y A b c ∧
      dualVal S T B_X B_Y A_adj b c < ⊤ := by
  let S : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
  let B := euclidBilinMain 2
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 - x 1, x 1 - x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hx1_int : x1 ∈ interior (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
    have hV_sub : V ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun z hz i ↦ by
      fin_cases i
      · exact le_of_lt hz.1
      · exact le_of_lt hz.2
    exact interior_maximal hV_sub hV_open (by simp [V, x1])
  have hAx1 : A x1 = 0 := by ext i; fin_cases i <;> simp [A, x1]
  have hAne : A ≠ 0 := by
    intro h0
    have hv := congrArg (fun f ↦ (f (WithLp.toLp 2 ![1, 0])) 0) h0
    simp [A] at hv
  have hadj : ∀ x y, B (A x) y = B x (A y) := fun x y ↦ by
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, A]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ coneImageShift A (S : Set _) 0 :=
    ⟨0, S.zero_mem, by simp⟩
  have hmin0 : AttainsMinBilinOn B (coneImageShift A (S : Set _) 0) := by
    refine ⟨0, h0_mem, fun z _ ↦ ?_⟩
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, inner_zero_left,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hP_rec : x1 ∈ strictRecessionPrimalSet S S B B A 0 0 := by
    rw [mem_strictRecessionPrimalSet_iff]
    exact ⟨hx1_int, by simp [hAx1], by simp [hAx1]⟩
  have hD_rec : x1 ∈ strictRecessionDualSet S S B B A 0 0 := by
    rw [mem_strictRecessionDualSet_iff]
    exact ⟨hx1_int, by simp [hAx1], by simp [hAx1]⟩
  have hP_bot : (⊥ : EReal) < primalVal S S B B A 0 0 := by
    have hfeas0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ primalFeasible S S B A 0 :=
      ⟨S.zero_mem, by simp⟩
    have hval0 : primalVal S S B B A 0 0 = (0 : EReal) := by
      rw [primalVal_def]
      refine le_antisymm (sInf_le ⟨0, hfeas0, by simp⟩) (le_sInf ?_)
      rintro _ ⟨x, _, rfl⟩
      simp
    rw [hval0]
    exact EReal.bot_lt_coe 0
  have hD_top : dualVal S S B B A 0 0 < ⊤ := by
    have hval0 : dualVal S S B B A 0 0 = (0 : EReal) := by
      rw [dualVal_def]
      refine le_antisymm (sSup_le ?_) (le_sSup ⟨0, ⟨S.zero_mem, by simp⟩, by simp⟩)
      rintro _ ⟨y, _, rfl⟩
      simp
    rw [hval0]
    exact EReal.coe_lt_top 0
  exact ⟨S, S, B, B, A, A, 0, 0, hAne, isSymm_euclidBilinMain 2, isSymm_euclidBilinMain 2,
    hadj, ⟨⟨x1, hx1_int⟩, ⟨x1, hx1_int⟩⟩, posDef_euclidBilinMain 2 _, posDef_euclidBilinMain 2 _,
    hmin0, hmin0, isComplementCone_nonnegOrthant 2, isComplementCone_nonnegOrthant 2,
    ⟨x1, hP_rec, by simp⟩, ⟨x1, hD_rec, by simp⟩, hP_bot, hD_top⟩

/-- Joint non-vacuity witness for `exists_primal_eq_of_strictRecessionDual` on
`EuclideanSpace ℝ (Fin 2)` with `A ≠ 0`, `b ≠ 0`, and `c ≠ 0`
(`A (x₀, x₁) = (x₀ - x₁, x₁ - x₀)`, `b = (1, -1)`, `c = (1, 1)`). -/
theorem exists_joint_witness_theorem38_nonzero :
    ∃ (S : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (B_X : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (B_Y : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (A_adj : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b c : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ B_X.IsSymm ∧ B_Y.IsSymm ∧
      (∀ x y, B_Y (A x) y = B_X x (A_adj y)) ∧
      IsSolidConePair S T ∧
      IsBilinPosDefOn B_Y (coneImageShift A (S : Set _) b) ∧
      AttainsMinBilinOn B_Y (coneImageShift A (S : Set _) b) ∧
      IsComplementCone (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∃ y_star ∈ strictRecessionDualSet S T B_X B_Y A_adj b c, 0 ≤ B_Y y_star b) ∧
      dualVal S T B_X B_Y A_adj b c < ⊤ := by
  let S : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
  let B := euclidBilinMain 2
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 - x 1, x 1 - x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let y1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hy1_int : y1 ∈ interior (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
    have hV_sub : V ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun z hz i ↦ by
      fin_cases i
      · exact le_of_lt hz.1
      · exact le_of_lt hz.2
    exact interior_maximal hV_sub hV_open (by simp [V, y1])
  have hAy1 : A y1 = 0 := by ext i; fin_cases i <;> simp [A, y1]
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun f ↦ (f (WithLp.toLp 2 ![1, 0])) 0) h0
    simp [A] at hv
  have hbne : b ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [b] at hv
  have hcne : c ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [c] at hv
  have hadj : ∀ x y, B (A x) y = B x (A y) := fun x y ↦ by
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, A]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀S : x₀ ∈ S := fun i ↦ by fin_cases i <;> simp [x₀]
  have hAx₀ : A x₀ = b := by ext i; fin_cases i <;> simp [A, x₀, b]
  have hmin0 : AttainsMinBilinOn B (coneImageShift A (S : Set _) b) := by
    refine ⟨0, ⟨x₀, hx₀S, by simp [hAx₀]⟩, fun z _ ↦ ?_⟩
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, inner_zero_left,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hc_dual : c ∈ posDualCone B (S : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    simp only [B, euclidBilinMain, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, c]
    have hx0 := hx 0
    have hx1 := hx 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hy1_rec : y1 ∈ strictRecessionDualSet S S B B A b c := by
    rw [mem_strictRecessionDualSet_iff]
    exact ⟨hy1_int, by simpa [hAy1] using hc_dual, by simp [hAy1]⟩
  have hy1_b : 0 ≤ B y1 b := by
    simp [B, euclidBilinMain, PiLp.inner_apply, Fin.sum_univ_two, y1, b]
  have hD_top : dualVal S S B B A b c < ⊤ := by
    have hx₀P : x₀ ∈ primalFeasible S S B A b := ⟨hx₀S, by simp [hAx₀]⟩
    have hwd : dualVal S S B B A b c ≤ (B c x₀ : EReal) := by
      rw [dualVal_def]
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [EReal.coe_le_coe_iff]
      exact weak_duality_of_mem (isSymm_euclidBilinMain 2) (isSymm_euclidBilinMain 2) hadj hx₀P hy
    exact hwd.trans_lt (EReal.coe_lt_top _)
  exact ⟨S, S, B, B, A, A, b, c, hAne, hbne, hcne, isSymm_euclidBilinMain 2,
    isSymm_euclidBilinMain 2, hadj, ⟨⟨y1, hy1_int⟩, ⟨y1, hy1_int⟩⟩,
    posDef_euclidBilinMain 2 _, hmin0, isComplementCone_nonnegOrthant 2,
    ⟨y1, hy1_rec, hy1_b⟩, hD_top⟩

end ErrataAndWitnesses

end Papers.arxiv_2211_02522
