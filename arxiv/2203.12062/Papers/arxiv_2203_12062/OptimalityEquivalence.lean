module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.MainTheorem

/-!
# Min-Min Optimality Equivalence for Distributionally Robust MPC (`arXiv:2203.12062v3`)

Formalization of the min-min optimality equivalence proof of Theorem 1 in
Section 4 (`MPC reformulation`) of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick,
*Distributionally Robust Model Predictive Control with Total Variation Distance*
(`arXiv:2203.12062v3`, `main.tex`), together with a non-vacuity
witness on a coupled 2-state linear system.

## Main declarations

- **Min-min optimality equivalence (Proof of Theorem 1)**:
  `Papers.arxiv_2203_12062.isLeast_problem2Obj_iff`,
  `Papers.arxiv_2203_12062.theorem1_scalar_optimal`,
  `Papers.arxiv_2203_12062.theorem1_bonferroni_optimal`.
- **Non-vacuity witness**:
  `Papers.arxiv_2203_12062.exists_theorem1_optimal_fin2`.

## Source correspondence

- Proof of Theorem 1:
  `Papers.arxiv_2203_12062.isLeast_problem2Obj_iff`,
  `Papers.arxiv_2203_12062.theorem1_scalar_optimal`,
  `Papers.arxiv_2203_12062.theorem1_bonferroni_optimal`.

## Formalization Notes

See `README.md#formalization-notes` for details on the multi-row state-constraint
tightening in Theorem 1.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### Min-min optimality equivalence (Proof of Theorem 1) -/

section OptimalityEquivalence

/-- General min-min equivalence (Proof of Theorem 1): for any admissible control predicate `U_adm`,
`val : ℝ` is the global minimum (`IsLeast`) of the one-layer quadratic program `problem2Obj` over
`(u, m, z, s)` satisfying `U_adm u ∧ IsCostEpigraphFeasible ... m z s` if and only if `val` is
the global minimum of `problem1Objective` over `u` satisfying `U_adm u`. -/
theorem isLeast_problem2Obj_iff {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (U_adm : (ℕ → Fin n_u → ℝ) → Prop) (val : ℝ) :
    IsLeast
      {r : ℝ | ∃ (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
        U_adm u ∧ IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
          problem2Obj A B Q R p α N x₀ u m z s = r}
      val ↔
      IsLeast
        {r : ℝ | ∃ u : ℕ → Fin n_u → ℝ,
          U_adm u ∧ problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u = r}
        val := by
  let S_QP : Set ℝ :=
    {r : ℝ | ∃ (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
      U_adm u ∧ IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
        problem2Obj A B Q R p α N x₀ u m z s = r}
  let S_MPC : Set ℝ :=
    {r : ℝ | ∃ u : ℕ → Fin n_u → ℝ,
      U_adm u ∧ problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u = r}
  have hsub : S_MPC ⊆ S_QP := by
    rintro r ⟨u, hu, rfl⟩
    obtain ⟨m, z, s, hfeas, heq⟩ :=
      exists_costEpigraphFeasible_eq A B D hQ R hp hα δ_vals N x₀ u
    exact ⟨u, m, z, s, hu, hfeas, by rw [problem2Obj_apply, heq]⟩
  have hbelow : ∀ r ∈ S_QP, ∃ r' ∈ S_MPC, r' ≤ r := by
    rintro r ⟨u, m, z, s, hu, hfeas, rfl⟩
    refine ⟨problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u,
      ⟨u, hu, rfl⟩, ?_⟩
    rw [problem2Obj_apply]
    exact problem1Objective_quad_le_costEpigraphObj A B D hQ R hp hα δ_vals N x₀ u hfeas
  refine ⟨fun hQP ↦ ⟨?_, fun r hr ↦ hQP.2 (hsub hr)⟩,
    fun hMPC ↦ ⟨hsub hMPC.1, fun r hr ↦ ?_⟩⟩
  · obtain ⟨r', hr', hr'_le⟩ := hbelow val hQP.1
    have hval_le : val ≤ r' := hQP.2 (hsub hr')
    rwa [le_antisymm hval_le hr'_le]
  · obtain ⟨r', hr', hr'_le⟩ := hbelow r hr
    exact (hMPC.2 hr').trans hr'_le

/-- Optimality correspondence for Theorem 1 (scalar `r = 1`): if `(u*, m*, z*, s*)` is a global
minimizer of `problem2Obj` over `IsProblem2ScalarFeasible`, then `u*` is feasible for Problem 1,
minimizes `problem1Objective` over `IsScalarTightenedControl`, and achieves exact objective
equality `problem1Objective ... u* = problem2Obj ... u* m* z* s*`. -/
theorem theorem1_scalar_optimal {n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin 1) (Fin n_x) ℝ} {g_x : Fin 1 → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, 0 ≤ ε - zetaStar p α k)
    {x₀ : Fin n_x → ℝ} {uStar : ℕ → Fin n_u → ℝ} {mStar zStar : ℝ}
    {sStar : (Fin N → Fin J) → ℝ}
    (hfeas : IsProblem2ScalarFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ uStar mStar zStar sStar)
    (hmin : ∀ (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
      IsProblem2ScalarFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s →
      problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar ≤
        problem2Obj A B Q R p α N x₀ u m z s) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ uStar ∧
      problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ uStar =
        problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar ∧
      ∀ u : ℕ → Fin n_u → ℝ,
        IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u →
        problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ uStar ≤
          problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u := by
  have h1 := theorem1_scalar_feasible hQ R hp hα hβ hfeas
  have hleast_QP : IsLeast
      {r : ℝ | ∃ (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
        IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
          IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
          problem2Obj A B Q R p α N x₀ u m z s = r}
      (problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar) := by
    refine ⟨⟨uStar, mStar, zStar, sStar, hfeas.1, hfeas.2, rfl⟩, ?_⟩
    rintro r ⟨u, m, z, s, hu, hcost, rfl⟩
    exact hmin u m z s ⟨hu, hcost⟩
  have hleast_MPC := (isLeast_problem2Obj_iff A B D hQ R hp hα δ_vals N x₀
    (IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀)
    (problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar)).mp hleast_QP
  have heq : problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ uStar =
      problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar :=
    le_antisymm h1.2 (hleast_MPC.2 ⟨uStar, hfeas.1, rfl⟩)
  refine ⟨h1.1, heq, fun u hu ↦ ?_⟩
  rw [heq]
  exact hleast_MPC.2 ⟨u, hu, rfl⟩

/-- Optimality correspondence for Theorem 1 (Bonferroni multi-row tightening): if
`(u*, m*, z*, s*)` is a global minimizer of `problem2Obj` over `IsProblem2BonferroniFeasible`, then
`u*` is feasible for Problem 1, minimizes `problem1Objective` over
`IsBonferroniTightenedControl`, and achieves exact objective equality
`problem1Objective ... u* = problem2Obj ... u* m* z* s*`. -/
theorem theorem1_bonferroni_optimal {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, 0 ≤ ε - zetaStar p α k)
    {x₀ : Fin n_x → ℝ} {uStar : ℕ → Fin n_u → ℝ} {mStar zStar : ℝ}
    {sStar : (Fin N → Fin J) → ℝ}
    (hfeas : IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p α ε N x₀
      uStar mStar zStar sStar)
    (hmin : ∀ (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
      IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s →
      problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar ≤
        problem2Obj A B Q R p α N x₀ u m z s) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ uStar ∧
      problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ uStar =
        problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar ∧
      ∀ u : ℕ → Fin n_u → ℝ,
        IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u →
        problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ uStar ≤
          problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u := by
  have h1 := theorem1_bonferroni_feasible hQ R hp hα hβ hfeas
  have hleast_QP : IsLeast
      {r : ℝ | ∃ (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
        IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
          IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
          problem2Obj A B Q R p α N x₀ u m z s = r}
      (problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar) := by
    refine ⟨⟨uStar, mStar, zStar, sStar, hfeas.1, hfeas.2, rfl⟩, ?_⟩
    rintro r ⟨u, m, z, s, hu, hcost, rfl⟩
    exact hmin u m z s ⟨hu, hcost⟩
  have hleast_MPC := (isLeast_problem2Obj_iff A B D hQ R hp hα δ_vals N x₀
    (IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀)
    (problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar)).mp hleast_QP
  have heq : problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ uStar =
      problem2Obj A B Q R p α N x₀ uStar mStar zStar sStar :=
    le_antisymm h1.2 (hleast_MPC.2 ⟨uStar, hfeas.1, rfl⟩)
  refine ⟨h1.1, heq, fun u hu ↦ ?_⟩
  rw [heq]
  exact hleast_MPC.2 ⟨u, hu, rfl⟩

end OptimalityEquivalence

/-! ### Non-vacuity witness on a coupled 2-state linear system -/

section Witnesses

/-- Non-vacuity witness: a coupled 2-state linear system with 2 polyhedral state constraints,
2 disturbance support atoms, ambiguity radius `1 / 4`, risk tolerance `1 / 2`, and horizon `2`
admits a joint solution `(u, m, z, s)` to `IsProblem2BonferroniFeasible` and `IsTightDRMPCFeasible`
satisfying `IsProblem1Feasible` and exact objective attainment. -/
theorem exists_theorem1_optimal_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (F_x : Matrix (Fin 2) (Fin 2) ℝ)
      (g_x : Fin 2 → ℝ) (U : Set (Fin 1 → ℝ)) (δ_vals : Fin 2 → Fin 1 → ℝ)
      (p : Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (m z : ℝ) (s : (Fin 2 → Fin 2) → ℝ),
      Q.IsSymm ∧ ProbabilityTheory.IsProbDist p ∧
        IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p (1 / 4) (1 / 2) 2 x₀ u m z s ∧
        IsProblem1Feasible A B D F_x g_x U δ_vals p (1 / 4) (1 / 2) 2 x₀ u ∧
        problem1Objective A B D δ_vals p (1 / 4) (quadStageCost Q R) 2 x₀ u =
          problem2Obj A B Q R p (1 / 4) 2 x₀ u m z s := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else -(1 / 4)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F_x : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g_x : Fin 2 → ℝ := fun _ ↦ 1
  let U : Set (Fin 1 → ℝ) := {v | v 0 ≤ 1}
  let δ_vals : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 else 1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hQ : Q.IsSymm := Matrix.isSymm_one
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hzeta : ∀ k : ℕ, zetaStar p (1 / 4) k = 1 / 4 := fun k ↦
    zetaStar_eq_alpha hp (by norm_num) k
  have hβ : ∀ k < 2, (1 / 2 : ℝ) - zetaStar p (1 / 4) k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k _
    rw [hzeta k]
    constructor <;> norm_num
  have hbonf : IsBonferroniTightenedControl A B D F_x g_x U δ_vals p (1 / 4) (1 / 2) 2 0 0 := by
    refine ⟨fun k _ ↦ by simp [U], fun k hk row ↦ ?_⟩
    let _ := nonempty_scenarioFin 2 k
    have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
    have hβ_k : ((1 / 2 : ℝ) - zetaStar p (1 / 4) k) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hzeta k]
      constructor <;> norm_num
    have hnom : nominalTrajectory A B 0 0 k = 0 := by
      interval_cases k
      · rw [nominalTrajectory_zero]
      · rw [nominalTrajectory_succ, nominalTrajectory_zero]
        simp
    rw [hnom, Matrix.mulVec_zero, Pi.zero_apply]
    dsimp only
    rw [zero_add]
    have hbd : ∀ j : Fin k → Fin 2,
        (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row ≤ 1 := by
      intro j
      interval_cases k
      · have hzero : batchD A D 0 *ᵥ stackedDisturbance δ_vals 0 j = 0 := by
          ext i
          simp [Matrix.mulVec, dotProduct]
        rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
        norm_num
      · have hj : j 0 = 0 ∨ j 0 = 1 := Fin.exists_fin_two.mp ⟨j 0, rfl⟩
        rcases hj with h0 | h0 <;> fin_cases row <;>
          simp [A, D, F_x, δ_vals, Fintype.sum_prod_type, h0, Matrix.mulVec, dotProduct] <;>
          norm_num
    have hcvar_le : cvarTailRisk (jointPmf p k) (((1 / 2 : ℝ) - zetaStar p (1 / 4) k) / 2)
        (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row) ≤ 1 := by
      calc cvarTailRisk (jointPmf p k) (((1 / 2 : ℝ) - zetaStar p (1 / 4) k) / 2)
            (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row)
          ≤ cvarTailRisk (jointPmf p k) (((1 / 2 : ℝ) - zetaStar p (1 / 4) k) / 2)
              (fun _ ↦ (1 : ℝ)) :=
            cvarTailRisk_mono hp_k hβ_k hbd
        _ = 1 := by
            have hconst : (fun _ : Fin k → Fin 2 ↦ (1 : ℝ)) =
                (1 : ℝ) • (1 : (Fin k → Fin 2) → ℝ) := by
              ext; simp
            rw [hconst, (isCoherentRiskMeasure_cvarTailRisk hp_k hβ_k).map_smul_unit 1]
    exact hcvar_le.trans (by simp [g_x])
  obtain ⟨m, z, s, hcost, heq⟩ :=
    exists_costEpigraphFeasible_eq A B D hQ R hp hα δ_vals 2 0 0
  have hfeas2 :
      IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p (1 / 4) (1 / 2) 2 0 0 m z s :=
    ⟨hbonf, hcost⟩
  have hp1 := (theorem1_bonferroni_feasible hQ R hp hα (fun k hk ↦ (hβ k hk).1) hfeas2).1
  exact ⟨A, B, D, Q, R, F_x, g_x, U, δ_vals, p, 0, 0, m, z, s, hQ, hp, hfeas2, hp1,
    by rw [problem2Obj_apply, heq]⟩

end Witnesses

end Papers.arxiv_2203_12062
