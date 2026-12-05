module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v1), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.MainTheorem

/-!
# Numerical Experiments Benchmark System and Comparison Formulations (`arXiv:2203.12062v1`)

Formalization of the 2-state discrete-time linear system, box state and control constraints,
3-point discrete disturbance distribution, baseline SMPC and CVaR-MPC comparison formulations,
infeasibility threshold check, and distributionally robust MPC feasibility
guarantees from Section 5 (`Numerical Experiments`, ) of Anushri Dixit,
Mohamadreza Ahmadi, and Joel W. Burdick, *Distributionally Robust Model Predictive Control with
Total Variation Distance* (`arXiv:2203.12062v1`, `main.tex`).

## Main declarations

- **Baseline SMPC and CVaR-MPC comparison formulations**:
  `Papers.arxiv_2203_12062.smpcObjective`,
  `Papers.arxiv_2203_12062.IsSMPCFeasible`,
  `Papers.arxiv_2203_12062.cvarMPCObjective`,
  `Papers.arxiv_2203_12062.IsCVaRMPCFeasible`,
  `Papers.arxiv_2203_12062.smpc_feasible_of_problem1`,
  `Papers.arxiv_2203_12062.smpcObjective_le_problem1Objective`,
  `Papers.arxiv_2203_12062.cvarMPCObjective_le_problem1Objective`.
- **Section 5 system, constraints, and disturbance distribution**:
  `Papers.arxiv_2203_12062.exampleA`,
  `Papers.arxiv_2203_12062.exampleB`,
  `Papers.arxiv_2203_12062.exampleD`,
  `Papers.arxiv_2203_12062.exampleFx`,
  `Papers.arxiv_2203_12062.exampleGx`,
  `Papers.arxiv_2203_12062.exampleU`,
  `Papers.arxiv_2203_12062.exampleDeltaVals`,
  `Papers.arxiv_2203_12062.exampleP`,
  `Papers.arxiv_2203_12062.exampleP_isProbDist`,
  `Papers.arxiv_2203_12062.mem_exampleStateSet_iff`,
  `Papers.arxiv_2203_12062.mem_exampleControlSet_iff`.
- **Table 1 infeasibility and concrete DRMPC / tight-DRMPC feasibility witnesses**:
  `Papers.arxiv_2203_12062.example_infeasible_eps_009_alpha_010`,
  `Papers.arxiv_2203_12062.exists_example_drmpc_feasible`.

## Source correspondence

-  and  (Section 5, Numerical Experiments):
  all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### Baseline SMPC and CVaR-MPC formulations (`eq:comp`) -/

section ComparisonFormulations

/-- Nominal expected cumulative stage-cost objective
$\mathbb{E}[\sum_{k=0}^{N-1} c(x_k, u_k)]$ of the baseline SMPC problem (`eq:comp`). -/
def smpcObjective {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) : ℝ :=
  ∑ j : Fin N → Fin J,
    jointPmf p N j *
      ∑ k : Fin N,
        c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1)

/-- Definitional equality for `Papers.arxiv_2203_12062.smpcObjective`. -/
lemma smpcObjective_def {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    smpcObjective A B D δ_vals p c N x₀ u =
      ∑ j : Fin N → Fin J,
        jointPmf p N j *
          ∑ k : Fin N,
            c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.smpcObjective`. -/
@[simp, grind =]
lemma smpcObjective_apply {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    smpcObjective A B D δ_vals p c N x₀ u =
      ∑ j : Fin N → Fin J,
        jointPmf p N j *
          ∑ k : Fin N,
            c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1) :=
  rfl

/-- Nominal chance-constraint feasibility predicate for baseline SMPC (`eq:comp`):
`u k ∈ U` and $\mathbb{P}(x_k \notin \mathcal{X}) \le \epsilon$ for every `k < N`. -/
def IsSMPCFeasible {r n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N,
      (∑ j : Fin k → Fin J,
        {j | scenarioState A B D x₀ u δ_vals k j ∉
          stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) ≤ ε

/-- Definitional equality for `Papers.arxiv_2203_12062.IsSMPCFeasible`. -/
lemma isSMPCFeasible_def {r n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsSMPCFeasible A B D F_x g_x U δ_vals p ε N x₀ u =
      ((∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          (∑ j : Fin k → Fin J,
            {j | scenarioState A B D x₀ u δ_vals k j ∉
              stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) ≤ ε) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsSMPCFeasible`. -/
@[simp, grind =]
lemma isSMPCFeasible_iff {r n_x n_u n_d J : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsSMPCFeasible A B D F_x g_x U δ_vals p ε N x₀ u ↔
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          (∑ j : Fin k → Fin J,
            {j | scenarioState A B D x₀ u δ_vals k j ∉
              stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) ≤ ε :=
  Iff.rfl

/-- CVaR-MPC cumulative stage-cost objective
$\mathrm{CVaR}_{1-\alpha}(\sum_{k=0}^{N-1} c(x_k, u_k))$ (`eq:comp`). -/
noncomputable def cvarMPCObjective {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α : ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) : ℝ :=
  let _ := nonempty_scenarioFin J N
  cvarAtLevel (jointPmf p N) α fun j : Fin N → Fin J ↦
    ∑ k : Fin N,
      c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1)

/-- Definitional equality for `Papers.arxiv_2203_12062.cvarMPCObjective`. -/
lemma cvarMPCObjective_def {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α : ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    cvarMPCObjective A B D δ_vals p α c N x₀ u =
      let _ := nonempty_scenarioFin J N
      cvarAtLevel (jointPmf p N) α fun j : Fin N → Fin J ↦
        ∑ k : Fin N,
          c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.cvarMPCObjective`. -/
@[simp, grind =]
lemma cvarMPCObjective_apply {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α : ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    cvarMPCObjective A B D δ_vals p α c N x₀ u =
      let _ := nonempty_scenarioFin J N
      cvarAtLevel (jointPmf p N) α fun j : Fin N → Fin J ↦
        ∑ k : Fin N,
          c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1) :=
  rfl

/-- CVaR-MPC feasibility predicate (`eq:comp`) with row-wise CVaR state constraints at tail
level `ε`. -/
def IsCVaRMPCFeasible {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N, ∀ row : Fin r,
      let _ := nonempty_scenarioFin J k
      cvarTailRisk (jointPmf p k) ε
        (fun j : Fin k → Fin J ↦ (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) row) ≤ 0

/-- Definitional equality for `Papers.arxiv_2203_12062.IsCVaRMPCFeasible`. -/
lemma isCVaRMPCFeasible_def {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsCVaRMPCFeasible A B D F_x g_x U δ_vals p ε N x₀ u =
      ((∀ k < N, u k ∈ U) ∧
        ∀ k < N, ∀ row : Fin r,
          let _ := nonempty_scenarioFin J k
          cvarTailRisk (jointPmf p k) ε
            (fun j : Fin k → Fin J ↦
              (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) row) ≤ 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsCVaRMPCFeasible`. -/
@[simp, grind =]
lemma isCVaRMPCFeasible_iff {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsCVaRMPCFeasible A B D F_x g_x U δ_vals p ε N x₀ u ↔
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N, ∀ row : Fin r,
          let _ := nonempty_scenarioFin J k
          cvarTailRisk (jointPmf p k) ε
            (fun j : Fin k → Fin J ↦
              (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) row) ≤ 0 :=
  Iff.rfl

/-- Any Problem 1 feasible controller is feasible for baseline SMPC (`eq:comp`), because the
nominal distribution `jointPmf p k` lies in `tvAmbiguitySet (jointPmf p k) α`. -/
theorem smpc_feasible_of_problem1 {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ}
    (hfeas : IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u) :
    IsSMPCFeasible A B D F_x g_x U δ_vals p ε N x₀ u := by
  refine ⟨hfeas.1, fun k hk ↦ ?_⟩
  let _ := nonempty_scenarioFin J k
  have hsafe := (forall_mem_tvAmbiguitySet_safe_iff_tvRisk_unsafeIndicator_le
    (isProbDist_jointPmf hp k) hα (stateConstraintSet F_x g_x)
    (scenarioState A B D x₀ u δ_vals k) ε).mpr (hfeas.2 k hk)
      (jointPmf p k) (ProbabilityTheory.self_mem_tvAmbiguitySet (isProbDist_jointPmf hp k) hα.1)
  have hpt : ∀ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∈
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j +
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j = jointPmf p k j := by
    intro j
    by_cases hj : scenarioState A B D x₀ u δ_vals k j ∈ stateConstraintSet F_x g_x
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hj, ↓reduceIte, not_true_eq_false,
        add_zero]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hj, ↓reduceIte, not_false_eq_true,
        zero_add]
  have hsum : (∑ j : Fin k → Fin J,
        {j | scenarioState A B D x₀ u δ_vals k j ∈
          stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) +
      (∑ j : Fin k → Fin J,
        {j | scenarioState A B D x₀ u δ_vals k j ∉
          stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpt, (isProbDist_jointPmf hp k).sum_eq_one]
  linarith

/-- Nominal expected stage cost `smpcObjective` is bounded above by `problem1Objective` for any
`α ∈ [0, 1]`. -/
theorem smpcObjective_le_problem1Objective {n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    smpcObjective A B D δ_vals p c N x₀ u ≤
      problem1Objective A B D δ_vals p α c N x₀ u := by
  let _ := nonempty_scenarioFin J N
  rw [smpcObjective_apply, problem1Objective_eq_sum_scenarioState]
  have hpN := isProbDist_jointPmf hp N
  exact (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hpN hα _).2
    ⟨jointPmf p N, ProbabilityTheory.self_mem_tvAmbiguitySet hpN hα.1, rfl⟩

/-- CVaR-MPC objective `cvarMPCObjective` is bounded above by `problem1Objective` for any
`α ∈ (0, 1]`. -/
theorem cvarMPCObjective_le_problem1Objective {n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    cvarMPCObjective A B D δ_vals p α c N x₀ u ≤
      problem1Objective A B D δ_vals p α c N x₀ u := by
  let _ := nonempty_scenarioFin J N
  rw [cvarMPCObjective_apply, problem1Objective_eq_sum_scenarioState, ← tvRiskAtLevel_apply,
    tvRiskAtLevel_eq_sup_add_cvar]
  let Z : (Fin N → Fin J) → ℝ := fun j ↦
    ∑ k : Fin N, c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1)
  have hle : cvarAtLevel (jointPmf p N) α Z ≤ Finset.univ.sup' Finset.univ_nonempty Z := by
    rw [cvarAtLevel_apply]
    rcases hα.2.eq_or_lt with rfl | hα1
    · rw [ProbabilityTheory.finCVaR_of_one_le _ le_rfl]
    · have hpN := isProbDist_jointPmf hp N
      have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα1⟩
      rw [ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hpN hα_Ioo Z]
      let M := Finset.univ.sup' Finset.univ_nonempty Z
      have hbdd : BddBelow
          (Set.range fun η : ℝ ↦ η + (1 - α)⁻¹ * ∑ j, jointPmf p N j * max (Z j - η) 0) := by
        refine ⟨∑ j, jointPmf p N j * Z j, ?_⟩
        rintro y ⟨η, rfl⟩
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        have hinv : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α).mpr (by linarith [hα.1])
        calc ∑ j, jointPmf p N j * Z j
            ≤ ∑ j, jointPmf p N j * (η + (1 - α)⁻¹ * max (Z j - η) 0) := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hpN.nonneg j)
              have hm := le_mul_of_one_le_left (le_max_right (Z j - η) 0) hinv
              linarith [le_max_left (Z j - η) 0]
          _ = η + (1 - α)⁻¹ * ∑ j, jointPmf p N j * max (Z j - η) 0 := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpN.sum_eq_one,
                one_mul, mul_left_comm (jointPmf p N _)]
              rw [Finset.mul_sum]
      have hcs := csInf_le hbdd ⟨M, rfl⟩
      dsimp only at hcs
      have hzero : (∑ ω : Fin N → Fin J, jointPmf p N ω * max (Z ω - M) 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [max_eq_right (sub_nonpos.mpr (Finset.le_sup' Z (Finset.mem_univ j))), mul_zero]
      rw [hzero, mul_zero, add_zero] at hcs
      exact hcs
  nlinarith [hα.1]

end ComparisonFormulations

/-! ### Section 5 concrete 2D benchmark system and experiments -/

section NumericalExperiments

/-- State transition matrix $A \in \mathbb{R}^{2 \times 2}$ in Section 5. -/
noncomputable def exampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 10475 / 10000 else -(463 / 10000))
    else (if j = 0 then 463 / 10000 else 9690 / 10000)

/-- Control input matrix $B \in \mathbb{R}^{2 \times 1}$ in Section 5. -/
noncomputable def exampleB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 28 / 1000 else -(195 / 10000)

/-- Disturbance input matrix $D \in \mathbb{R}^{2 \times 1}$ in Section 5. -/
noncomputable def exampleD : Matrix (Fin 2) (Fin 1) ℝ :=
  exampleB

/-- Polyhedral state constraint matrix $F_x \in \mathbb{R}^{4 \times 2}$ for box
`[-4, 4] × [-4, 4]`. -/
def exampleFx : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1 else if i.1 = j.1 + 2 then -1 else 0

/-- Polyhedral state constraint right-hand side $g_x = [4, 4, 4, 4]^T$. -/
def exampleGx : Fin 4 → ℝ :=
  fun _ ↦ 4

/-- Box control constraint set $\mathcal{U} = \{u \in \mathbb{R}^1 \mid -20 \le u_0 \le 20\}$. -/
def exampleU : Set (Fin 1 → ℝ) :=
  {u | -20 ≤ u 0 ∧ u 0 ≤ 20}

/-- Discrete disturbance support atoms $\delta \in \{-1, 0, 1\}$ in Section 5. -/
def exampleDeltaVals : Fin 3 → Fin 1 → ℝ :=
  fun j _ ↦ if j = 0 then -1 else if j = 1 then 0 else 1

/-- Nominal disturbance probability mass function $p = [0.1, 0.8, 0.1]^T$ in Section 5. -/
noncomputable def exampleP : Fin 3 → ℝ :=
  fun j ↦ if j = 1 then 8 / 10 else 1 / 10

/-- `exampleP` is a valid probability distribution on `Fin 3`. -/
theorem exampleP_isProbDist : ProbabilityTheory.IsProbDist exampleP := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp [exampleP] <;> norm_num
  · simp [Fin.sum_univ_three, exampleP]
    norm_num

/-- Characterization of `exampleFx *ᵥ x ≤ exampleGx` as the box `[-4, 4] × [-4, 4]`. -/
@[simp]
theorem exampleFx_mulVec_le_iff {x : Fin 2 → ℝ} :
    exampleFx *ᵥ x ≤ exampleGx ↔
      -4 ≤ x 0 ∧ x 0 ≤ 4 ∧ -4 ≤ x 1 ∧ x 1 ≤ 4 := by
  rw [Pi.le_def]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleFx, exampleGx,
      Matrix.of_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleFx, exampleGx] <;>
      linarith

/-- Characterization of `stateConstraintSet exampleFx exampleGx` as the box `[-4, 4] × [-4, 4]`. -/
theorem mem_exampleStateSet_iff {x : Fin 2 → ℝ} :
    x ∈ stateConstraintSet exampleFx exampleGx ↔
      -4 ≤ x 0 ∧ x 0 ≤ 4 ∧ -4 ≤ x 1 ∧ x 1 ≤ 4 := by
  rw [mem_stateConstraintSet_iff, exampleFx_mulVec_le_iff]

/-- Characterization of membership in `exampleU` as `-20 ≤ u 0 ∧ u 0 ≤ 20`. -/
@[simp]
theorem mem_exampleControlSet_iff {u : Fin 1 → ℝ} :
    u ∈ exampleU ↔ -20 ≤ u 0 ∧ u 0 ≤ 20 :=
  Iff.rfl

/-- Table 1 infeasibility check (Remark 1): for the first parameter pair
`(ε, α) = (9 / 100, 1 / 10)` in Table 1, `ε < zetaStar exampleP α k`, so the tightened nominal
violation constraint `P(x_k ∉ X) + zetaStar exampleP α k ≤ ε` is infeasible at every horizon `k`. -/
theorem example_infeasible_eps_009_alpha_010 (k : ℕ) (x₀ : Fin 2 → ℝ) :
    ¬ ∃ u : ℕ → Fin 1 → ℝ,
      (∑ j : Fin k → Fin 3,
        {j | scenarioState exampleA exampleB exampleD x₀ u exampleDeltaVals k j ∉
          stateConstraintSet exampleFx exampleGx}.indicator (jointPmf exampleP k) j) +
        zetaStar exampleP (1 / 10) k ≤ 9 / 100 := by
  refine not_prob_add_zetaStar_le_of_lt exampleA exampleB exampleD exampleFx exampleGx x₀
    exampleDeltaVals exampleP_isProbDist (by norm_num) ?_
  rw [zetaStar_eq_alpha exampleP_isProbDist (by norm_num) k]
  norm_num

/-- Concrete DRMPC and `tight DRMPC` feasibility witness on the Section 5 system: starting from
initial state `x₀ = ![7 / 2, 7 / 2]` (inside `[3.1, 4.1] × [3.0, 4.0]`), the control sequence
`u = fun _ _ ↦ -10` satisfies `IsTightDRMPCFeasible`, `IsProblem2BonferroniFeasible`, and
`IsProblem1Feasible` for Table 1's parameter pair `(ε, α) = (1 / 2, 1 / 2)` over horizon `N = 2`,
and guarantees worst-case constraint satisfaction probability at least `1 - 1 / 2` across all
distributions in the total-variation ambiguity ball. -/
theorem exists_example_drmpc_feasible :
    ∃ (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (m z : ℝ) (s : (Fin 2 → Fin 3) → ℝ),
      (31 / 10 ≤ x₀ 0 ∧ x₀ 0 ≤ 41 / 10 ∧ 3 ≤ x₀ 1 ∧ x₀ 1 ≤ 4) ∧
      IsTightDRMPCFeasible exampleA exampleB exampleD (1 : Matrix (Fin 2) (Fin 2) ℝ)
        exampleFx exampleGx exampleU exampleDeltaVals exampleP (1 / 2) (1 / 2) 2 x₀ u m z s ∧
      IsProblem1Feasible exampleA exampleB exampleD exampleFx exampleGx exampleU exampleDeltaVals
        exampleP (1 / 2) (1 / 2) 2 x₀ u := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 7 / 2
  let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ -10
  have hp := exampleP_isProbDist
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hzeta : ∀ k : ℕ, zetaStar exampleP (1 / 2) k = 1 / 2 := fun k ↦
    zetaStar_eq_alpha hp (by norm_num) k
  have hβ : ∀ k < 2, (1 / 2 : ℝ) - zetaStar exampleP (1 / 2) k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k _
    rw [hzeta k]
    constructor <;> norm_num
  have hcvar_delta : cvarTailRisk exampleP (0 : ℝ)
      (fun a ↦ vecLinfNorm (exampleDeltaVals a)) ≤ 1 := by
    rw [cvarTailRisk_apply, sub_zero, ProbabilityTheory.finCVaR_of_one_le exampleP le_rfl]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    fin_cases a <;> simp [vecLinfNorm_eq_sup', exampleDeltaVals]
  have hctrl : IsTightDRMPCControl exampleA exampleB exampleD exampleFx exampleGx exampleU
      exampleDeltaVals exampleP (1 / 2) (1 / 2) 2 x₀ u := by
    rw [isTightDRMPCControl_iff]
    refine ⟨fun k _ ↦ ?_, fun k hk row ↦ ?_⟩
    · simp [mem_exampleControlSet_iff, u]
      norm_num
    · rw [hzeta k, sub_self, zero_div]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k,
          rowL1Norm ((exampleFx * exampleA ^ i * exampleD) row) :=
        Finset.sum_nonneg fun i _ ↦ rowL1Norm_nonneg _
      have hstep : (exampleFx *ᵥ nominalTrajectory exampleA exampleB x₀ u k) row +
          (∑ i ∈ Finset.range k, rowL1Norm ((exampleFx * exampleA ^ i * exampleD) row)) *
            cvarTailRisk exampleP 0 (fun a ↦ vecLinfNorm (exampleDeltaVals a)) ≤
          (exampleFx *ᵥ nominalTrajectory exampleA exampleB x₀ u k) row +
          (∑ i ∈ Finset.range k, rowL1Norm ((exampleFx * exampleA ^ i * exampleD) row)) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcvar_delta hsum_nn)
      refine hstep.trans ?_
      interval_cases k
      · rw [nominalTrajectory_zero, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
        fin_cases row <;>
          simp [exampleFx, exampleGx, x₀, Matrix.mulVec, dotProduct] <;> norm_num
      · rw [nominalTrajectory_succ, nominalTrajectory_zero, Finset.sum_range_one, pow_zero,
          Matrix.mul_one]
        fin_cases row <;>
          simp [exampleA, exampleB, exampleD, exampleFx, exampleGx, x₀, u, rowL1Norm_apply,
            Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] <;> norm_num
  obtain ⟨m, z, s, hcost, _⟩ :=
    exists_costEpigraphFeasible_eq exampleA exampleB exampleD Matrix.isSymm_one
      (1 : Matrix (Fin 1) (Fin 1) ℝ) hp hα exampleDeltaVals 2 x₀ u
  have hfeas2 : IsTightDRMPCFeasible exampleA exampleB exampleD (1 : Matrix (Fin 2) (Fin 2) ℝ)
      exampleFx exampleGx exampleU exampleDeltaVals exampleP (1 / 2) (1 / 2) 2 x₀ u m z s :=
    ⟨hctrl, hcost⟩
  have hp1 := (theorem1_tightDRMPC_feasible Matrix.isSymm_one (1 : Matrix (Fin 1) (Fin 1) ℝ)
    hp hα hβ hfeas2).1
  refine ⟨x₀, u, m, z, s, ?_, hfeas2, hp1⟩
  dsimp [x₀]
  norm_num

end NumericalExperiments

end Papers.arxiv_2203_12062
