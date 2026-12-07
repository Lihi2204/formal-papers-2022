module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.ConstraintTightening
public import Papers.arxiv_2203_12062.CostReformulation

/-!
# Distributionally Robust MPC Quadratic Program Theorem (`arXiv:2203.12062v3`)

Formalization of Section 4 (`MPC reformulation`: Theorem 1, equations
–) of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick,
*Distributionally Robust Model Predictive Control with Total Variation Distance*
(`arXiv:2203.12062v3`, `main.tex`). See `OptimalityEquivalence.lean`
for the min-min optimality equivalence proof.

## Main declarations

- **Reformulated quadratic program (`eq:mpc2`)**:
  `Papers.arxiv_2203_12062.problem2Obj`,
  `Papers.arxiv_2203_12062.IsScalarTightenedControl`,
  `Papers.arxiv_2203_12062.IsWorstRowTightenedControl`,
  `Papers.arxiv_2203_12062.IsBonferroniTightenedControl`,
  `Papers.arxiv_2203_12062.IsTightDRMPCControl`,
  `Papers.arxiv_2203_12062.IsProblem2ScalarFeasible`,
  `Papers.arxiv_2203_12062.IsProblem2WorstRowFeasible`,
  `Papers.arxiv_2203_12062.IsProblem2BonferroniFeasible`,
  `Papers.arxiv_2203_12062.IsTightDRMPCFeasible`.
- **Feasibility and DRCC guarantees (Theorem 1)**:
  `Papers.arxiv_2203_12062.theorem1_scalar_feasible`,
  `Papers.arxiv_2203_12062.theorem1_worstRow_feasible`,
  `Papers.arxiv_2203_12062.theorem1_bonferroni_feasible`,
  `Papers.arxiv_2203_12062.theorem1_tightDRMPC_feasible`,
  `Papers.arxiv_2203_12062.theorem1_bonferroni_drcc`.

## Source correspondence

- , , , ,
   (Section 4, Theorem 1 and proof):
  `Papers.arxiv_2203_12062.problem2Obj`,
  `Papers.arxiv_2203_12062.IsProblem2ScalarFeasible`,
  `Papers.arxiv_2203_12062.IsProblem2WorstRowFeasible`,
  `Papers.arxiv_2203_12062.IsProblem2BonferroniFeasible`,
  `Papers.arxiv_2203_12062.IsTightDRMPCFeasible`,
  `Papers.arxiv_2203_12062.theorem1_scalar_feasible`,
  `Papers.arxiv_2203_12062.theorem1_worstRow_feasible`,
  `Papers.arxiv_2203_12062.theorem1_bonferroni_feasible`,
  `Papers.arxiv_2203_12062.theorem1_tightDRMPC_feasible`,
  `Papers.arxiv_2203_12062.isLeast_problem2Obj_iff`,
  `Papers.arxiv_2203_12062.theorem1_scalar_optimal`,
  `Papers.arxiv_2203_12062.theorem1_bonferroni_optimal`.

## Formalization Notes

- Because constraint  inherits the scalar CVaR tightening
  , the unmodified componentwise constraint suffices for `r = 1`
  (`Papers.arxiv_2203_12062.theorem1_scalar_feasible`), while multi-row polyhedral state
  constraints (`r > 1`) use the worst-row maximum
  (`Papers.arxiv_2203_12062.theorem1_worstRow_feasible`), Bonferroni tail level
  `(ε - ζ_k^*) / r` (`Papers.arxiv_2203_12062.theorem1_bonferroni_feasible`), or offline
  batch-norm tightening (`Papers.arxiv_2203_12062.theorem1_tightDRMPC_feasible`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### Reformulated quadratic program definitions (`eq:mpc2`) -/

section Problem2Definitions

/-- Objective function of the reformulated quadratic program (`eq:cost_new`). -/
noncomputable def problem2Obj {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : ℝ :=
  costEpigraphObj A B Q R p α N x₀ u m z s

/-- Definitional equality for `Papers.arxiv_2203_12062.problem2Obj`. -/
lemma problem2Obj_def {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    problem2Obj A B Q R p α N x₀ u m z s = costEpigraphObj A B Q R p α N x₀ u m z s :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.problem2Obj`. -/
@[simp, grind =]
lemma problem2Obj_apply {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    problem2Obj A B Q R p α N x₀ u m z s = costEpigraphObj A B Q R p α N x₀ u m z s :=
  rfl

/-- Control feasibility for the scalar (`r = 1`) CVaR-tightened MPC problem (`eq:stcon_new`,
`eq:ic_new`). -/
def IsScalarTightenedControl {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin 1) (Fin n_x) ℝ)
    (g_x : Fin 1 → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N,
      let _ := nonempty_scenarioFin J k
      (F_x *ᵥ nominalTrajectory A B x₀ u k) 0 +
        cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
          (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) 0) ≤ g_x 0

/-- Definitional equality for `Papers.arxiv_2203_12062.IsScalarTightenedControl`. -/
lemma isScalarTightenedControl_def {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin 1) (Fin n_x) ℝ)
    (g_x : Fin 1 → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u =
      ((∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          let _ := nonempty_scenarioFin J k
          (F_x *ᵥ nominalTrajectory A B x₀ u k) 0 +
            cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
              (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) 0) ≤
              g_x 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsScalarTightenedControl`. -/
@[simp, grind =]
lemma isScalarTightenedControl_iff {n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin 1) (Fin n_x) ℝ}
    {g_x : Fin 1 → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ↔
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          let _ := nonempty_scenarioFin J k
          (F_x *ᵥ nominalTrajectory A B x₀ u k) 0 +
            cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
              (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) 0) ≤
              g_x 0 :=
  Iff.rfl

/-- Control feasibility for the worst-row CVaR-tightened MPC problem (`NeZero r`). -/
def IsWorstRowTightenedControl {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N,
      let _ := nonempty_scenarioFin J k
      cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
        (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun row : Fin r ↦
          (F_x *ᵥ (nominalTrajectory A B x₀ u k +
            batchD A D k *ᵥ stackedDisturbance δ_vals k j) - g_x) row) ≤ 0

/-- Definitional equality for `Papers.arxiv_2203_12062.IsWorstRowTightenedControl`. -/
lemma isWorstRowTightenedControl_def {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsWorstRowTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u =
      ((∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          let _ := nonempty_scenarioFin J k
          cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
            (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun row : Fin r ↦
              (F_x *ᵥ (nominalTrajectory A B x₀ u k +
                batchD A D k *ᵥ stackedDisturbance δ_vals k j) - g_x) row) ≤ 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsWorstRowTightenedControl`. -/
@[simp, grind =]
lemma isWorstRowTightenedControl_iff {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsWorstRowTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ↔
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          let _ := nonempty_scenarioFin J k
          cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
            (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun row : Fin r ↦
              (F_x *ᵥ (nominalTrajectory A B x₀ u k +
                batchD A D k *ᵥ stackedDisturbance δ_vals k j) - g_x) row) ≤ 0 :=
  Iff.rfl

/-- Control feasibility for the Bonferroni multi-row CVaR-tightened MPC problem. -/
def IsBonferroniTightenedControl {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N, ∀ row : Fin r,
      let _ := nonempty_scenarioFin J k
      (F_x *ᵥ nominalTrajectory A B x₀ u k) row +
        cvarTailRisk (jointPmf p k) ((ε - zetaStar p α k) / r)
          (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row) ≤ g_x row

/-- Definitional equality for `Papers.arxiv_2203_12062.IsBonferroniTightenedControl`. -/
lemma isBonferroniTightenedControl_def {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u =
      ((∀ k < N, u k ∈ U) ∧
        ∀ k < N, ∀ row : Fin r,
          let _ := nonempty_scenarioFin J k
          (F_x *ᵥ nominalTrajectory A B x₀ u k) row +
            cvarTailRisk (jointPmf p k) ((ε - zetaStar p α k) / r)
              (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row) ≤
              g_x row) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsBonferroniTightenedControl`. -/
@[simp, grind =]
lemma isBonferroniTightenedControl_iff {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ↔
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N, ∀ row : Fin r,
          let _ := nonempty_scenarioFin J k
          (F_x *ᵥ nominalTrajectory A B x₀ u k) row +
            cvarTailRisk (jointPmf p k) ((ε - zetaStar p α k) / r)
              (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row) ≤
              g_x row :=
  Iff.rfl

/-- Control feasibility for the offline batch-norm tightened MPC problem (`tight DRMPC`,
Remark 2). -/
def IsTightDRMPCControl {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  let _ : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N, ∀ row : Fin r,
      (F_x *ᵥ nominalTrajectory A B x₀ u k) row +
        (∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) row)) *
          cvarTailRisk p ((ε - zetaStar p α k) / r) (fun a ↦ vecLinfNorm (δ_vals a)) ≤
        g_x row

/-- Definitional equality for `Papers.arxiv_2203_12062.IsTightDRMPCControl`. -/
lemma isTightDRMPCControl_def {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsTightDRMPCControl A B D F_x g_x U δ_vals p α ε N x₀ u =
      (let _ : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N, ∀ row : Fin r,
          (F_x *ᵥ nominalTrajectory A B x₀ u k) row +
            (∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) row)) *
              cvarTailRisk p ((ε - zetaStar p α k) / r) (fun a ↦ vecLinfNorm (δ_vals a)) ≤
            g_x row) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsTightDRMPCControl`. -/
@[simp, grind =]
lemma isTightDRMPCControl_iff {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsTightDRMPCControl A B D F_x g_x U δ_vals p α ε N x₀ u ↔
      let _ : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N, ∀ row : Fin r,
          (F_x *ᵥ nominalTrajectory A B x₀ u k) row +
            (∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) row)) *
              cvarTailRisk p ((ε - zetaStar p α k) / r) (fun a ↦ vecLinfNorm (δ_vals a)) ≤
            g_x row :=
  Iff.rfl

/-- Full quadratic-program feasibility predicate for Problem 2 (`eq:mpc2`) in the scalar
state-constraint case (`r = 1`). -/
def IsProblem2ScalarFeasible {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin 1) (Fin n_x) ℝ) (g_x : Fin 1 → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : Prop :=
  IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
    IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s

/-- Definitional equality for `Papers.arxiv_2203_12062.IsProblem2ScalarFeasible`. -/
lemma isProblem2ScalarFeasible_def {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin 1) (Fin n_x) ℝ) (g_x : Fin 1 → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    IsProblem2ScalarFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s =
      (IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsProblem2ScalarFeasible`. -/
@[simp, grind =]
lemma isProblem2ScalarFeasible_iff {n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {F_x : Matrix (Fin 1) (Fin n_x) ℝ} {g_x : Fin 1 → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ} :
    IsProblem2ScalarFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s ↔
      IsScalarTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s :=
  Iff.rfl

/-- Full quadratic-program feasibility predicate for Problem 2 (`eq:mpc2`) using worst-row
CVaR tightening (`NeZero r`). -/
def IsProblem2WorstRowFeasible {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : Prop :=
  IsWorstRowTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
    IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s

/-- Definitional equality for `Papers.arxiv_2203_12062.IsProblem2WorstRowFeasible`. -/
lemma isProblem2WorstRowFeasible_def {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    IsProblem2WorstRowFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s =
      (IsWorstRowTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsProblem2WorstRowFeasible`. -/
@[simp, grind =]
lemma isProblem2WorstRowFeasible_iff {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ} :
    IsProblem2WorstRowFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s ↔
      IsWorstRowTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s :=
  Iff.rfl

/-- Full quadratic-program feasibility predicate for Problem 2 (`eq:mpc2`) using Bonferroni
multi-row CVaR tightening. -/
def IsProblem2BonferroniFeasible {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : Prop :=
  IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
    IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s

/-- Definitional equality for `Papers.arxiv_2203_12062.IsProblem2BonferroniFeasible`. -/
lemma isProblem2BonferroniFeasible_def {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s =
      (IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsProblem2BonferroniFeasible`. -/
@[simp, grind =]
lemma isProblem2BonferroniFeasible_iff {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ} :
    IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s ↔
      IsBonferroniTightenedControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s :=
  Iff.rfl

/-- Full quadratic-program feasibility predicate for offline norm-tightened DRMPC
(`tight DRMPC`). -/
def IsTightDRMPCFeasible {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : Prop :=
  IsTightDRMPCControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
    IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s

/-- Definitional equality for `Papers.arxiv_2203_12062.IsTightDRMPCFeasible`. -/
lemma isTightDRMPCFeasible_def {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ)
    (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    IsTightDRMPCFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s =
      (IsTightDRMPCControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsTightDRMPCFeasible`. -/
@[simp, grind =]
lemma isTightDRMPCFeasible_iff {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ} :
    IsTightDRMPCFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s ↔
      IsTightDRMPCControl A B D F_x g_x U δ_vals p α ε N x₀ u ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s :=
  Iff.rfl

end Problem2Definitions

/-! ### Theorem 1: Feasibility of Problem 1 and cost upper bounds -/

section FeasibilityTheorems

/-- Theorem 1 (scalar state constraint `r = 1`): any feasible solution `(u, m, z, s)` to the
reformulated quadratic program `IsProblem2ScalarFeasible` yields a feasible control sequence `u`
for Problem 1 (`IsProblem1Feasible`) whose TVD objective is bounded above by `problem2Obj`. -/
theorem theorem1_scalar_feasible {n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin 1) (Fin n_x) ℝ} {g_x : Fin 1 → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, 0 ≤ ε - zetaStar p α k)
    {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ}
    (hfeas : IsProblem2ScalarFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u ∧
      problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u ≤
        problem2Obj A B Q R p α N x₀ u m z s := by
  rcases hfeas with ⟨⟨huU, hcvar⟩, hcost⟩
  refine ⟨⟨huU, fun k hk ↦ ?_⟩, ?_⟩
  · exact lemma2_scalar_cvar_tighten hp ⟨hα.1.le, hα.2.le⟩ (hβ k hk) (hcvar k hk)
  · rw [problem2Obj_apply]
    exact problem1Objective_quad_le_costEpigraphObj A B D hQ R hp hα δ_vals N x₀ u hcost

/-- Theorem 1 (worst-row multi-row tightening, `NeZero r`): any feasible solution `(u, m, z, s)` to
`IsProblem2WorstRowFeasible` yields a feasible control sequence `u` for Problem 1
(`IsProblem1Feasible`) whose TVD objective is bounded above by `problem2Obj`. -/
theorem theorem1_worstRow_feasible {r n_x n_u n_d J : ℕ} [NeZero r] [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, 0 ≤ ε - zetaStar p α k)
    {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ}
    (hfeas : IsProblem2WorstRowFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u ∧
      problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u ≤
        problem2Obj A B Q R p α N x₀ u m z s := by
  rcases hfeas with ⟨⟨huU, hcvar⟩, hcost⟩
  refine ⟨⟨huU, fun k hk ↦ ?_⟩, ?_⟩
  · exact lemma2_worst_row_cvar_tighten hp ⟨hα.1.le, hα.2.le⟩ (hβ k hk) (hcvar k hk)
  · rw [problem2Obj_apply]
    exact problem1Objective_quad_le_costEpigraphObj A B D hQ R hp hα δ_vals N x₀ u hcost

/-- Theorem 1 (Bonferroni multi-row tightening): any feasible solution `(u, m, z, s)` to
`IsProblem2BonferroniFeasible` yields a feasible control sequence `u` for Problem 1
(`IsProblem1Feasible`) whose TVD objective is bounded above by `problem2Obj`. -/
theorem theorem1_bonferroni_feasible {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, 0 ≤ ε - zetaStar p α k)
    {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ}
    (hfeas : IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u ∧
      problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u ≤
        problem2Obj A B Q R p α N x₀ u m z s := by
  rcases hfeas with ⟨⟨huU, hcvar⟩, hcost⟩
  refine ⟨⟨huU, fun k hk ↦ ?_⟩, ?_⟩
  · exact lemma2_bonferroni_cvar_tighten hp ⟨hα.1.le, hα.2.le⟩ (hβ k hk) (hcvar k hk)
  · rw [problem2Obj_apply]
    exact problem1Objective_quad_le_costEpigraphObj A B D hQ R hp hα δ_vals N x₀ u hcost

/-- Theorem 1 (offline norm-tightened `tight DRMPC`): any feasible solution `(u, m, z, s)` to
`IsTightDRMPCFeasible` yields a feasible control sequence `u` for Problem 1
(`IsProblem1Feasible`) whose TVD objective is bounded above by `problem2Obj`. -/
theorem theorem1_tightDRMPC_feasible {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, ε - zetaStar p α k ∈ Set.Icc (0 : ℝ) 1)
    {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ}
    (hfeas : IsTightDRMPCFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u ∧
      problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u ≤
        problem2Obj A B Q R p α N x₀ u m z s := by
  rcases hfeas with ⟨hctrl, hcost⟩
  rw [isTightDRMPCControl_iff] at hctrl
  rcases hctrl with ⟨huU, hcvar⟩
  refine ⟨⟨huU, fun k hk ↦ ?_⟩, ?_⟩
  · exact remark2_offline_horizon_tighten hp ⟨hα.1.le, hα.2.le⟩ (hβ k hk) (hcvar k hk)
  · rw [problem2Obj_apply]
    exact problem1Objective_quad_le_costEpigraphObj A B D hQ R hp hα δ_vals N x₀ u hcost

/-- Explicit distributionally robust chance-constraint guarantee for any feasible solution of
`IsProblem2BonferroniFeasible`: at every step `k < N` and for every distribution `q` in the
total-variation ambiguity ball `tvAmbiguitySet (jointPmf p k) α`, the state constraint holds with
probability at least `1 - ε`. -/
theorem theorem1_bonferroni_drcc {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {F_x : Matrix (Fin r) (Fin n_x) ℝ} {g_x : Fin r → ℝ}
    {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    (hβ : ∀ k < N, 0 ≤ ε - zetaStar p α k)
    {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ} {m z : ℝ} {s : (Fin N → Fin J) → ℝ}
    (hfeas : IsProblem2BonferroniFeasible A B D Q F_x g_x U δ_vals p α ε N x₀ u m z s) :
    ∀ k < N,
      let _ := nonempty_scenarioFin J k
      ∀ q ∈ ProbabilityTheory.tvAmbiguitySet (jointPmf p k) α,
        1 - ε ≤ ∑ j : Fin k → Fin J,
          {j | scenarioState A B D x₀ u δ_vals k j ∈
            stateConstraintSet F_x g_x}.indicator q j := by
  have hp1 := (theorem1_bonferroni_feasible hQ R hp hα hβ hfeas).1
  intro k hk
  let _ := nonempty_scenarioFin J k
  exact (forall_mem_tvAmbiguitySet_safe_iff_tvRisk_unsafeIndicator_le
    (isProbDist_jointPmf hp k) ⟨hα.1.le, hα.2.le⟩ (stateConstraintSet F_x g_x)
    (scenarioState A B D x₀ u δ_vals k) ε).mpr (hp1.2 k hk)

end FeasibilityTheorems

end Papers.arxiv_2203_12062
