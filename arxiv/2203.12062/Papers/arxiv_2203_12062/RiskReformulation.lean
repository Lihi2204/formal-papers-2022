module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.ProblemAndBatch
public import Papers.arxiv_2203_12062.Preliminaries

/-!
# Total-Variation Risk Reformulation (`arXiv:2203.12062v3`)

Formalization of Section 4 (`MPC reformulation`: Lemma  and Remark 1)
of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, *Distributionally Robust Model
Predictive Control with Total Variation Distance* (`arXiv:2203.12062v3`,
`main.tex`).

## Main declarations

- **Dual risk-tightening program and $\zeta_k^*$**:
  `Papers.arxiv_2203_12062.IsLemma1DualFeasible`,
  `Papers.arxiv_2203_12062.lemma1DualObj`,
  `Papers.arxiv_2203_12062.zetaStar`,
  `Papers.arxiv_2203_12062.lemma1_dual_min_eq`,
  `Papers.arxiv_2203_12062.zetaStar_eq_alpha`,
  `Papers.arxiv_2203_12062.zetaStar_nonneg`,
  `Papers.arxiv_2203_12062.not_prob_add_zetaStar_le_of_lt`,
  `Papers.arxiv_2203_12062.lemma1_risk_reformulation`,
  `Papers.arxiv_2203_12062.lemma1_drcc_reformulation`,
  `Papers.arxiv_2203_12062.lemma1_risk_reformulation_of_feasible`,
  `Papers.arxiv_2203_12062.exists_lemma1_risk_reformulation_fin2`.

## Source correspondence

-  and  (Section 4, total-variation risk
  upper-bound program):
  `Papers.arxiv_2203_12062.IsLemma1DualFeasible`,
  `Papers.arxiv_2203_12062.lemma1DualObj`,
  `Papers.arxiv_2203_12062.zetaStar`,
  `Papers.arxiv_2203_12062.lemma1_dual_min_eq`,
  `Papers.arxiv_2203_12062.zetaStar_eq_alpha`,
  `Papers.arxiv_2203_12062.lemma1_risk_reformulation`,
  `Papers.arxiv_2203_12062.lemma1_drcc_reformulation`,
  `Papers.arxiv_2203_12062.lemma1_risk_reformulation_of_feasible`.
- Remark 1 (Section 4, nonnegativity and feasibility threshold $\epsilon \ge \zeta_k^*$):
  `Papers.arxiv_2203_12062.zetaStar_nonneg`,
  `Papers.arxiv_2203_12062.not_prob_add_zetaStar_le_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### Dual risk-tightening program and Lemma 1 -/

section Lemma1

/-- Dual feasibility predicate for the total-variation risk upper-bound program:
`0 ≤ λ₁ j`, `0 ≤ λ₂`, `-λ₂ * p_k j - ν * p_k j - λ₁ j ≤ 0`, and
`p_k j ≤ λ₂ * p_k j - ν * p_k j - λ₁ j` for every scenario `j : Ω`. -/
def IsLemma1DualFeasible {Ω : Type*} (p_k : Ω → ℝ) («λ₁» : Ω → ℝ) («λ₂» ν : ℝ) : Prop :=
  (∀ j, 0 ≤ «λ₁» j) ∧ 0 ≤ «λ₂» ∧
    (∀ j, -«λ₂» * p_k j - ν * p_k j - «λ₁» j ≤ 0) ∧
    (∀ j, p_k j ≤ «λ₂» * p_k j - ν * p_k j - «λ₁» j)

/-- Definitional equality for `Papers.arxiv_2203_12062.IsLemma1DualFeasible`. -/
lemma isLemma1DualFeasible_def {Ω : Type*} (p_k : Ω → ℝ) («λ₁» : Ω → ℝ) («λ₂» ν : ℝ) :
    IsLemma1DualFeasible p_k «λ₁» «λ₂» ν =
      ((∀ j, 0 ≤ «λ₁» j) ∧ 0 ≤ «λ₂» ∧
        (∀ j, -«λ₂» * p_k j - ν * p_k j - «λ₁» j ≤ 0) ∧
        (∀ j, p_k j ≤ «λ₂» * p_k j - ν * p_k j - «λ₁» j)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2203_12062.IsLemma1DualFeasible`. -/
@[simp, grind =]
lemma isLemma1DualFeasible_iff {Ω : Type*} {p_k : Ω → ℝ} {«λ₁» : Ω → ℝ} {«λ₂» ν : ℝ} :
    IsLemma1DualFeasible p_k «λ₁» «λ₂» ν ↔
      (∀ j, 0 ≤ «λ₁» j) ∧ 0 ≤ «λ₂» ∧
        (∀ j, -«λ₂» * p_k j - ν * p_k j - «λ₁» j ≤ 0) ∧
        (∀ j, p_k j ≤ «λ₂» * p_k j - ν * p_k j - «λ₁» j) :=
  Iff.rfl

/-- Dual objective value `(∑ j : Ω, λ₁ j) + 2 * λ₂ * α` for the total-variation risk
upper-bound program. -/
def lemma1DualObj {Ω : Type*} [Fintype Ω] (α : ℝ) («λ₁» : Ω → ℝ) («λ₂» : ℝ) : ℝ :=
  (∑ j : Ω, «λ₁» j) + 2 * «λ₂» * α

/-- Definitional equality for `Papers.arxiv_2203_12062.lemma1DualObj`. -/
lemma lemma1DualObj_def {Ω : Type*} [Fintype Ω] (α : ℝ) («λ₁» : Ω → ℝ) («λ₂» : ℝ) :
    lemma1DualObj α «λ₁» «λ₂» = (∑ j : Ω, «λ₁» j) + 2 * «λ₂» * α :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.lemma1DualObj`. -/
@[simp, grind =]
lemma lemma1DualObj_apply {Ω : Type*} [Fintype Ω] (α : ℝ) («λ₁» : Ω → ℝ) («λ₂» : ℝ) :
    lemma1DualObj α «λ₁» «λ₂» = (∑ j : Ω, «λ₁» j) + 2 * «λ₂» * α :=
  rfl

/-- Optimal value $\zeta_k^*$ of the dual risk-tightening linear program over horizon `k` for
nominal step distribution `p : Fin J → ℝ` and total-variation radius `α : ℝ`. -/
noncomputable def zetaStar {J : ℕ} (p : Fin J → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ («λ₁» : (Fin k → Fin J) → ℝ) («λ₂» ν : ℝ),
    IsLemma1DualFeasible (jointPmf p k) «λ₁» «λ₂» ν ∧ lemma1DualObj α «λ₁» «λ₂» = r}

/-- Definitional equality for `Papers.arxiv_2203_12062.zetaStar`. -/
lemma zetaStar_def {J : ℕ} (p : Fin J → ℝ) (α : ℝ) (k : ℕ) :
    zetaStar p α k =
      sInf {r : ℝ | ∃ («λ₁» : (Fin k → Fin J) → ℝ) («λ₂» ν : ℝ),
        IsLemma1DualFeasible (jointPmf p k) «λ₁» «λ₂» ν ∧ lemma1DualObj α «λ₁» «λ₂» = r} :=
  rfl

/-- Exact attainment and optimality of `α` for the dual risk-tightening program over `jointPmf p k`
when `hp : ProbabilityTheory.IsProbDist p` and `0 ≤ α`. -/
theorem lemma1_dual_min_eq {J : ℕ} [NeZero J] {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    IsLeast
      {r : ℝ | ∃ («λ₁» : (Fin k → Fin J) → ℝ) («λ₂» ν : ℝ),
        IsLemma1DualFeasible (jointPmf p k) «λ₁» «λ₂» ν ∧ lemma1DualObj α «λ₁» «λ₂» = r}
      α := by
  refine ⟨⟨0, 1 / 2, -(1 / 2), ⟨fun _ ↦ le_rfl, by norm_num, fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩, ?_⟩
  · have hzero : -(1 / 2 : ℝ) * jointPmf p k j - (-(1 / 2 : ℝ)) * jointPmf p k j - 0 = 0 := by
      ring
    exact hzero.le
  · have hid : jointPmf p k j =
        (1 / 2 : ℝ) * jointPmf p k j - (-(1 / 2 : ℝ)) * jointPmf p k j - 0 := by
      ring
    exact hid.le
  · simp [lemma1DualObj_apply]
  · rintro r ⟨lam1, lam2, ν, hfeas, rfl⟩
    rw [isLemma1DualFeasible_iff] at hfeas
    rcases hfeas with ⟨hlam1, _, hlo, hhi⟩
    have hpt : ∀ j : Fin k → Fin J, jointPmf p k j ≤ 2 * lam2 * jointPmf p k j := by
      intro j
      linarith [hlo j, hhi j]
    have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
    let j₀ : Fin k → Fin J := fun _ ↦ ⟨0, NeZero.pos J⟩
    have hsum_le : (∑ j : Fin k → Fin J, jointPmf p k j) ≤
        ∑ j : Fin k → Fin J, 2 * lam2 * jointPmf p k j := by
      rw [← Finset.add_sum_erase Finset.univ (jointPmf p k) (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ 2 * lam2 * jointPmf p k j)
          (Finset.mem_univ j₀)]
      exact add_le_add (hpt j₀) (Finset.sum_le_sum fun j _ ↦ hpt j)
    have hsum : (1 : ℝ) ≤ 2 * lam2 := by
      calc (1 : ℝ)
          = ∑ j : Fin k → Fin J, jointPmf p k j := hp_k.sum_eq_one.symm
        _ ≤ ∑ j : Fin k → Fin J, 2 * lam2 * jointPmf p k j := hsum_le
        _ = 2 * lam2 * ∑ j : Fin k → Fin J, jointPmf p k j := by
            rw [← Finset.mul_sum]
        _ = 2 * lam2 := by rw [hp_k.sum_eq_one, mul_one]
    have hlam1_sum : 0 ≤ ∑ j : Fin k → Fin J, lam1 j :=
      Finset.sum_nonneg fun j _ ↦ hlam1 j
    rw [lemma1DualObj_apply]
    calc α
        = 0 + 1 * α := by ring
      _ ≤ (∑ j : Fin k → Fin J, lam1 j) + 2 * lam2 * α :=
          add_le_add hlam1_sum (mul_le_mul_of_nonneg_right hsum hα)

/-- Closed-form evaluation `zetaStar p α k = α` for any probability distribution `p` and
`0 ≤ α`. -/
theorem zetaStar_eq_alpha {J : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    zetaStar p α k = α := by
  let _ := neZero_of_isProbDist hp
  rw [zetaStar_def]
  exact (lemma1_dual_min_eq hp hα k).csInf_eq

/-- Nonnegativity `0 ≤ zetaStar p α k` for any probability distribution `p` and `0 ≤ α`. -/
theorem zetaStar_nonneg {J : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ zetaStar p α k := by
  rw [zetaStar_eq_alpha hp hα k]
  exact hα

/-- Infeasibility threshold: when `ε < zetaStar p α k`, no control sequence `u` can satisfy the
tightened nominal violation bound `P(x_k ∉ X) + zetaStar p α k ≤ ε`. -/
theorem not_prob_add_zetaStar_le_of_lt {r n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (x₀ : Fin n_x → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α ε : ℝ} (hα : 0 ≤ α) {k : ℕ} (hε : ε < zetaStar p α k) :
    ¬ ∃ u : ℕ → Fin n_u → ℝ,
      (∑ j : Fin k → Fin J,
        {j | scenarioState A B D x₀ u δ_vals k j ∉
          stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) +
        zetaStar p α k ≤ ε := by
  rintro ⟨u, hu⟩
  rw [zetaStar_eq_alpha hp hα k] at hu hε
  have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
  have hprob_nn : 0 ≤ ∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j :=
    Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp_k.nonneg _) j
  linarith

private lemma tvRisk_unsafeIndicator_le_sum_add_alpha {Ω X : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (S : Set X) [DecidablePred (· ∈ S)] (x : Ω → X) :
    ProbabilityTheory.tvRisk q α (fun ω ↦ unsafeIndicator S (x ω)) ≤
      (∑ ω : Ω, {ω | x ω ∉ S}.indicator q ω) + α := by
  let Z : Ω → ℝ := fun ω ↦ unsafeIndicator S (x ω)
  obtain ⟨p, hp, hsum⟩ := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hq hα Z).1
  dsimp only at hsum
  rw [← hsum]
  have hpt : ∀ ω : Ω, p ω * Z ω ≤ {ω | x ω ∉ S}.indicator q ω + max (p ω - q ω) 0 := by
    intro ω
    dsimp only [Z]
    by_cases hx : x ω ∈ S
    · have hnot : ω ∉ {ω | x ω ∉ S} := not_not.mpr hx
      rw [unsafeIndicator_apply, ite_eq_left hx, mul_zero, Set.indicator_of_notMem hnot,
        zero_add]
      exact le_max_right _ _
    · have hmem : ω ∈ {ω | x ω ∉ S} := hx
      rw [unsafeIndicator_apply, ite_eq_right hx, mul_one, Set.indicator_of_mem hmem]
      linarith [le_max_left (p ω - q ω) 0]
  calc ∑ ω : Ω, p ω * Z ω
      ≤ ∑ ω : Ω, ({ω | x ω ∉ S}.indicator q ω + max (p ω - q ω) 0) :=
        Finset.sum_le_sum fun ω _ ↦ hpt ω
    _ = (∑ ω : Ω, {ω | x ω ∉ S}.indicator q ω) + ∑ ω : Ω, max (p ω - q ω) 0 :=
        Finset.sum_add_distrib
    _ = (∑ ω : Ω, {ω | x ω ∉ S}.indicator q ω) + ProbabilityTheory.finTvDist p q := by
        rw [ProbabilityTheory.finTvDist_eq_sum_max_sub hp.1 hq]
    _ ≤ (∑ ω : Ω, {ω | x ω ∉ S}.indicator q ω) + α :=
        add_le_add le_rfl hp.2

/-- Risk reformulation (Lemma 1): if the nominal constraint-violation probability plus
`zetaStar p α k` is at most `ε`, then the total-variation risk of `unsafeIndicator` is at most
`ε`. -/
theorem lemma1_risk_reformulation {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hle : (∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) +
      zetaStar p α k ≤ ε) :
    ProbabilityTheory.tvRisk (jointPmf p k) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals k j)) ≤ ε := by
  let _ := nonempty_scenarioFin J k
  have hle' : (∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) + α ≤ ε := by
    rwa [zetaStar_eq_alpha hp hα.1 k] at hle
  exact (tvRisk_unsafeIndicator_le_sum_add_alpha (isProbDist_jointPmf hp k) hα
    (stateConstraintSet F_x g_x) (scenarioState A B D x₀ u δ_vals k)).trans hle'

/-- Distributionally robust chance-constraint reformulation: under the tightened nominal violation
bound of `Papers.arxiv_2203_12062.lemma1_risk_reformulation`, the state constraint holds with
probability at least `1 - ε` uniformly over `tvAmbiguitySet (jointPmf p k) α`. -/
theorem lemma1_drcc_reformulation {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hle : (∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) +
      zetaStar p α k ≤ ε) :
    ∀ q ∈ ProbabilityTheory.tvAmbiguitySet (jointPmf p k) α,
      1 - ε ≤ ∑ j : Fin k → Fin J,
        {j | scenarioState A B D x₀ u δ_vals k j ∈
          stateConstraintSet F_x g_x}.indicator q j := by
  let _ := nonempty_scenarioFin J k
  exact (forall_mem_tvAmbiguitySet_safe_iff_tvRisk_unsafeIndicator_le
    (isProbDist_jointPmf hp k) hα (stateConstraintSet F_x g_x)
    (scenarioState A B D x₀ u δ_vals k) ε).mpr
    (lemma1_risk_reformulation hp hα hle)

/-- Weak-duality variant of `Papers.arxiv_2203_12062.lemma1_risk_reformulation`: any dual feasible
tuple `(λ₁, λ₂, ν)` satisfying `IsLemma1DualFeasible (jointPmf p k) λ₁ λ₂ ν` yields a valid upper
bound when `zetaStar p α k` is replaced by `lemma1DualObj α λ₁ λ₂`. -/
theorem lemma1_risk_reformulation_of_feasible {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    {«λ₁» : (Fin k → Fin J) → ℝ} {«λ₂» ν : ℝ}
    (hfeas : IsLemma1DualFeasible (jointPmf p k) «λ₁» «λ₂» ν)
    (hle : (∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) +
      lemma1DualObj α «λ₁» «λ₂» ≤ ε) :
    ProbabilityTheory.tvRisk (jointPmf p k) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals k j)) ≤ ε := by
  have hmin : α ≤ lemma1DualObj α «λ₁» «λ₂» :=
    (lemma1_dual_min_eq hp hα.1 k).2 ⟨«λ₁», «λ₂», ν, hfeas, rfl⟩
  have hle' : (∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) +
      zetaStar p α k ≤ ε := by
    rw [zetaStar_eq_alpha hp hα.1 k]
    linarith
  exact lemma1_risk_reformulation hp hα hle'

/-- Non-vacuity witness for `lemma1_risk_reformulation` on a coupled 2-state linear system. -/
theorem exists_lemma1_risk_reformulation_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ) (F_x : Matrix (Fin 2) (Fin 2) ℝ)
      (g_x : Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (δ_vals : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ),
      ProbabilityTheory.IsProbDist p ∧
        (∑ j : Fin 1 → Fin 2,
          {j | scenarioState A B D x₀ u δ_vals 1 j ∉
            stateConstraintSet F_x g_x}.indicator (jointPmf p 1) j) +
          zetaStar p (1 / 4) 1 ≤ 1 / 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else -(1 / 4)
  let F_x : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g_x : Fin 2 → ℝ := fun _ ↦ 1
  let δ_vals : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 else 1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  refine ⟨A, B, D, F_x, g_x, 0, 0, δ_vals, p, hp, ?_⟩
  rw [zetaStar_eq_alpha hp (by norm_num) 1]
  have hzero : ∀ j : Fin 1 → Fin 2,
      scenarioState A B D 0 0 δ_vals 1 j ∈ stateConstraintSet F_x g_x := by
    intro j
    rw [mem_stateConstraintSet_iff]
    intro i
    rw [scenarioState_succ, scenarioState_zero]
    have hj : j 0 = 0 ∨ j 0 = 1 := Fin.exists_fin_two.mp ⟨j 0, rfl⟩
    rcases hj with h0 | h0 <;> fin_cases i <;>
      simp [A, B, D, F_x, g_x, δ_vals, h0, Matrix.mulVec, dotProduct] <;> norm_num
  have hind : (∑ j : Fin 1 → Fin 2,
      {j | scenarioState A B D 0 0 δ_vals 1 j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p 1) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun hj ↦ (Set.mem_ofPred_eq.mp hj) (hzero j)) (jointPmf p 1)
  rw [hind, zero_add]
  norm_num

end Lemma1

end Papers.arxiv_2203_12062
