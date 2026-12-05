module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15907.EdgeUniqueness

/-!
# Comparative Statics of CBCP Equilibria (Section 5)

This module formalizes Section 5 of Jalota, Lazarus, Bayen, and
Pavone (`arXiv:2210.15907v1`) under standard Lean axioms:

- Section 5.1: Lemma 5,
  showing that increasing the express-lane toll at a single period `t` weakly decreases the
  aggregate equilibrium express-lane flow at `t`, together with the uniform-toll footnote
  extension.
- Section 5.2: Definition 3 of the
  substitutes condition (`SatisfiesSubstitutesCondition`), the all-ineligible remark
  (`satisfiesSubstitutesCondition_of_isEmpty`), and Proposition 1, proved via an explicit
  strictly increasing, strictly
  convex `bprLatency` witness with time-invariant eligible VoT.
- Section 5.3: Lemma 6,
  showing that increasing the eligible-user travel credit budget weakly increases aggregate
  equilibrium express-lane flows in every period, and Proposition 2, showing via an explicit
  strictly increasing, strictly
  convex `bprLatency` witness that higher budgets can strictly increase eligible-user travel costs.

## Main declarations

- `Papers.arxiv_2210_15907.edgeFlow_le_of_singleToll_le`,
  `Papers.arxiv_2210_15907.edgeFlow_le_of_singleToll_lt`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_le_of_singleToll_le`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_le_of_singleToll_lt`.
- `Papers.arxiv_2210_15907.edgeFlow_le_of_uniformToll_le`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_le_of_uniformToll_le`.
- `Papers.arxiv_2210_15907.SatisfiesSubstitutesCondition`,
  `Papers.arxiv_2210_15907.satisfiesSubstitutesCondition_def`,
  `Papers.arxiv_2210_15907.satisfiesSubstitutesCondition_iff_uniqueEquilibriumEdgeFlow`,
  `Papers.arxiv_2210_15907.satisfiesSubstitutesCondition_iff_uniqueEquilibriumEdgeFlow_of_cont`,
  `Papers.arxiv_2210_15907.satisfiesSubstitutesCondition_of_isEmpty`,
  `Papers.arxiv_2210_15907.substitutes_violation_timeInvariant`.
- `Papers.arxiv_2210_15907.edgeFlow_le_of_budget_le`,
  `Papers.arxiv_2210_15907.edgeFlow_le_of_budget_lt`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_le_of_budget_le`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_le_of_budget_lt`,
  `Papers.arxiv_2210_15907.eligibleCost_nonMonotone_in_budget`.

## Source correspondence

Corresponds to `Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`):

- Lemma 5 (`\label{lem:TollMonotonicity}`, Appendix C.5 `\label{apdx:PfmonotonicityTolls}`):
  `edgeFlow_le_of_singleToll_le`, `edgeFlow_le_of_singleToll_lt`, and
  `uniqueEquilibriumEdgeFlow_le_of_singleToll_lt`.
- Lemma 5 uniform-toll footnote: `edgeFlow_le_of_uniformToll_le` and
  `uniqueEquilibriumEdgeFlow_le_of_uniformToll_le`.
- Definition 3 and Section 5.2 all-ineligible remark:
  `SatisfiesSubstitutesCondition` and `satisfiesSubstitutesCondition_of_isEmpty`.
- Proposition 1 (`\label{prop:SubstitutesViolation}`,
  Appendix C.6 `\label{apdx:pfSubstitutesViolation}`): `substitutes_violation_timeInvariant`.
- Lemma 6 (`\label{lem:BudgetMonotonicity}`, Appendix C.7 `\label{apdx:pfBudgetMonotonicity}`):
  `edgeFlow_le_of_budget_le`, `edgeFlow_le_of_budget_lt`, and
  `uniqueEquilibriumEdgeFlow_le_of_budget_lt`.
- Proposition 2 (`\label{prop:nonMonotonicityBudget}`,
  Appendix C.8 `\label{apdx:pfBudgetMonViolation}`): `eligibleCost_nonMonotone_in_budget`.

## Formalization Notes

Lemmas 5 and 6 require positive VoTs (`0 < v s g`), strict monotonicity of latencies
(`StrictMonoOn (l e) (Set.Ici 0)`), and nonnegative tolls and budgets (`0 ≤ τ`, `0 ≤ B`),
matching Lemma 4 (`Papers.arxiv_2210_15907.EdgeUniqueness`).
-/

@[expose] public section

namespace Papers.arxiv_2210_15907

/-! ### Toll Monotonicity -/

section TollMonotonicity

/-- Weak single-period toll monotonicity: if the express-lane toll increases at a single period
`t` (`τ t ≤ τ' t`) while all other tolls remain fixed, then the aggregate equilibrium express-lane
flow at period `t` weakly decreases. -/
theorem edgeFlow_le_of_singleToll_le {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ τ' : Fin T → ℝ}
    (hτ : ∀ s, 0 ≤ τ s) (hτ' : ∀ s, 0 ≤ τ' s) {B : ℝ} (hB : 0 ≤ B) {t : Fin T}
    (ht_le : τ t ≤ τ' t) (ht_eq : ∀ t', t' ≠ t → τ' t' = τ t')
    {y y' : Flow GE GI T} (hy : IsCBCPEquilibrium v l τ B y)
    (hy' : IsCBCPEquilibrium v l τ' B y') :
    edgeFlow y' (0, t) ≤ edgeFlow y (0, t) := by
  by_contra! hlt
  have hτ_le : ∀ s, τ s ≤ τ' s := fun s ↦ by
    by_cases hst : s = t
    · subst hst; exact ht_le
    · exact (ht_eq s hst).symm.le
  have h_out : ∀ s, edgeFlow y' (0, s) ≤ edgeFlow y (0, s) → τ' s = τ s := fun s hs ↦ by
    have hne : s ≠ t := fun hst ↦ by subst hst; linarith
    exact ht_eq s hne
  have h_all := cbcp_edgeFlow_le_of_tolls_budgets hv hl hτ' hτ hτ_le hB hB le_rfl hy' hy h_out
  linarith [h_all t]

/-- Strict single-period toll monotonicity: if the express-lane toll strictly increases at a single
period `t` (`τ t < τ' t`) while all other tolls remain fixed, then the aggregate equilibrium
express-lane flow at period `t` weakly decreases. -/
theorem edgeFlow_le_of_singleToll_lt {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ τ' : Fin T → ℝ}
    (hτ : ∀ s, 0 ≤ τ s) (hτ' : ∀ s, 0 ≤ τ' s) {B : ℝ} (hB : 0 ≤ B) {t : Fin T}
    (ht_lt : τ t < τ' t) (ht_eq : ∀ t', t' ≠ t → τ' t' = τ t')
    {y y' : Flow GE GI T} (hy : IsCBCPEquilibrium v l τ B y)
    (hy' : IsCBCPEquilibrium v l τ' B y') :
    edgeFlow y' (0, t) ≤ edgeFlow y (0, t) :=
  edgeFlow_le_of_singleToll_le hv hl hτ hτ' hB ht_lt.le ht_eq hy hy'

/-- Single-period toll monotonicity for `uniqueEquilibriumEdgeFlow` under `τ t ≤ τ' t`. -/
theorem uniqueEquilibriumEdgeFlow_le_of_singleToll_le {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) (hlc : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    {τ τ' : Fin T → ℝ} (hτ : ∀ s, 0 ≤ τ s) (hτ' : ∀ s, 0 ≤ τ' s) {B : ℝ} (hB : 0 ≤ B)
    {t : Fin T} (ht_le : τ t ≤ τ' t) (ht_eq : ∀ t', t' ≠ t → τ' t' = τ t') :
    uniqueEquilibriumEdgeFlow GE GI v l τ' B (0, t) ≤
      uniqueEquilibriumEdgeFlow GE GI v l τ B (0, t) := by
  obtain ⟨y, hy⟩ := exists_isCBCPEquilibrium GE GI v hlc τ hB
  obtain ⟨y', hy'⟩ := exists_isCBCPEquilibrium GE GI v hlc τ' hB
  rw [← uniqueEquilibriumEdgeFlow_spec hv hl hτ hB hy,
    ← uniqueEquilibriumEdgeFlow_spec hv hl hτ' hB hy']
  exact edgeFlow_le_of_singleToll_le hv hl hτ hτ' hB ht_le ht_eq hy hy'

/-- Single-period toll monotonicity for `uniqueEquilibriumEdgeFlow` under `τ t < τ' t`. -/
theorem uniqueEquilibriumEdgeFlow_le_of_singleToll_lt {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) (hlc : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    {τ τ' : Fin T → ℝ} (hτ : ∀ s, 0 ≤ τ s) (hτ' : ∀ s, 0 ≤ τ' s) {B : ℝ} (hB : 0 ≤ B)
    {t : Fin T} (ht_lt : τ t < τ' t) (ht_eq : ∀ t', t' ≠ t → τ' t' = τ t') :
    uniqueEquilibriumEdgeFlow GE GI v l τ' B (0, t) ≤
      uniqueEquilibriumEdgeFlow GE GI v l τ B (0, t) :=
  uniqueEquilibriumEdgeFlow_le_of_singleToll_le hv hl hlc hτ hτ' hB ht_lt.le ht_eq

/-- Uniform-toll monotonicity: if a time-invariant toll increases from `c` to `c'` (`0 ≤ c`,
`c ≤ c'`), then the aggregate equilibrium express-lane flow weakly decreases in every period. -/
theorem edgeFlow_le_of_uniformToll_le {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {c c' B : ℝ}
    (hc : 0 ≤ c) (hcc' : c ≤ c') (hB : 0 ≤ B) {y y' : Flow GE GI T}
    (hy : IsCBCPEquilibrium v l (fun _ ↦ c) B y)
    (hy' : IsCBCPEquilibrium v l (fun _ ↦ c') B y') :
    ∀ t : Fin T, edgeFlow y' (0, t) ≤ edgeFlow y (0, t) :=
  cbcp_edgeFlow_le_of_uniform_tolls hv hl hc hcc' hB hB le_rfl hy' hy

/-- Uniform-toll monotonicity for `uniqueEquilibriumEdgeFlow`. -/
theorem uniqueEquilibriumEdgeFlow_le_of_uniformToll_le {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) (hlc : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    {c c' B : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c') (hB : 0 ≤ B) :
    ∀ t : Fin T,
      uniqueEquilibriumEdgeFlow GE GI v l (fun _ ↦ c') B (0, t) ≤
        uniqueEquilibriumEdgeFlow GE GI v l (fun _ ↦ c) B (0, t) := by
  have hc' : 0 ≤ c' := hc.trans hcc'
  obtain ⟨y, hy⟩ := exists_isCBCPEquilibrium GE GI v hlc (fun _ ↦ c) hB
  obtain ⟨y', hy'⟩ := exists_isCBCPEquilibrium GE GI v hlc (fun _ ↦ c') hB
  intro t
  rw [← uniqueEquilibriumEdgeFlow_spec hv hl (fun _ ↦ hc) hB hy,
    ← uniqueEquilibriumEdgeFlow_spec hv hl (fun _ ↦ hc') hB hy']
  exact edgeFlow_le_of_uniformToll_le hv hl hc hcc' hB hy hy' t

end TollMonotonicity

/-! ### Substitutes Condition and Violation -/

section Substitutes

/-- Substitutes condition: CBCP equilibria for `(v, l, B)` satisfy the substitutes property if
raising the express-lane toll at a single period `t` (keeping all other periods fixed) weakly
increases the aggregate equilibrium express-lane flow at every `t' ≠ t`. -/
def SatisfiesSubstitutesCondition (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ (τ τ' : Fin T → ℝ) (t : Fin T) (y y' : Flow GE GI T),
    (∀ s, 0 ≤ τ s) → (∀ s, 0 ≤ τ' s) → τ t < τ' t → (∀ t', t' ≠ t → τ' t' = τ t') →
    IsCBCPEquilibrium v l τ B y → IsCBCPEquilibrium v l τ' B y' →
    ∀ t', t' ≠ t → edgeFlow y (0, t') ≤ edgeFlow y' (0, t')

/-- Definitional equality for `SatisfiesSubstitutesCondition`. -/
theorem satisfiesSubstitutesCondition_def (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (B : ℝ) :
    SatisfiesSubstitutesCondition GE GI v l B =
      ∀ (τ τ' : Fin T → ℝ) (t : Fin T) (y y' : Flow GE GI T),
        (∀ s, 0 ≤ τ s) → (∀ s, 0 ≤ τ' s) → τ t < τ' t → (∀ t', t' ≠ t → τ' t' = τ t') →
        IsCBCPEquilibrium v l τ B y → IsCBCPEquilibrium v l τ' B y' →
        ∀ t', t' ≠ t → edgeFlow y (0, t') ≤ edgeFlow y' (0, t') := rfl

/-- Characterization of `SatisfiesSubstitutesCondition` via `uniqueEquilibriumEdgeFlow`. -/
theorem satisfiesSubstitutesCondition_iff_uniqueEquilibriumEdgeFlow
    {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {B : ℝ} (hB : 0 ≤ B) :
    SatisfiesSubstitutesCondition GE GI v l B ↔
      ∀ (τ τ' : Fin T → ℝ) (t : Fin T),
        (∀ s, 0 ≤ τ s) → (∀ s, 0 ≤ τ' s) → τ t < τ' t → (∀ t', t' ≠ t → τ' t' = τ t') →
        (∃ y : Flow GE GI T, IsCBCPEquilibrium v l τ B y) →
        (∃ y' : Flow GE GI T, IsCBCPEquilibrium v l τ' B y') →
        ∀ t', t' ≠ t →
          uniqueEquilibriumEdgeFlow GE GI v l τ B (0, t') ≤
            uniqueEquilibriumEdgeFlow GE GI v l τ' B (0, t') := by
  rw [satisfiesSubstitutesCondition_def]
  constructor
  · intro h τ τ' t hτ hτ' hlt heq ⟨y, hy⟩ ⟨y', hy'⟩ t' ht'
    rw [← uniqueEquilibriumEdgeFlow_spec hv hl hτ hB hy,
      ← uniqueEquilibriumEdgeFlow_spec hv hl hτ' hB hy']
    exact h τ τ' t y y' hτ hτ' hlt heq hy hy' t' ht'
  · intro h τ τ' t y y' hτ hτ' hlt heq hy hy' t' ht'
    rw [uniqueEquilibriumEdgeFlow_spec hv hl hτ hB hy,
      uniqueEquilibriumEdgeFlow_spec hv hl hτ' hB hy']
    exact h τ τ' t hτ hτ' hlt heq ⟨y, hy⟩ ⟨y', hy'⟩ t' ht'

/-- Characterization of `SatisfiesSubstitutesCondition` via `uniqueEquilibriumEdgeFlow` when
latencies are continuous on `Set.Ici 0`. -/
theorem satisfiesSubstitutesCondition_iff_uniqueEquilibriumEdgeFlow_of_cont
    {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0))
    (hlc : ∀ e, ContinuousOn (l e) (Set.Ici 0)) {B : ℝ} (hB : 0 ≤ B) :
    SatisfiesSubstitutesCondition GE GI v l B ↔
      ∀ (τ τ' : Fin T → ℝ) (t : Fin T),
        (∀ s, 0 ≤ τ s) → (∀ s, 0 ≤ τ' s) → τ t < τ' t → (∀ t', t' ≠ t → τ' t' = τ t') →
        ∀ t', t' ≠ t →
          uniqueEquilibriumEdgeFlow GE GI v l τ B (0, t') ≤
            uniqueEquilibriumEdgeFlow GE GI v l τ' B (0, t') := by
  rw [satisfiesSubstitutesCondition_iff_uniqueEquilibriumEdgeFlow hv hl hB]
  constructor
  · intro h τ τ' t hτ hτ' hlt heq t' ht'
    exact h τ τ' t hτ hτ' hlt heq
      (exists_isCBCPEquilibrium GE GI v hlc τ hB)
      (exists_isCBCPEquilibrium GE GI v hlc τ' hB) t' ht'
  · intro h τ τ' t hτ hτ' hlt heq _ _ t' ht'
    exact h τ τ' t hτ hτ' hlt heq t' ht'

/-- When all users are ineligible (`[IsEmpty GE]`), the substitutes condition holds trivially:
ineligible users' travel decisions decouple across periods, so raising the express-lane toll at a
single period `t` cannot decrease the aggregate equilibrium express-lane flow at any period
`t' ≠ t`. -/
theorem satisfiesSubstitutesCondition_of_isEmpty {GE GI : Type*} [Fintype GE] [Fintype GI]
    [IsEmpty GE] {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g)
    {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) (B : ℝ) :
    SatisfiesSubstitutesCondition GE GI v l B := by
  intro τ τ' t y y' _ _ _ heq hy hy' t' ht'
  by_contra! hlt
  have helig := eligibleEdgeFlow_lt_of_edgeFlow_lt hv hl hy hy' (heq t' ht').le hlt
  simp only [eligibleEdgeFlow_def, Fintype.sum_empty, lt_self_iff_false] at helig

/-- Violation of the substitutes condition: even when eligible users have time-invariant positive
VoTs and latencies are strictly increasing and strictly convex BPR functions, raising the period-1
toll strictly reduces the aggregate equilibrium express-lane flow at period `0` from `3 / 2` to
`5 / 4`. -/
theorem substitutes_violation_timeInvariant :
    let v : Fin 2 → Unit ⊕ Unit → ℝ := fun t g ↦
      match g with
      | .inl () => 1
      | .inr () => if t = 0 then 100 else 1 / 10
    let l : Fin 2 → ℝ → ℝ := fun e ↦
      if e = 0 then bprLatency (1 / 10) 1 1 2 else bprLatency (11 / 10) (10 / 11) 1 4
    let τ : Fin 2 → ℝ := fun _ ↦ 2
    let τ' : Fin 2 → ℝ := fun s ↦ if s = 1 then 5 / 2 else 2
    let B : ℝ := 3
    let y : Flow Unit Unit 2 := WithLp.toLp 2 fun p ↦
      match p.1 with
      | .inl () =>
          if p.2.1 = 0 then (if p.2.2 = 0 then 1 / 2 else 1 / 2)
          else (if p.2.2 = 0 then 1 else 0)
      | .inr () =>
          if p.2.1 = 0 then (if p.2.2 = 0 then 1 else 0)
          else (if p.2.2 = 0 then 0 else 1)
    let y' : Flow Unit Unit 2 := WithLp.toLp 2 fun p ↦
      match p.1 with
      | .inl () =>
          if p.2.1 = 0 then (if p.2.2 = 0 then 1 / 4 else 3 / 4)
          else (if p.2.2 = 0 then 1 else 0)
      | .inr () =>
          if p.2.1 = 0 then (if p.2.2 = 0 then 1 else 0)
          else (if p.2.2 = 0 then 0 else 1)
    (∀ t g, 0 < v t g) ∧
    (∀ g t₁ t₂, v t₁ (.inl g) = v t₂ (.inl g)) ∧
    (∀ e, StrictMonoOn (l e) (Set.Ici 0)) ∧
    (∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e)) ∧
    (∀ s, 0 < τ s) ∧ (∀ s, 0 < τ' s) ∧ (0 < B) ∧
    τ 1 < τ' 1 ∧ τ' 0 = τ 0 ∧ (∀ t', t' ≠ 1 → τ' t' = τ t') ∧
    IsCBCPEquilibrium v l τ B y ∧ IsCBCPEquilibrium v l τ' B y' ∧
    (∀ y₁ y₂ : Flow Unit Unit 2,
      IsCBCPEquilibrium v l τ B y₁ → IsCBCPEquilibrium v l τ' B y₂ →
      edgeFlow y₂ (0, 0) < edgeFlow y₁ (0, 0)) ∧
    ¬ SatisfiesSubstitutesCondition Unit Unit v l B := by
  intro v l τ τ' B y y'
  have hv_pos : ∀ t g, 0 < v t g := fun t g ↦ by
    rcases g with ⟨⟩ | ⟨⟩
    · simp [v]
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> norm_num [v]
  have hv_ti : ∀ g t₁ t₂, v t₁ (.inl g) = v t₂ (.inl g) := fun g _ _ ↦ by
    rcases g with ⟨⟩; rfl
  have hl_mono : ∀ e, StrictMonoOn (l e) (Set.Ici 0) := fun e ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simpa [l] using strictMonoOn_bprLatency (ξ := 1 / 10) (a := 1) (κ := 1) (b := 2)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
    · simpa [l] using strictMonoOn_bprLatency (ξ := 11 / 10) (a := 10 / 11) (κ := 1) (b := 4)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
  have hl_sc : ∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e) := fun e ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simpa [l] using strictConvexOn_bprLatency (ξ := 1 / 10) (a := 1) (κ := 1) (b := 2)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
    · simpa [l] using strictConvexOn_bprLatency (ξ := 11 / 10) (a := 10 / 11) (κ := 1) (b := 4)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
  have hτ_pos : ∀ s, 0 < τ s := fun _ ↦ by norm_num [τ]
  have hτ'_pos : ∀ s, 0 < τ' s := fun s ↦ by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> norm_num [τ']
  have hB_pos : 0 < B := by norm_num [B]
  have ht_lt : τ 1 < τ' 1 := by norm_num [τ, τ']
  have ht0_eq : τ' 0 = τ 0 := by norm_num [τ, τ']
  have ht_eq : ∀ t', t' ≠ 1 → τ' t' = τ t' := fun t' ht' ↦ by
    rcases (by omega : t' = 0 ∨ t' = 1) with rfl | rfl
    · exact ht0_eq
    · exact False.elim (ht' rfl)
  have hx00 : edgeFlow y (0, 0) = 3 / 2 := by
    simp [edgeFlow_apply, y]; norm_num
  have hx10 : edgeFlow y (1, 0) = 1 / 2 := by
    simp [edgeFlow_apply, y]
  have hx01 : edgeFlow y (0, 1) = 1 := by
    simp [edgeFlow_apply, y]
  have hx11 : edgeFlow y (1, 1) = 1 := by
    simp [edgeFlow_apply, y]
  have hx'00 : edgeFlow y' (0, 0) = 5 / 4 := by
    simp [edgeFlow_apply, y']; norm_num
  have hx'10 : edgeFlow y' (1, 0) = 3 / 4 := by
    simp [edgeFlow_apply, y']
  have hx'01 : edgeFlow y' (0, 1) = 1 := by
    simp [edgeFlow_apply, y']
  have hx'11 : edgeFlow y' (1, 1) = 1 := by
    simp [edgeFlow_apply, y']
  have hl0_32 : l 0 (3 / 2) = 13 / 40 := by simp [l, bprLatency_def]; norm_num
  have hl1_12 : l 1 (1 / 2) = 93 / 80 := by simp [l, bprLatency_def]; norm_num
  have hl0_1 : l 0 1 = 1 / 5 := by simp [l, bprLatency_def]; norm_num
  have hl1_1 : l 1 1 = 21 / 10 := by simp [l, bprLatency_def]; norm_num
  have hl0_54 : l 0 (5 / 4) = 41 / 160 := by simp [l, bprLatency_def]; norm_num
  have hl1_34 : l 1 (3 / 4) = 11 / 10 + 81 / 256 := by simp [l, bprLatency_def]; norm_num
  have hy_feas : y ∈ feasibleFlows Unit Unit τ B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ ?_⟩
    · rcases g with ⟨⟩ | ⟨⟩ <;>
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp [y]
    · rcases g with ⟨⟩ | ⟨⟩ <;>
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [y]; norm_num
    · rcases g with ⟨⟩
      simp [Fin.sum_univ_two, τ, B, y]; norm_num
  have hy'_feas : y' ∈ feasibleFlows Unit Unit τ' B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ ?_⟩
    · rcases g with ⟨⟩ | ⟨⟩ <;>
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp [y']; norm_num
    · rcases g with ⟨⟩ | ⟨⟩ <;>
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [y']; norm_num
    · rcases g with ⟨⟩
      simp [Fin.sum_univ_two, τ', B, y']; norm_num
  have hy_eq : IsCBCPEquilibrium v l τ B y := by
    rw [isCBCPEquilibrium_def]
    refine ⟨hy_feas, fun g t e hpos e' ↦ ?_, fun g ↦ ?_⟩
    · rcases g with ⟨⟩
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · rcases (by omega : e' = 0 ∨ e' = 1) with rfl | rfl
        · exact le_rfl
        · rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def, hx00, hx10, hl0_32, hl1_12]
          simp [v, τ]; norm_num
      · simp [y] at hpos
      · simp [y] at hpos
      · rcases (by omega : e' = 0 ∨ e' = 1) with rfl | rfl
        · rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def, hx01, hx11, hl0_1, hl1_1]
          simp [v, τ]; norm_num
        · exact le_rfl
    · rcases g with ⟨⟩
      rw [isOptimalEligible_iff_threshold (fun s ↦ (hτ_pos s).le) hB_pos.le]
      have hmem : GameTheory.blockSlice y (.inl ()) ∈ eligibleGroupSet τ B := by
        rw [mem_eligibleGroupSet_iff]
        have hmf := mem_feasibleFlows_iff.mp hy_feas
        exact ⟨⟨fun p ↦ hmf.1 (.inl (), p), fun t ↦ hmf.2.1 (.inl ()) t⟩, hmf.2.2 ()⟩
      refine ⟨hmem, 67 / 160, by norm_num, ?_, fun t _ ↦ ?_, fun t hlt ↦ ?_⟩
      · simp [Fin.sum_univ_two, GameTheory.blockSlice_apply, τ, B, y]; norm_num
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · rw [hx00, hx10, hl0_32, hl1_12]; simp [v, τ]; norm_num
        · rw [hx01, hx11, hl0_1, hl1_1]; simp [v, τ]; norm_num
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · rw [hx00, hx10, hl0_32, hl1_12]; simp [v, τ]; norm_num
        · simp [GameTheory.blockSlice_apply, y] at hlt
  have hy'_eq : IsCBCPEquilibrium v l τ' B y' := by
    rw [isCBCPEquilibrium_def]
    refine ⟨hy'_feas, fun g t e hpos e' ↦ ?_, fun g ↦ ?_⟩
    · rcases g with ⟨⟩
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · rcases (by omega : e' = 0 ∨ e' = 1) with rfl | rfl
        · exact le_rfl
        · rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def, hx'00, hx'10, hl0_54, hl1_34]
          simp [v, τ']; norm_num
      · simp [y'] at hpos
      · simp [y'] at hpos
      · rcases (by omega : e' = 0 ∨ e' = 1) with rfl | rfl
        · rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def, hx'01, hx'11, hl0_1, hl1_1]
          simp [v, τ']; norm_num
        · exact le_rfl
    · rcases g with ⟨⟩
      rw [isOptimalEligible_iff_threshold (fun s ↦ (hτ'_pos s).le) hB_pos.le]
      have hmem : GameTheory.blockSlice y' (.inl ()) ∈ eligibleGroupSet τ' B := by
        rw [mem_eligibleGroupSet_iff]
        have hmf := mem_feasibleFlows_iff.mp hy'_feas
        exact ⟨⟨fun p ↦ hmf.1 (.inl (), p), fun t ↦ hmf.2.1 (.inl ()) t⟩, hmf.2.2 ()⟩
      refine ⟨hmem, 297 / 512, by norm_num, ?_, fun t _ ↦ ?_, fun t hlt ↦ ?_⟩
      · simp [Fin.sum_univ_two, GameTheory.blockSlice_apply, τ', B, y']; norm_num
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · rw [hx'00, hx'10, hl0_54, hl1_34]; simp [v, τ']; norm_num
        · rw [hx'01, hx'11, hl0_1, hl1_1]; simp [v, τ']; norm_num
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · rw [hx'00, hx'10, hl0_54, hl1_34]; simp [v, τ']; norm_num
        · simp [GameTheory.blockSlice_apply, y'] at hlt
  have hflow_all : ∀ y₁ y₂ : Flow Unit Unit 2,
      IsCBCPEquilibrium v l τ B y₁ → IsCBCPEquilibrium v l τ' B y₂ →
      edgeFlow y₂ (0, 0) < edgeFlow y₁ (0, 0) := by
    intro y₁ y₂ hy₁ hy₂
    have he1 := eq_edgeFlow_of_isCBCPEquilibrium hv_pos hl_mono
      (fun s ↦ (hτ_pos s).le) hB_pos.le hy₁ hy_eq
    have he2 := eq_edgeFlow_of_isCBCPEquilibrium hv_pos hl_mono
      (fun s ↦ (hτ'_pos s).le) hB_pos.le hy₂ hy'_eq
    rw [he1, he2, hx00, hx'00]
    norm_num
  have hnot_sub : ¬ SatisfiesSubstitutesCondition Unit Unit v l B := by
    intro hsub
    have hle := hsub τ τ' 1 y y' (fun s ↦ (hτ_pos s).le) (fun s ↦ (hτ'_pos s).le)
      ht_lt ht_eq hy_eq hy'_eq 0 (by decide)
    have hlt := hflow_all y y' hy_eq hy'_eq
    linarith
  exact ⟨hv_pos, hv_ti, hl_mono, hl_sc, hτ_pos, hτ'_pos, hB_pos, ht_lt, ht0_eq, ht_eq,
    hy_eq, hy'_eq, hflow_all, hnot_sub⟩

end Substitutes

/-! ### Budget Monotonicity and Travel-Cost Non-Monotonicity -/

section BudgetMonotonicity

/-- Weak budget monotonicity: raising the eligible-user travel credit budget from `B` to `B'`
(`0 ≤ B ≤ B'`) weakly increases the aggregate equilibrium express-lane flow in every period. -/
theorem edgeFlow_le_of_budget_le {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t)
    {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hB_le : B ≤ B') {y y' : Flow GE GI T}
    (hy : IsCBCPEquilibrium v l τ B y) (hy' : IsCBCPEquilibrium v l τ B' y') :
    ∀ t : Fin T, edgeFlow y (0, t) ≤ edgeFlow y' (0, t) :=
  cbcp_edgeFlow_le_of_tolls_budgets hv hl hτ hτ (fun _ ↦ le_rfl) hB hB' hB_le hy hy'
    (fun _ _ ↦ rfl)

/-- Strict budget monotonicity: for `0 ≤ B < B'`, the aggregate equilibrium express-lane flow
weakly increases in every period. -/
theorem edgeFlow_le_of_budget_lt {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t)
    {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hB_lt : B < B') {y y' : Flow GE GI T}
    (hy : IsCBCPEquilibrium v l τ B y) (hy' : IsCBCPEquilibrium v l τ B' y') :
    ∀ t : Fin T, edgeFlow y (0, t) ≤ edgeFlow y' (0, t) :=
  edgeFlow_le_of_budget_le hv hl hτ hB hB' hB_lt.le hy hy'

/-- Budget monotonicity for `uniqueEquilibriumEdgeFlow` under `B ≤ B'`. -/
theorem uniqueEquilibriumEdgeFlow_le_of_budget_le {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) (hlc : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hB_le : B ≤ B') :
    ∀ t : Fin T,
      uniqueEquilibriumEdgeFlow GE GI v l τ B (0, t) ≤
        uniqueEquilibriumEdgeFlow GE GI v l τ B' (0, t) := by
  obtain ⟨y, hy⟩ := exists_isCBCPEquilibrium GE GI v hlc τ hB
  obtain ⟨y', hy'⟩ := exists_isCBCPEquilibrium GE GI v hlc τ hB'
  intro t
  rw [← uniqueEquilibriumEdgeFlow_spec hv hl hτ hB hy,
    ← uniqueEquilibriumEdgeFlow_spec hv hl hτ hB' hy']
  exact edgeFlow_le_of_budget_le hv hl hτ hB hB' hB_le hy hy' t

/-- Budget monotonicity for `uniqueEquilibriumEdgeFlow` under `B < B'`. -/
theorem uniqueEquilibriumEdgeFlow_le_of_budget_lt {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ s g, 0 < v s g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) (hlc : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hB_lt : B < B') :
    ∀ t : Fin T,
      uniqueEquilibriumEdgeFlow GE GI v l τ B (0, t) ≤
        uniqueEquilibriumEdgeFlow GE GI v l τ B' (0, t) :=
  uniqueEquilibriumEdgeFlow_le_of_budget_le hv hl hlc hτ hB hB' hB_lt.le

/-- Non-monotonicity of eligible-user travel costs in the budget: even when eligible users have
time-invariant positive VoTs and latencies are strictly increasing and strictly convex BPR
functions, increasing the budget from `B = 1` to `B' = 3 / 2` strictly increases the equilibrium
travel cost of eligible users (from `197 / 160` to `14346 / 10240`). -/
theorem eligibleCost_nonMonotone_in_budget :
    let v : Fin 1 → Unit ⊕ Empty → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ := fun e ↦
      if e = 0 then bprLatency (1 / 4) 12 1 4 else bprLatency 2 (1 / 20) 1 2
    let τ : Fin 1 → ℝ := fun _ ↦ 2
    let B : ℝ := 1
    let B' : ℝ := 3 / 2
    let y : Flow Unit Empty 1 := WithLp.toLp 2 fun _ ↦ 1 / 2
    let y' : Flow Unit Empty 1 := WithLp.toLp 2 fun p ↦ if p.2.2 = 0 then 3 / 4 else 1 / 4
    (∀ t g, 0 < v t g) ∧
    (∀ g t₁ t₂, v t₁ (.inl g) = v t₂ (.inl g)) ∧
    (∀ e, StrictMonoOn (l e) (Set.Ici 0)) ∧
    (∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e)) ∧
    (∀ t, 0 < τ t) ∧ (0 < B) ∧ (B < B') ∧
    IsCBCPEquilibrium v l τ B y ∧ IsCBCPEquilibrium v l τ B' y' ∧
    ∀ y₁ y₂ : Flow Unit Empty 1,
      IsCBCPEquilibrium v l τ B y₁ → IsCBCPEquilibrium v l τ B' y₂ →
      eligibleCost v l (edgeFlow y₁) () (GameTheory.blockSlice y₁ (.inl ())) <
        eligibleCost v l (edgeFlow y₂) () (GameTheory.blockSlice y₂ (.inl ())) := by
  intro v l τ B B' y y'
  have hv_pos : ∀ t g, 0 < v t g := fun _ _ ↦ by norm_num [v]
  have hv_ti : ∀ g t₁ t₂, v t₁ (.inl g) = v t₂ (.inl g) := fun _ _ _ ↦ rfl
  have hl_mono : ∀ e, StrictMonoOn (l e) (Set.Ici 0) := fun e ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simpa [l] using strictMonoOn_bprLatency (ξ := 1 / 4) (a := 12) (κ := 1) (b := 4)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
    · simpa [l] using strictMonoOn_bprLatency (ξ := 2) (a := 1 / 20) (κ := 1) (b := 2)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
  have hl_sc : ∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e) := fun e ↦ by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simpa [l] using strictConvexOn_bprLatency (ξ := 1 / 4) (a := 12) (κ := 1) (b := 4)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
    · simpa [l] using strictConvexOn_bprLatency (ξ := 2) (a := 1 / 20) (κ := 1) (b := 2)
        (by norm_num) (by norm_num) (by norm_num) (by omega)
  have hτ_pos : ∀ t, 0 < τ t := fun _ ↦ by norm_num [τ]
  have hB_pos : 0 < B := by norm_num [B]
  have hB_lt : B < B' := by norm_num [B, B']
  have hx0 : edgeFlow y (0, 0) = 1 / 2 := by simp [edgeFlow_apply, y]
  have hx1 : edgeFlow y (1, 0) = 1 / 2 := by simp [edgeFlow_apply, y]
  have hx'0 : edgeFlow y' (0, 0) = 3 / 4 := by simp [edgeFlow_apply, y']
  have hx'1 : edgeFlow y' (1, 0) = 1 / 4 := by simp [edgeFlow_apply, y']
  have hl0_12 : l 0 (1 / 2) = 7 / 16 := by simp [l, bprLatency_def]; norm_num
  have hl1_12 : l 1 (1 / 2) = 81 / 40 := by simp [l, bprLatency_def]; norm_num
  have hl0_34 : l 0 (3 / 4) = 307 / 256 := by simp [l, bprLatency_def]; norm_num
  have hl1_14 : l 1 (1 / 4) = 321 / 160 := by simp [l, bprLatency_def]; norm_num
  have hy_feas : y ∈ feasibleFlows Unit Empty τ B := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ ?_⟩
    · rcases g with ⟨⟩ | g
      · simp [y]
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [y]; norm_num
      · exact Empty.elim g
    · rcases g with ⟨⟩
      simp [τ, B, y]
  have hy'_feas : y' ∈ feasibleFlows Unit Empty τ B' := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ ?_⟩
    · rcases g with ⟨⟩ | g
      · rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp [y']; norm_num
      · exact Empty.elim g
    · rcases g with ⟨⟩ | g
      · simp [y']; norm_num
      · exact Empty.elim g
    · rcases g with ⟨⟩
      simp [τ, B', y']; norm_num
  have hy_eq : IsCBCPEquilibrium v l τ B y := by
    rw [isCBCPEquilibrium_def]
    refine ⟨hy_feas, fun g ↦ Empty.elim g, fun g ↦ ?_⟩
    rcases g with ⟨⟩
    rw [isOptimalEligible_iff_threshold (fun t ↦ (hτ_pos t).le) hB_pos.le]
    have hmem : GameTheory.blockSlice y (.inl ()) ∈ eligibleGroupSet τ B := by
      rw [mem_eligibleGroupSet_iff]
      have hmf := mem_feasibleFlows_iff.mp hy_feas
      exact ⟨⟨fun p ↦ hmf.1 (.inl (), p), fun t ↦ hmf.2.1 (.inl ()) t⟩, hmf.2.2 ()⟩
    refine ⟨hmem, (81 / 40 - 7 / 16) / 2, by norm_num, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp [GameTheory.blockSlice_apply, τ, B, y]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [hx0, hx1, hl0_12, hl1_12]; simp [v, τ]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [hx0, hx1, hl0_12, hl1_12]; simp [v, τ]
  have hy'_eq : IsCBCPEquilibrium v l τ B' y' := by
    rw [isCBCPEquilibrium_def]
    refine ⟨hy'_feas, fun g ↦ Empty.elim g, fun g ↦ ?_⟩
    rcases g with ⟨⟩
    rw [isOptimalEligible_iff_threshold (fun t ↦ (hτ_pos t).le) (hB_pos.trans hB_lt).le]
    have hmem : GameTheory.blockSlice y' (.inl ()) ∈ eligibleGroupSet τ B' := by
      rw [mem_eligibleGroupSet_iff]
      have hmf := mem_feasibleFlows_iff.mp hy'_feas
      exact ⟨⟨fun p ↦ hmf.1 (.inl (), p), fun t ↦ hmf.2.1 (.inl ()) t⟩, hmf.2.2 ()⟩
    refine ⟨hmem, (321 / 160 - 307 / 256) / 2, by norm_num, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp [GameTheory.blockSlice_apply, τ, B', y']; norm_num
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [hx'0, hx'1, hl0_34, hl1_14]; simp [v, τ]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [hx'0, hx'1, hl0_34, hl1_14]; simp [v, τ]
  have hcost_all : ∀ y₁ y₂ : Flow Unit Empty 1,
      IsCBCPEquilibrium v l τ B y₁ → IsCBCPEquilibrium v l τ B' y₂ →
      eligibleCost v l (edgeFlow y₁) () (GameTheory.blockSlice y₁ (.inl ())) <
        eligibleCost v l (edgeFlow y₂) () (GameTheory.blockSlice y₂ (.inl ())) := by
    intro y₁ y₂ hy₁ hy₂
    have he1 := eq_edgeFlow_of_isCBCPEquilibrium hv_pos hl_mono
      (fun t ↦ (hτ_pos t).le) hB_pos.le hy₁ hy_eq
    have he2 := eq_edgeFlow_of_isCBCPEquilibrium hv_pos hl_mono
      (fun t ↦ (hτ_pos t).le) (hB_pos.trans hB_lt).le hy₂ hy'_eq
    have hy1_0 : y₁ (.inl (), 0, 0) = 1 / 2 := by
      have h := congrFun (congrArg WithLp.ofLp he1) (0, 0)
      simpa [edgeFlow_apply, hx0] using h
    have hy1_1 : y₁ (.inl (), 0, 1) = 1 / 2 := by
      have h := congrFun (congrArg WithLp.ofLp he1) (1, 0)
      simpa [edgeFlow_apply, hx1] using h
    have hy2_0 : y₂ (.inl (), 0, 0) = 3 / 4 := by
      have h := congrFun (congrArg WithLp.ofLp he2) (0, 0)
      simpa [edgeFlow_apply, hx'0] using h
    have hy2_1 : y₂ (.inl (), 0, 1) = 1 / 4 := by
      have h := congrFun (congrArg WithLp.ofLp he2) (1, 0)
      simpa [edgeFlow_apply, hx'1] using h
    have hc1 : eligibleCost v l (edgeFlow y₁) () (GameTheory.blockSlice y₁ (.inl ())) =
        197 / 160 := by
      rw [eligibleCost_def, Fin.sum_univ_one, Fin.sum_univ_two, GameTheory.blockSlice_apply,
        GameTheory.blockSlice_apply, he1, hx0, hx1, hl0_12, hl1_12, hy1_0, hy1_1]
      simp [v]; norm_num
    have hc2 : eligibleCost v l (edgeFlow y₂) () (GameTheory.blockSlice y₂ (.inl ())) =
        14346 / 10240 := by
      rw [eligibleCost_def, Fin.sum_univ_one, Fin.sum_univ_two, GameTheory.blockSlice_apply,
        GameTheory.blockSlice_apply, he2, hx'0, hx'1, hl0_34, hl1_14, hy2_0, hy2_1]
      simp [v]; norm_num
    rw [hc1, hc2]
    norm_num
  exact ⟨hv_pos, hv_ti, hl_mono, hl_sc, hτ_pos, hB_pos, hB_lt, hy_eq, hy'_eq, hcost_all⟩

end BudgetMonotonicity

end Papers.arxiv_2210_15907
