module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Round Matching and Advice Generation: Core Definitions

Core mathematical definitions from Section 3 (`sec:definitions`, `main.tex:716-915`) of
Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz, *"Resource Sharing Through Multi-Round Matchings"*
(`arXiv:2211.17199`).

## Main definitions

* `Papers.«arxiv-2211.17199».MRMInstance`: a compatibility graph `G(X, Y, E)`, number of rounds `k`,
  permissible round sets `K_i ⊆ Fin k`, and desired round counts `ρ_i ≤ |K_i|`.
* `Papers.«arxiv-2211.17199».KRoundMatching`: a `k`-round matching `(M_1, …, M_k)` using only
  compatible edges and permissible rounds.
* `Papers.«arxiv-2211.17199».IsValidBenefit`: validity properties `(P1)`–`(P4)` for agent benefit
  functions `μ_i` (`main.tex:933-956`).
* `Papers.«arxiv-2211.17199».AGInstance`: a restrictions graph `G_R(X, Y, E_R)` with per-agent
  label sets, positive removal costs `ψ_i^t`, and budgets `β_i` (`main.tex:872-909`).

## Main results

* `Papers.«arxiv-2211.17199».KRoundMatching.exists_bounded_eq_min`: any `k`-round matching trims to
  a bounded `k`-round matching (`assignedCount i ≤ ρ_i`) preserving agent satisfaction.
* `Papers.«arxiv-2211.17199».benefit_eq_sum_incremental`: telescoping identity
  `μ_i(ℓ) = ∑_{t=1}^{ℓ} δ_i(t)` whenever `μ_i(0) = 0`.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset
open Cslib.Algorithms.Lean.MaxFlow (IsMatching)

/-! ### Multi-round matching instances and solutions -/

/-- An instance of the Multi-Round Matching (`MRM`) problem (`main.tex:723-826`): `n` agents
indexed by `Fin n`, `m` resources indexed by `Fin m`, `k` matching rounds `Fin k`, a bipartite
compatibility graph `compat : Fin n × Fin m → Bool`, permissible rounds `permRounds i ⊆ Fin k`,
and desired round counts `req i ≤ (permRounds i).card`. -/
@[ext]
structure MRMInstance where
  /-- Number of agents `n = |X|`. -/
  n : ℕ
  /-- Number of resources `m = |Y|`. -/
  m : ℕ
  /-- Number of matching rounds `k`. -/
  k : ℕ
  /-- Edge indicator of the bipartite compatibility graph `G(X, Y, E)`. -/
  compat : Fin n × Fin m → Bool
  /-- Permissible round set `K_i ⊆ {1, …, k}` for each agent `x_i`. -/
  permRounds : Fin n → Finset (Fin k)
  /-- Desired number of rounds `ρ_i` for each agent `x_i`. -/
  req : Fin n → ℕ
  /-- Each agent requests at most as many rounds as are permissible: `ρ_i ≤ |K_i|`. -/
  req_le_card : ∀ i : Fin n, req i ≤ (permRounds i).card

/-- A `k`-round matching `M = (M_1, …, M_k)` for an `MRMInstance` (`main.tex:726-731`): each round
`r` is a matching in the compatibility graph `compat`, and every edge `(i, j) ∈ M_r` occurs in a
permissible round `r ∈ K_i`. -/
@[ext]
structure KRoundMatching (inst : MRMInstance) where
  /-- Matching `M_r ⊆ X × Y` in round `r`. -/
  round : Fin inst.k → Finset (Fin inst.n × Fin inst.m)
  /-- Each round `M_r` is a matching in the compatibility graph `G(X, Y, E)`. -/
  isMatching : ∀ r : Fin inst.k, IsMatching inst.compat (round r)
  /-- Agents are only matched in their permissible rounds `K_i`. -/
  mem_permRounds : ∀ r : Fin inst.k, ∀ e ∈ round r, r ∈ inst.permRounds e.1

namespace KRoundMatching

variable {inst : MRMInstance}

/-- The empty `k`-round matching assigning no agents in any round. -/
def empty (inst : MRMInstance) : KRoundMatching inst where
  round := fun _ => ∅
  isMatching := fun _ => ⟨by simp, by simp, by simp⟩
  mem_permRounds := fun _ _ h => absurd h (notMem_empty _)

/-- The set of rounds in which agent `i` is matched in `M`. -/
def matchedRounds (M : KRoundMatching inst) (i : Fin inst.n) : Finset (Fin inst.k) :=
  univ.filter fun r => ∃ j : Fin inst.m, (i, j) ∈ M.round r

/-- The number of rounds `γ_i(M)` assigned to agent `i` in `M` (`main.tex:1250`). -/
def assignedCount (M : KRoundMatching inst) (i : Fin inst.n) : ℕ :=
  (M.matchedRounds i).card

/-- Agent `i` is satisfied in `M` when matched in at least `ρ_i` permissible rounds
(`main.tex:787-789`). -/
def IsSatisfied (M : KRoundMatching inst) (i : Fin inst.n) : Prop :=
  inst.req i ≤ M.assignedCount i

instance instDecidableIsSatisfied (M : KRoundMatching inst) (i : Fin inst.n) :
    Decidable (M.IsSatisfied i) :=
  inferInstanceAs (Decidable (inst.req i ≤ M.assignedCount i))

/-- Number of agents satisfied by `M` (`MaxSA-MRM` objective, `main.tex:860, 1322`). -/
def satCount (M : KRoundMatching inst) : ℕ :=
  (univ.filter fun i : Fin inst.n => M.IsSatisfied i).card

/-- All agents are satisfied by `M` (`MRM` feasibility, `main.tex:823-826`). -/
def IsSatisfyingAll (M : KRoundMatching inst) : Prop :=
  ∀ i : Fin inst.n, M.IsSatisfied i

/-- A `k`-round matching is bounded (a `MaxTB-MRM` solution, `main.tex:834-835`) when every agent
`i` is assigned at most `ρ_i` rounds (`γ_i(M) ≤ ρ_i`). -/
def IsBounded (M : KRoundMatching inst) : Prop :=
  ∀ i : Fin inst.n, M.assignedCount i ≤ inst.req i

/-- Total number of assigned rounds `∑_i γ_i(M)` (utilitarian welfare, `main.tex:1191`). -/
def totalAssigned (M : KRoundMatching inst) : ℕ :=
  ∑ i : Fin inst.n, M.assignedCount i

/-- Membership in `matchedRounds`. -/
theorem mem_matchedRounds_iff (M : KRoundMatching inst) {i : Fin inst.n} {r : Fin inst.k} :
    r ∈ M.matchedRounds i ↔ ∃ j : Fin inst.m, (i, j) ∈ M.round r := by
  change r ∈ univ.filter (fun r => ∃ j : Fin inst.m, (i, j) ∈ M.round r) ↔ _
  simp only [mem_filter, mem_univ, true_and]

/-- Cardinality characterization of `assignedCount`. -/
theorem assignedCount_eq_card (M : KRoundMatching inst) (i : Fin inst.n) :
    M.assignedCount i = (M.matchedRounds i).card := by rfl

/-- Characterization of `IsSatisfied`. -/
theorem isSatisfied_iff (M : KRoundMatching inst) (i : Fin inst.n) :
    M.IsSatisfied i ↔ inst.req i ≤ M.assignedCount i := by rfl

/-- Characterization of `satCount`. -/
theorem satCount_eq_card (M : KRoundMatching inst) :
    M.satCount = (univ.filter fun i : Fin inst.n => M.IsSatisfied i).card := by rfl

/-- Characterization of `IsSatisfyingAll`. -/
theorem isSatisfyingAll_iff (M : KRoundMatching inst) :
    M.IsSatisfyingAll ↔ ∀ i : Fin inst.n, M.IsSatisfied i := by rfl

/-- Characterization of `IsBounded`. -/
theorem isBounded_iff (M : KRoundMatching inst) :
    M.IsBounded ↔ ∀ i : Fin inst.n, M.assignedCount i ≤ inst.req i := by rfl

/-- Sum characterization of `totalAssigned`. -/
theorem totalAssigned_eq_sum (M : KRoundMatching inst) :
    M.totalAssigned = ∑ i : Fin inst.n, M.assignedCount i := by rfl

/-- Every round in which agent `i` is matched belongs to `permRounds i`. -/
theorem matchedRounds_subset_permRounds (M : KRoundMatching inst) (i : Fin inst.n) :
    M.matchedRounds i ⊆ inst.permRounds i := by
  intro r hr
  obtain ⟨j, hj⟩ := (M.mem_matchedRounds_iff).1 hr
  exact M.mem_permRounds r (i, j) hj

/-- The empty `k`-round matching assigns `0` rounds to every agent. -/
@[simp]
theorem assignedCount_empty (inst : MRMInstance) (i : Fin inst.n) :
    (empty inst).assignedCount i = 0 := by
  simp [assignedCount, matchedRounds, empty]

/-- The empty `k`-round matching is bounded. -/
theorem isBounded_empty (inst : MRMInstance) : (empty inst).IsBounded := fun i => by
  simp [assignedCount_empty]

/-- All agents are satisfied iff the satisfied-agent count equals `n`. -/
theorem isSatisfyingAll_iff_satCount_eq (M : KRoundMatching inst) :
    M.IsSatisfyingAll ↔ M.satCount = inst.n := by
  have hcard : M.satCount = inst.n ↔ M.satCount = Fintype.card (Fin inst.n) := by
    rw [Fintype.card_fin]
  rw [hcard, satCount, Finset.card_eq_iff_eq_univ]
  simp [IsSatisfyingAll, Finset.eq_univ_iff_forall]

/-- All agents are satisfied iff at least `n` agents are satisfied. -/
theorem isSatisfyingAll_iff_n_le_satCount (M : KRoundMatching inst) :
    M.IsSatisfyingAll ↔ inst.n ≤ M.satCount := by
  rw [isSatisfyingAll_iff_satCount_eq]
  have hle : M.satCount ≤ inst.n := by
    calc M.satCount ≤ (univ : Finset (Fin inst.n)).card := card_filter_le _ _
      _ = inst.n := by simp
  omega

/-- The total number of edges across all `k` rounds equals `totalAssigned M`. -/
theorem sum_card_round_eq_totalAssigned (M : KRoundMatching inst) :
    ∑ r : Fin inst.k, (M.round r).card = M.totalAssigned := by
  classical
  have hcard : ∀ r : Fin inst.k,
      (M.round r).card = (univ.filter fun i : Fin inst.n => r ∈ M.matchedRounds i).card := by
    intro r
    have hbij : (M.round r).image Prod.fst =
        univ.filter fun i : Fin inst.n => r ∈ M.matchedRounds i := by
      ext i
      simp [mem_matchedRounds_iff]
    rw [← hbij, card_image_of_injOn]
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hi : i₁ = i₂)
    subst hi
    exact Prod.ext rfl ((M.isMatching r).2.1 i₁ j₁ j₂ h₁ h₂)
  simp_rw [hcard, totalAssigned, assignedCount]
  calc ∑ r : Fin inst.k, #{i : Fin inst.n | r ∈ M.matchedRounds i}
      = ∑ r : Fin inst.k, ∑ i : Fin inst.n, if r ∈ M.matchedRounds i then 1 else 0 := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ i : Fin inst.n, ∑ r : Fin inst.k, if r ∈ M.matchedRounds i then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin inst.n, #(M.matchedRounds i) := by
        simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.card_eq_sum_ones]

/-- Trimming lemma (`main.tex:1215-1217`): given any `k`-round matching `M`, dropping excess rounds
for agents with `assignedCount i > req i` produces a bounded `k`-round matching `M'` with
`M'.assignedCount i = min (M.assignedCount i) (inst.req i)` for every agent `i`. -/
theorem exists_bounded_eq_min (M : KRoundMatching inst) :
    ∃ M' : KRoundMatching inst,
      M'.IsBounded ∧ ∀ i : Fin inst.n,
        M'.assignedCount i = min (M.assignedCount i) (inst.req i) := by
  classical
  have hkeep : ∀ i : Fin inst.n, ∃ S : Finset (Fin inst.k),
      S ⊆ M.matchedRounds i ∧ S.card = min (M.assignedCount i) (inst.req i) := fun i =>
    Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  choose S hSsub hScard using hkeep
  let M' : KRoundMatching inst := {
    round := fun r => (M.round r).filter fun e => r ∈ S e.1
    isMatching := fun r =>
      ⟨fun e he => (M.isMatching r).1 e (mem_filter.1 he).1,
       fun u v₁ v₂ h₁ h₂ => (M.isMatching r).2.1 u v₁ v₂ (mem_filter.1 h₁).1 (mem_filter.1 h₂).1,
       fun u₁ u₂ v h₁ h₂ => (M.isMatching r).2.2 u₁ u₂ v (mem_filter.1 h₁).1 (mem_filter.1 h₂).1⟩
    mem_permRounds := fun r e he => M.mem_permRounds r e (mem_filter.1 he).1
  }
  have hmr : ∀ i : Fin inst.n, M'.matchedRounds i = S i := by
    intro i
    ext r
    simp only [M', mem_matchedRounds_iff, mem_filter]
    constructor
    · rintro ⟨j, _, hrS⟩; exact hrS
    · intro hrS
      obtain ⟨j, hj⟩ := (M.mem_matchedRounds_iff).1 (hSsub i hrS)
      exact ⟨j, hj, hrS⟩
  refine ⟨M', fun i => ?_, fun i => ?_⟩
  · simp only [assignedCount, hmr i, hScard i, Nat.min_le_right]
  · simp only [assignedCount, hmr i, hScard i]

/-- A `k`-round matching satisfies all agents iff there exists a bounded `k`-round matching
assigning each agent `i` exactly `req i` rounds. -/
theorem exists_satisfyingAll_iff_exists_bounded_eq (inst : MRMInstance) :
    (∃ M : KRoundMatching inst, M.IsSatisfyingAll) ↔
      ∃ M : KRoundMatching inst,
        M.IsBounded ∧ ∀ i : Fin inst.n, M.assignedCount i = inst.req i := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨M', hB, hmin⟩ := M.exists_bounded_eq_min
    exact ⟨M', hB, fun i => by rw [hmin i, Nat.min_eq_right (hM i)]⟩
  · rintro ⟨M, _, heq⟩
    exact ⟨M, fun i => le_of_eq (heq i).symm⟩

end KRoundMatching

/-! ### Benefit functions and `MaxTB-MRM` -/

/-- A family of agent benefit functions `μ_i : ℕ → ℝ` for an `MRMInstance` (`main.tex:830-836`),
evaluated on `0 ≤ ℓ ≤ ρ_i`. -/
abbrev BenefitFamily (inst : MRMInstance) := Fin inst.n → ℕ → ℝ

/-- Incremental benefit `δ_i(ℓ) = μ_i(ℓ) - μ_i(ℓ - 1)` for `1 ≤ ℓ ≤ ρ_i` (`main.tex:937-938`). -/
def incrementalBenefit (μ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  μ ℓ - μ (ℓ - 1)

/-- Formula for `incrementalBenefit`. -/
theorem incrementalBenefit_eq (μ : ℕ → ℝ) (ℓ : ℕ) :
    incrementalBenefit μ ℓ = μ ℓ - μ (ℓ - 1) := by rfl

/-- Validity of a single agent's benefit function `μ` on `{0, …, ρ}` (`main.tex:939-952`):
- `(P1)` `μ 0 = 0`;
- `(P2)` `μ` is monotone non-decreasing on `{0, …, ρ}`;
- `(P3)` diminishing returns: `δ(ℓ) ≤ δ(ℓ - 1)` for `2 ≤ ℓ ≤ ρ`;
- `(P4)` bounded increments: `δ(ℓ) ≤ 1` for `1 ≤ ℓ ≤ ρ`. -/
structure IsValidBenefit (ρ : ℕ) (μ : ℕ → ℝ) : Prop where
  /-- `(P1)` Zero benefit for zero matched rounds: `μ(0) = 0`. -/
  zero_eq : μ 0 = 0
  /-- `(P2)` Monotone non-decreasing on `{0, …, ρ}`. -/
  monotone : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ ρ → μ a ≤ μ b
  /-- `(P3)` Diminishing returns: `μ(ℓ) - μ(ℓ - 1) ≤ μ(ℓ - 1) - μ(ℓ - 2)` for `2 ≤ ℓ ≤ ρ`. -/
  diminishing : ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ ρ →
    incrementalBenefit μ ℓ ≤ incrementalBenefit μ (ℓ - 1)
  /-- `(P4)` Normalized increments: `δ(ℓ) ≤ 1` for `1 ≤ ℓ ≤ ρ`. -/
  inc_le_one : ∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ℓ ≤ ρ → incrementalBenefit μ ℓ ≤ 1

/-- Every valid benefit function has nonnegative increments `0 ≤ δ(ℓ)` on `ℓ ≤ ρ`. -/
theorem IsValidBenefit.inc_nonneg {ρ : ℕ} {μ : ℕ → ℝ} (h : IsValidBenefit ρ μ)
    {ℓ : ℕ} (hρ : ℓ ≤ ρ) : 0 ≤ incrementalBenefit μ ℓ := by
  have hle := h.monotone (Nat.sub_le ℓ 1) hρ
  unfold incrementalBenefit
  linarith

/-- Every valid benefit function is nonnegative on `{0, …, ρ}`. -/
theorem IsValidBenefit.nonneg {ρ : ℕ} {μ : ℕ → ℝ} (h : IsValidBenefit ρ μ)
    {ℓ : ℕ} (hρ : ℓ ≤ ρ) : 0 ≤ μ ℓ := by
  rw [← h.zero_eq]
  exact h.monotone (Nat.zero_le ℓ) hρ

/-- Diminishing returns `(P3)` implies that `δ` is antitone on `{1, …, ρ}` (`main.tex:948-950`). -/
theorem IsValidBenefit.inc_antitone {ρ : ℕ} {μ : ℕ → ℝ} (h : IsValidBenefit ρ μ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ ρ) :
    incrementalBenefit μ b ≤ incrementalBenefit μ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : incrementalBenefit μ (a + d + 1) ≤ incrementalBenefit μ (a + d) := by
      have := h.diminishing (ℓ := a + d + 1) (by omega) (by omega)
      simpa using this
    exact hstep.trans (ih (by omega) (by omega))

/-- Telescoping sum: `μ(ℓ) = ∑ t ∈ Finset.range ℓ, δ(t + 1)` whenever `μ(0) = 0`. -/
theorem benefit_eq_sum_incremental {μ : ℕ → ℝ} (h0 : μ 0 = 0) (ℓ : ℕ) :
    μ ℓ = ∑ t ∈ Finset.range ℓ, incrementalBenefit μ (t + 1) := by
  induction ℓ with
  | zero => simp [h0]
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ← ih, incrementalBenefit]
    simp

/-- Total benefit `𝔹(M) = ∑_{i=1}^n μ_i(γ_i(M))` of a `k`-round matching `M` (`main.tex:967`). -/
def totalBenefit {inst : MRMInstance} (μ : BenefitFamily inst) (M : KRoundMatching inst) : ℝ :=
  ∑ i : Fin inst.n, μ i (M.assignedCount i)

/-- Sum characterization of `totalBenefit`. -/
theorem totalBenefit_eq_sum {inst : MRMInstance} (μ : BenefitFamily inst)
    (M : KRoundMatching inst) :
    totalBenefit μ M = ∑ i : Fin inst.n, μ i (M.assignedCount i) := by rfl

/-- A bounded `k`-round matching `M` is optimal for `MaxTB-MRM` under `μ` when no bounded
`k`-round matching achieves a strictly larger total benefit (`main.tex:854`). -/
structure IsOptimalMaxTB {inst : MRMInstance} (μ : BenefitFamily inst)
    (M : KRoundMatching inst) : Prop where
  /-- Feasibility: every agent is assigned at most `ρ_i` rounds. -/
  bounded : M.IsBounded
  /-- Optimality: no bounded `k`-round matching achieves strictly larger total benefit. -/
  le_of_bounded : ∀ M' : KRoundMatching inst, M'.IsBounded → totalBenefit μ M' ≤ totalBenefit μ M

/-- For any monotone benefit family, capping counts at `ρ_i` yields the same maximum benefit as
optimizing over bounded `k`-round matchings. -/
theorem totalBenefit_trim_ge {inst : MRMInstance} {μ : BenefitFamily inst}
    (M : KRoundMatching inst) :
    ∃ M' : KRoundMatching inst, M'.IsBounded ∧
      totalBenefit μ M' = ∑ i : Fin inst.n, μ i (min (M.assignedCount i) (inst.req i)) := by
  obtain ⟨M', hB, hmin⟩ := M.exists_bounded_eq_min
  exact ⟨M', hB, by simp [totalBenefit, hmin]⟩

/-! ### Restrictions graphs and advice generation (`AG-MRM`, `AG-MaxSA-MRM`) -/

/-- An instance of the Advice Generation problem (`AG-MRM` / `AG-MaxSA-MRM`, `main.tex:735-790,
872-909`): a restrictions graph `G_R(X, Y, E_R)` where each agent `i` has `numLabels i`
restrictions with removal costs `cost i t`, budget `budget i`, permissible rounds `permRounds i`,
desired rounds `req i ≤ |permRounds i|`, a hard-compatibility indicator `edgeInGR`, and edge label
sets `edgeLabels i j ⊆ Fin (numLabels i)`. -/
@[ext]
structure AGInstance where
  /-- Number of agents `n = |X|`. -/
  n : ℕ
  /-- Number of resources `m = |Y|`. -/
  m : ℕ
  /-- Number of matching rounds `k`. -/
  k : ℕ
  /-- Permissible round set `K_i ⊆ Fin k` for each agent `x_i`. -/
  permRounds : Fin n → Finset (Fin k)
  /-- Desired number of rounds `ρ_i` for each agent `x_i`. -/
  req : Fin n → ℕ
  /-- Requirement bound `ρ_i ≤ |K_i|`. -/
  req_le_card : ∀ i : Fin n, req i ≤ (permRounds i).card
  /-- Number of restriction labels `|𝒞_i|` associated with agent `x_i`. -/
  numLabels : Fin n → ℕ
  /-- Positive removal cost `ψ_i^t` of label `c_i^t` (`main.tex:784`). -/
  cost : ∀ i : Fin n, Fin (numLabels i) → ℝ
  /-- Positivity of label removal costs (`main.tex:784`). -/
  cost_pos : ∀ (i : Fin n) (t : Fin (numLabels i)), 0 < cost i t
  /-- Budget `β_i` of agent `x_i` for removing restrictions (`main.tex:886`). -/
  budget : Fin n → ℝ
  /-- Whether `{x_i, y_j} ∈ E_R` (absence encodes a hard constraint, `main.tex:753-755`). -/
  edgeInGR : Fin n × Fin m → Bool
  /-- Restrictions set `Γ_e ⊆ 𝒞_i` on edge `e = {x_i, y_j}` (`main.tex:741, 751`). -/
  edgeLabels : ∀ i : Fin n, Fin m → Finset (Fin (numLabels i))

namespace AGInstance

/-- Total additive cost `∑_{c ∈ C} ψ_i^c` incurred by agent `i` to remove label subset `C`
(`main.tex:786-787`). -/
def removalCost (G : AGInstance) (i : Fin G.n) (C : Finset (Fin (G.numLabels i))) : ℝ :=
  ∑ t ∈ C, G.cost i t

/-- Sum characterization of `removalCost`. -/
theorem removalCost_eq_sum (G : AGInstance) (i : Fin G.n) (C : Finset (Fin (G.numLabels i))) :
    G.removalCost i C = ∑ t ∈ C, G.cost i t := by rfl

/-- An advice (relaxation) choice `C` assigns each agent `i` a subset `C i ⊆ 𝒞_i` whose total
removal cost is at most `β_i` (`main.tex:894-896`). -/
def IsValidAdvice (G : AGInstance) (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))) : Prop :=
  ∀ i : Fin G.n, G.removalCost i (C i) ≤ G.budget i

/-- Characterization of `IsValidAdvice`. -/
theorem isValidAdvice_iff (G : AGInstance)
    (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))) :
    G.IsValidAdvice C ↔ ∀ i : Fin G.n, G.removalCost i (C i) ≤ G.budget i := by rfl

/-- Compatibility graph induced by removing the label subsets `C i` (`main.tex:752-758, 896`):
edge `(i, j)` becomes compatible iff `(i, j) ∈ E_R` and all labels in `Γ_{i,j}` are in `C i`. -/
@[expose] def inducedMRM (G : AGInstance) (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))) :
    MRMInstance where
  n := G.n
  m := G.m
  k := G.k
  compat := fun e => G.edgeInGR e && decide (G.edgeLabels e.1 e.2 ⊆ C e.1)
  permRounds := G.permRounds
  req := G.req
  req_le_card := G.req_le_card

/-- Compatibility criterion in `G.inducedMRM C`. -/
theorem inducedMRM_compat_eq_true_iff (G : AGInstance)
    (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))) (i : Fin G.n) (j : Fin G.m) :
    (G.inducedMRM C).compat (i, j) = true ↔
      G.edgeInGR (i, j) = true ∧ G.edgeLabels i j ⊆ C i := by
  simp [inducedMRM]

/-- An `AGInstance` is solvable for `AG-MRM` when there exist budget-feasible relaxations `C` and
a `k`-round matching in `G.inducedMRM C` satisfying all agents (`main.tex:894-898`). -/
def IsAGMRMSolvable (G : AGInstance) : Prop :=
  ∃ (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))),
    G.IsValidAdvice C ∧ ∃ M : KRoundMatching (G.inducedMRM C), M.IsSatisfyingAll

/-- Characterization of `IsAGMRMSolvable`. -/
theorem isAGMRMSolvable_iff (G : AGInstance) :
    G.IsAGMRMSolvable ↔
      ∃ (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))),
        G.IsValidAdvice C ∧ ∃ M : KRoundMatching (G.inducedMRM C), M.IsSatisfyingAll := by rfl

/-- An `AGInstance` achieves at least `Q` satisfied agents in `AG-MaxSA-MRM` (`main.tex:905-908`)
when there exist budget-feasible relaxations `C` and a `k`-round matching in `G.inducedMRM C`
satisfying at least `Q` agents. -/
def HasAGMaxSASolution (G : AGInstance) (Q : ℕ) : Prop :=
  ∃ (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))),
    G.IsValidAdvice C ∧ ∃ M : KRoundMatching (G.inducedMRM C), Q ≤ M.satCount

/-- Characterization of `HasAGMaxSASolution`. -/
theorem hasAGMaxSASolution_iff (G : AGInstance) (Q : ℕ) :
    G.HasAGMaxSASolution Q ↔
      ∃ (C : ∀ i : Fin G.n, Finset (Fin (G.numLabels i))),
        G.IsValidAdvice C ∧ ∃ M : KRoundMatching (G.inducedMRM C), Q ≤ M.satCount := by rfl

/-- `AG-MRM` feasibility is equivalent to `AG-MaxSA-MRM` with threshold `Q = n`
(`main.tex:1396-1403`). -/
theorem isAGMRMSolvable_iff_hasAGMaxSASolution (G : AGInstance) :
    G.IsAGMRMSolvable ↔ G.HasAGMaxSASolution G.n := by
  constructor
  · rintro ⟨C, hC, M, hM⟩
    exact ⟨C, hC, M, (KRoundMatching.isSatisfyingAll_iff_n_le_satCount M).1 hM⟩
  · rintro ⟨C, hC, M, hM⟩
    exact ⟨C, hC, M, (KRoundMatching.isSatisfyingAll_iff_n_le_satCount M).2 hM⟩

end AGInstance

end Papers.arxiv_2211_17199
