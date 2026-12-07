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

public import «Papers».arxiv_2211_17199.Defs
public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximizing Total Benefit (`Alg-MaxTB-MRM`) and Utilitarian Welfare

Formalizes Section 4.1 (`sec:rmmrm_poly`, `main.tex:923-1160`), Section 4.2
(`sse:max_utilitarian`, `main.tex:1178-1242`), and Appendix A.1–A.3 (`main.tex:1951-2110`) of
Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz, *"Resource Sharing Through Multi-Round Matchings"*
(`arXiv:2211.17199`).

## Main definitions

* `Papers.«arxiv-2211.17199».AuxLeft`, `Papers.«arxiv-2211.17199».AuxRight`,
  `Papers.«arxiv-2211.17199».auxEdge`, `Papers.«arxiv-2211.17199».auxWeight`:
  the weighted auxiliary bipartite graph `G'(X', Y', E', w)` of Figure 2 (`main.tex:969-1010`).
* `Papers.«arxiv-2211.17199».IsSaturated`: saturated matching predicate (`main.tex:1026-1029`).
* `Papers.«arxiv-2211.17199».lambdaOffset`: corrected weight offset
  `λ = ∑_i (k + 1)(|K_i| - ρ_i) + ∑_i ∑_{ℓ=1}^{ρ_i} (1 - δ_i(ℓ))` matching the `k + 1` type-3
  edge weights in Figure 2 (`main.tex:996`), alongside `literalLambdaOffset` (`main.tex:1056`).
* `Papers.«arxiv-2211.17199».extractMatching`: Step 3 extraction of a `k`-round matching from a
  matching of `G'`.
* `Papers.«arxiv-2211.17199».utilitarianBenefit`: utilitarian benefit `μ_i(ℓ) = ℓ`.

## Main results

* `Papers.«arxiv-2211.17199».exists_saturated_of_isMaxWeightMatching` (Lemma 4.3 /
  `lem:saturated_matching`, `main.tex:1031-1035, 1959-2025`).
* `Papers.«arxiv-2211.17199».saturated_maxWeight_benefit_eq` (Lemma 4.4 /
  `lem:matching-to-benefit`, `main.tex:1066-1118`).
* `Papers.«arxiv-2211.17199».exists_saturated_matching_of_solution` (Lemma 4.5 /
  `lem:benefit-to-matching`, `main.tex:1121-1124, 2030-2080`).
* `Papers.«arxiv-2211.17199».optimal_benefit_iff_maxWeight_saturated` (Lemma 4.6 /
  `lem:opt-benefit-matching`, `main.tex:1137-1141, 2087-2109`).
* `Papers.«arxiv-2211.17199».algMaxTBMRM_correct` (Theorem 4.1 / `thm:alg-correctness`,
  `main.tex:1015-1019`).
* `Papers.«arxiv-2211.17199».literal_lambda_counterexample`: counterexample to the literal `k`
  coefficient in `λ` at `main.tex:1056`.
* `Papers.«arxiv-2211.17199».utilitarian_opt_eq_sum_req_iff_mrm_solvable`: utilitarian
  characterization of `MRM` (`main.tex:1200-1236`).
-/

public section

namespace Papers.arxiv_2211_17199

open Finset
open Cslib.Algorithms.Lean.MaxFlow (IsMatching matchingCost)

/-! ### Auxiliary bipartite graph `G'(X', Y', E', w)` (Figure 2, `main.tex:969-1010`) -/

/-- Left vertex set `X'` of `G'`: pairs `(x_i, h)` with `h ∈ K_i` (`main.tex:980-981`). -/
@[ext]
structure AuxLeft (inst : MRMInstance) where
  /-- Agent index `i`. -/
  agent : Fin inst.n
  /-- Permissible round `h ∈ K_i`. -/
  round : Fin inst.k
  /-- Proof that `h ∈ K_i`. -/
  mem : round ∈ inst.permRounds agent
  deriving DecidableEq

/-- Right vertex set `Y'` of `G'`, partitioned into type-1 (`y_j^h`), type-2 (`y^2_{i,p}`),
and type-3 (`y^3_{i,p}`) resource nodes (`main.tex:983-988`). -/
inductive AuxRight (inst : MRMInstance) where
  /-- Type-1 resource node `y_j^h` for resource `y_j` and round `h`. -/
  | type1 (res : Fin inst.m) (round : Fin inst.k)
  /-- Type-2 resource node `y^2_{i,p}` (`p : Fin (ρ_i)` represents `p + 1 ∈ {1, …, ρ_i}`). -/
  | type2 (agent : Fin inst.n) (idx : Fin (inst.req agent))
  /-- Type-3 resource node `y^3_{i,p}` (`p : Fin (|K_i| - ρ_i)`). -/
  | type3 (agent : Fin inst.n) (idx : Fin ((inst.permRounds agent).card - inst.req agent))
  deriving DecidableEq

/-- Equivalence identifying `AuxLeft inst` with `Σ i, {h // h ∈ K_i}`. -/
def auxLeftEquiv (inst : MRMInstance) :
    AuxLeft inst ≃ Σ i : Fin inst.n, { h : Fin inst.k // h ∈ inst.permRounds i } where
  toFun u := ⟨u.agent, ⟨u.round, u.mem⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

/-- Equivalence identifying `AuxRight inst` with a disjoint sum of `Fin`-indexed types. -/
def auxRightEquiv (inst : MRMInstance) :
    AuxRight inst ≃
      (Fin inst.m × Fin inst.k) ⊕
      ((Σ i : Fin inst.n, Fin (inst.req i)) ⊕
        (Σ i : Fin inst.n, Fin ((inst.permRounds i).card - inst.req i))) where
  toFun
    | .type1 j h => Sum.inl (j, h)
    | .type2 i p => Sum.inr (Sum.inl ⟨i, p⟩)
    | .type3 i p => Sum.inr (Sum.inr ⟨i, p⟩)
  invFun
    | Sum.inl (j, h) => .type1 j h
    | Sum.inr (Sum.inl ⟨i, p⟩) => .type2 i p
    | Sum.inr (Sum.inr ⟨i, p⟩) => .type3 i p
  left_inv := by rintro (⟨j, h⟩ | ⟨i, p⟩ | ⟨i, p⟩) <;> rfl
  right_inv := by rintro (⟨j, h⟩ | ⟨i, p⟩ | ⟨i, p⟩) <;> rfl

instance instFintypeAuxLeft (inst : MRMInstance) : Fintype (AuxLeft inst) :=
  Fintype.ofEquiv _ (auxLeftEquiv inst).symm

instance instFintypeAuxRight (inst : MRMInstance) : Fintype (AuxRight inst) :=
  Fintype.ofEquiv _ (auxRightEquiv inst).symm

/-- Edge indicator `E'` of the auxiliary bipartite graph `G'` (`main.tex:989-996`). -/
@[expose] def auxEdge (inst : MRMInstance) : AuxLeft inst × AuxRight inst → Bool
  | (u, .type1 j h) => decide (u.round = h) && inst.compat (u.agent, j)
  | (u, .type2 i _) => decide (u.agent = i)
  | (u, .type3 i _) => decide (u.agent = i)

/-- Edge weight function `w` of `G'` (`main.tex:989-996`):
- weight `1` on type-1 edges `{x_i^h, y_j^h}`;
- weight `1 - δ_i(p + 1)` on type-2 edges `{x_i^h, y^2_{i,p+1}}`;
- weight `k + 1` on type-3 edges `{x_i^h, y^3_{i,p+1}}`. -/
def auxWeight (inst : MRMInstance) (μ : BenefitFamily inst) : AuxLeft inst × AuxRight inst → ℝ
  | (_, .type1 _ _) => 1
  | (_, .type2 i p) => 1 - incrementalBenefit (μ i) (p.val + 1)
  | (_, .type3 _ _) => (inst.k : ℝ) + 1

/-- Weight of a type-1 edge in `G'`. -/
@[simp] theorem auxWeight_type1 (inst : MRMInstance) (μ : BenefitFamily inst) (u : AuxLeft inst)
    (j : Fin inst.m) (h : Fin inst.k) : auxWeight inst μ (u, .type1 j h) = 1 := by rfl

/-- Weight of a type-2 edge in `G'`. -/
@[simp] theorem auxWeight_type2 (inst : MRMInstance) (μ : BenefitFamily inst) (u : AuxLeft inst)
    (i : Fin inst.n) (p : Fin (inst.req i)) :
    auxWeight inst μ (u, .type2 i p) = 1 - incrementalBenefit (μ i) (p.val + 1) := by rfl

/-- Weight of a type-3 edge in `G'`. -/
@[simp] theorem auxWeight_type3 (inst : MRMInstance) (μ : BenefitFamily inst) (u : AuxLeft inst)
    (i : Fin inst.n) (p : Fin ((inst.permRounds i).card - inst.req i)) :
    auxWeight inst μ (u, .type3 i p) = (inst.k : ℝ) + 1 := by rfl

/-- Total weight of a matching `M` in `G'`, reusing `Cslib.Algorithms.Lean.MaxFlow.matchingCost`. -/
abbrev auxMatchingWeight (inst : MRMInstance) (μ : BenefitFamily inst)
    (M : Finset (AuxLeft inst × AuxRight inst)) : ℝ :=
  matchingCost (auxWeight inst μ) M

/-- `M` is a maximum-weight matching in `G'` (`main.tex:999`). -/
structure IsMaxWeightMatching (inst : MRMInstance) (μ : BenefitFamily inst)
    (M : Finset (AuxLeft inst × AuxRight inst)) : Prop where
  /-- `M` is a valid matching in `G'`. -/
  isMatching : IsMatching (auxEdge inst) M
  /-- No matching of `G'` has strictly larger total weight. -/
  le_of_isMatching : ∀ M' : Finset (AuxLeft inst × AuxRight inst),
    IsMatching (auxEdge inst) M' → auxMatchingWeight inst μ M' ≤ auxMatchingWeight inst μ M

/-- A matching `M` of `G'` is **saturated** if it matches (i) every node of `X'` and (ii) every
type-3 resource node of `Y'` (`main.tex:1026-1029`). -/
structure IsSaturated (inst : MRMInstance) (M : Finset (AuxLeft inst × AuxRight inst)) : Prop where
  /-- `M` is a valid matching in `G'`. -/
  isMatching : IsMatching (auxEdge inst) M
  /-- Every node of `X'` is matched in `M`. -/
  left_covered : ∀ u : AuxLeft inst, ∃ v : AuxRight inst, (u, v) ∈ M
  /-- Every type-3 resource node of `Y'` is matched in `M`. -/
  type3_covered : ∀ (i : Fin inst.n) (p : Fin ((inst.permRounds i).card - inst.req i)),
    ∃ u : AuxLeft inst, (u, AuxRight.type3 i p) ∈ M

/-- `M` is a maximum-weight saturated matching of `G'` (`main.tex:1139`). -/
structure IsMaxWeightSaturated (inst : MRMInstance) (μ : BenefitFamily inst)
    (M : Finset (AuxLeft inst × AuxRight inst)) : Prop where
  /-- `M` is saturated. -/
  isSaturated : IsSaturated inst M
  /-- No saturated matching of `G'` has strictly larger total weight. -/
  le_of_isSaturated : ∀ M' : Finset (AuxLeft inst × AuxRight inst),
    IsSaturated inst M' → auxMatchingWeight inst μ M' ≤ auxMatchingWeight inst μ M

/-- Corrected constant offset `λ` consistent with the type-3 edge weights `k + 1` in Figure 2
(`main.tex:996, 1056`):
`λ = ∑_i (k + 1)(|K_i| - ρ_i) + ∑_i ∑_{ℓ=1}^{ρ_i} (1 - δ_i(ℓ))`. -/
def lambdaOffset (inst : MRMInstance) (μ : BenefitFamily inst) : ℝ :=
  ∑ i : Fin inst.n,
    (((inst.k : ℝ) + 1) * (((inst.permRounds i).card - inst.req i : ℕ) : ℝ) +
      ∑ p ∈ Finset.range (inst.req i), (1 - incrementalBenefit (μ i) (p + 1)))

/-- Literal offset expression written in `main.tex:1056`, with coefficient `k` instead of `k + 1` on
`|K_i| - ρ_i`. -/
def literalLambdaOffset (inst : MRMInstance) (μ : BenefitFamily inst) : ℝ :=
  ∑ i : Fin inst.n,
    ((inst.k : ℝ) * (((inst.permRounds i).card - inst.req i : ℕ) : ℝ) +
      ∑ p ∈ Finset.range (inst.req i), (1 - incrementalBenefit (μ i) (p + 1)))

/-- Step 3 of `Alg-MaxTB-MRM` (`main.tex:1001-1006, 1073-1076`): extract the `k`-round matching
consisting of all edges `{x_i, y_j}` in round `h` corresponding to type-1 edges `{x_i^h, y_j^h}`
in `M`. -/
def extractMatching {inst : MRMInstance} (M : Finset (AuxLeft inst × AuxRight inst))
    (hM : IsMatching (auxEdge inst) M) : KRoundMatching inst where
  round := fun h =>
    univ.filter fun e : Fin inst.n × Fin inst.m =>
      ∃ hm : h ∈ inst.permRounds e.1, (⟨e.1, h, hm⟩, AuxRight.type1 e.2 h) ∈ M
  isMatching := fun h => by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨i, j⟩ he
      simp only [mem_filter, mem_univ, true_and] at he
      obtain ⟨hm, hmem⟩ := he
      have hedge := hM.1 _ hmem
      simp only [auxEdge, decide_true, Bool.true_and] at hedge
      exact hedge
    · intro i j₁ j₂ h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      obtain ⟨hm₁, hmem₁⟩ := h₁
      obtain ⟨hm₂, hmem₂⟩ := h₂
      have heq := hM.2.1 ⟨i, h, hm₁⟩ (AuxRight.type1 j₁ h) (AuxRight.type1 j₂ h) hmem₁ hmem₂
      injection heq
    · intro i₁ i₂ j h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      obtain ⟨hm₁, hmem₁⟩ := h₁
      obtain ⟨hm₂, hmem₂⟩ := h₂
      have heq := hM.2.2 ⟨i₁, h, hm₁⟩ ⟨i₂, h, hm₂⟩ (AuxRight.type1 j h) hmem₁ hmem₂
      exact congrArg AuxLeft.agent heq
  mem_permRounds := fun h ⟨i, j⟩ he => by
    simp only [mem_filter, mem_univ, true_and] at he
    exact he.1

/-- Membership in `extractMatching M hM` at round `h`. -/
theorem mem_extractMatching_round_iff {inst : MRMInstance}
    {M : Finset (AuxLeft inst × AuxRight inst)} (hM : IsMatching (auxEdge inst) M)
    (h : Fin inst.k) (i : Fin inst.n) (j : Fin inst.m) :
    (i, j) ∈ (extractMatching M hM).round h ↔
      ∃ hm : h ∈ inst.permRounds i, (⟨i, h, hm⟩, AuxRight.type1 j h) ∈ M := by
  simp [extractMatching]

/-! ### Private helper lemmas for matching surgery and summation -/

/-- Edge characterization for type-1 nodes in `G'`. -/
theorem auxEdge_iff_type1 {inst : MRMInstance} (u : AuxLeft inst) (j : Fin inst.m)
    (h : Fin inst.k) :
    auxEdge inst (u, .type1 j h) = true ↔ u.round = h ∧ inst.compat (u.agent, j) = true := by
  change (decide (u.round = h) && inst.compat (u.agent, j)) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Edge characterization for type-2 nodes in `G'`. -/
theorem auxEdge_iff_type2 {inst : MRMInstance} (u : AuxLeft inst) (i : Fin inst.n)
    (p : Fin (inst.req i)) : auxEdge inst (u, .type2 i p) = true ↔ u.agent = i := by
  change decide (u.agent = i) = true ↔ _
  exact decide_eq_true_iff

/-- Edge characterization for type-3 nodes in `G'`. -/
theorem auxEdge_iff_type3 {inst : MRMInstance} (u : AuxLeft inst) (i : Fin inst.n)
    (p : Fin ((inst.permRounds i).card - inst.req i)) :
    auxEdge inst (u, .type3 i p) = true ↔ u.agent = i := by
  change decide (u.agent = i) = true ↔ _
  exact decide_eq_true_iff

private theorem auxWeight_le_one_of_not_type3 {inst : MRMInstance} {μ : BenefitFamily inst}
    (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i)) (u : AuxLeft inst) (v : AuxRight inst)
    (hv : ∀ i p, v ≠ AuxRight.type3 i p) : auxWeight inst μ (u, v) ≤ 1 := by
  cases v with
  | type1 j h => simp
  | type2 i p =>
    simp only [auxWeight_type2]
    have hnn := (hvalid i).inc_nonneg (ℓ := p.val + 1) (by omega)
    linarith
  | type3 i p => exact absurd rfl (hv i p)

private theorem isMatching_insert_of_free {L R : Type*} [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)} (hM : IsMatching G M)
    {u : L} {v : R} (he : G (u, v) = true)
    (hu : ∀ v', (u, v') ∉ M) (hv : ∀ u', (u', v) ∉ M) :
    IsMatching G (insert (u, v) M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e hmem
    rcases mem_insert.1 hmem with rfl | hmem
    · exact he
    · exact hM.1 e hmem
  · intro a b₁ b₂ h₁ h₂
    rcases mem_insert.1 h₁ with h₁ | h₁ <;> rcases mem_insert.1 h₂ with h₂ | h₂
    · exact (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
    · exfalso; exact hu b₂ ((Prod.mk.inj h₁).1 ▸ h₂)
    · exfalso; exact hu b₁ ((Prod.mk.inj h₂).1 ▸ h₁)
    · exact hM.2.1 a b₁ b₂ h₁ h₂
  · intro a₁ a₂ b h₁ h₂
    rcases mem_insert.1 h₁ with h₁ | h₁ <;> rcases mem_insert.1 h₂ with h₂ | h₂
    · exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
    · exfalso; exact hv a₂ ((Prod.mk.inj h₁).2 ▸ h₂)
    · exfalso; exact hv a₁ ((Prod.mk.inj h₂).2 ▸ h₁)
    · exact hM.2.2 a₁ a₂ b h₁ h₂

private theorem isMatching_erase {L R : Type*} [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)} (hM : IsMatching G M) (e₀ : L × R) :
    IsMatching G (M.erase e₀) :=
  ⟨fun e he => hM.1 e (mem_of_mem_erase he),
   fun a b₁ b₂ h₁ h₂ => hM.2.1 a b₁ b₂ (mem_of_mem_erase h₁) (mem_of_mem_erase h₂),
   fun a₁ a₂ b h₁ h₂ => hM.2.2 a₁ a₂ b (mem_of_mem_erase h₁) (mem_of_mem_erase h₂)⟩

/-- Number of left nodes in `X'` belonging to agent `i` equals `|K_i|`. -/
theorem card_auxLeft_agent (inst : MRMInstance) (i : Fin inst.n) :
    (univ.filter fun u : AuxLeft inst => u.agent = i).card = (inst.permRounds i).card := by
  refine Finset.card_bij (fun u _ => u.round) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact hu ▸ u.mem
  · intro u₁ hu₁ u₂ hu₂ hr
    simp only [mem_filter, mem_univ, true_and] at hu₁ hu₂
    exact AuxLeft.ext (hu₁.trans hu₂.symm) hr
  · intro h hh
    exact ⟨⟨i, h, hh⟩, by simp, rfl⟩

/-- Key rearrangement inequality: for a monotone function `f` on `Finset.range ρ`, the sum over any
subset `S ⊆ Finset.range ρ` of cardinality `ρ - γ` (`γ ≤ ρ`) is bounded above by the sum over the
top `ρ - γ` indices `Finset.Ico γ ρ`. -/
private theorem sum_le_sum_Ico_of_monotone {ρ γ : ℕ} {f : ℕ → ℝ}
    (hf : ∀ ⦃a b : ℕ⦄, a ≤ b → b < ρ → f a ≤ f b) {S : Finset ℕ}
    (hSsub : S ⊆ Finset.range ρ) (hScard : S.card = ρ - γ) :
    ∑ p ∈ S, f p ≤ ∑ p ∈ Finset.Ico γ ρ, f p := by
  classical
  let A : Finset ℕ := S \ Finset.Ico γ ρ
  let B : Finset ℕ := S ∩ Finset.Ico γ ρ
  let C : Finset ℕ := Finset.Ico γ ρ \ S
  have hS : S = A ∪ B := (Finset.sdiff_union_inter S (Finset.Ico γ ρ)).symm
  have hIco : Finset.Ico γ ρ = C ∪ B := by
    dsimp only [B, C]
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter (Finset.Ico γ ρ) S).symm
  have hAB : Disjoint A B := Finset.disjoint_sdiff_inter S (Finset.Ico γ ρ)
  have hCB : Disjoint C B := by
    dsimp only [B, C]
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter (Finset.Ico γ ρ) S
  have hcard : A.card = C.card := by
    have h1 : A.card + B.card = ρ - γ := by
      rw [← Finset.card_union_of_disjoint hAB, ← hS, hScard]
    have h2 : C.card + B.card = ρ - γ := by
      rw [← Finset.card_union_of_disjoint hCB, ← hIco, Nat.card_Ico]
    omega
  rw [hS, Finset.sum_union hAB, hIco, Finset.sum_union hCB]
  have hAC : ∑ p ∈ A, f p ≤ ∑ p ∈ C, f p := by
    let e : A ≃ C := Finset.equivOfCardEq hcard
    rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort C]
    calc ∑ a : A, f a.1
        ≤ ∑ a : A, f (e a).1 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have haS : (a : ℕ) ∈ S := (Finset.mem_sdiff.1 a.2).1
          have haNot : (a : ℕ) ∉ Finset.Ico γ ρ := (Finset.mem_sdiff.1 a.2).2
          have haLt : (a : ℕ) < ρ := Finset.mem_range.1 (hSsub haS)
          have haLeγ : (a : ℕ) < γ := by
            simp only [Finset.mem_Ico] at haNot
            omega
          have hcIco : (e a : ℕ) ∈ Finset.Ico γ ρ := (Finset.mem_sdiff.1 (e a).2).1
          simp only [Finset.mem_Ico] at hcIco
          exact hf (by omega) hcIco.2
      _ = ∑ c : C, f c.1 := Fintype.sum_equiv e (fun a => f (e a).1) (fun c => f c.1) fun _ => rfl
  linarith

private theorem sum_type1_type2_identity {ρ γ : ℕ} (hγ : γ ≤ ρ) {μ : ℕ → ℝ} (h0 : μ 0 = 0) :
    (γ : ℝ) + ∑ p ∈ Finset.Ico γ ρ, (1 - incrementalBenefit μ (p + 1)) =
      ∑ p ∈ Finset.range ρ, (1 - incrementalBenefit μ (p + 1)) + μ γ := by
  have hsplit : Finset.range ρ = Finset.range γ ∪ Finset.Ico γ ρ := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range γ) (Finset.Ico γ ρ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_Ico] at hx2
    omega
  have hrγ : ∑ p ∈ Finset.range γ, (1 - incrementalBenefit μ (p + 1)) =
      (γ : ℝ) - μ γ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      benefit_eq_sum_incremental h0 γ]
  rw [hsplit, Finset.sum_union hdisj, hrγ]
  ring

/-! ### Lemma 4.3 (`lem:saturated_matching`, `main.tex:1031-1035, 1959-2025`) -/

/-- First half of Lemma `lem:saturated_matching` (`main.tex:1971-2002`): every maximum-weight
matching `M` of `G'` (under valid benefit functions) matches every type-3 resource node. -/
theorem type3_matched_of_isMaxWeightMatching {inst : MRMInstance} {μ : BenefitFamily inst}
    (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i))
    {M : Finset (AuxLeft inst × AuxRight inst)} (hmax : IsMaxWeightMatching inst μ M)
    (i : Fin inst.n) (p : Fin ((inst.permRounds i).card - inst.req i)) :
    ∃ u : AuxLeft inst, (u, AuxRight.type3 i p) ∈ M := by
  classical
  by_contra hfree
  push Not at hfree
  have hpos : 0 < (inst.permRounds i).card - inst.req i := Nat.pos_of_ne_zero (by
    intro hz; exact Fin.elim0 (hz ▸ p))
  have hkpos : 1 ≤ inst.k := by
    have hne : (inst.permRounds i).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨r, _⟩ := hne
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hk0 => Fin.elim0 (hk0 ▸ r))
  -- Count `X'_i` vertices matched to type-3 nodes of `i`
  let Xi : Finset (AuxLeft inst) := univ.filter fun u => u.agent = i
  let T3 : Finset (AuxLeft inst) := Xi.filter fun u =>
    ∃ q : Fin ((inst.permRounds i).card - inst.req i), (u, AuxRight.type3 i q) ∈ M
  have hT3_lt : T3.card < Xi.card := by
    have hT3_le : T3.card ≤ ((inst.permRounds i).card - inst.req i) - 1 := by
      let P3 : Finset (Fin ((inst.permRounds i).card - inst.req i)) := univ.erase p
      have hinj : ∀ u : T3, ∃ q : P3, (u.1, AuxRight.type3 i q.1) ∈ M := by
        intro u
        obtain ⟨q, hq⟩ := (mem_filter.1 u.2).2
        refine ⟨⟨q, mem_erase.2 ⟨?_, mem_univ q⟩⟩, hq⟩
        rintro rfl
        exact hfree u.1 hq
      choose f hfin using hinj
      have hfinj : Function.Injective f := by
        intro u₁ u₂ hfeq
        apply Subtype.ext
        exact hmax.isMatching.2.2 u₁.1 u₂.1 (AuxRight.type3 i (f u₁).1) (hfin u₁) (hfeq ▸ hfin u₂)
      have hcard_le := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_coe, P3, Finset.card_erase_of_mem (mem_univ p), Finset.card_univ,
        Fintype.card_fin] at hcard_le
      exact hcard_le
    have hXi : Xi.card = (inst.permRounds i).card := card_auxLeft_agent inst i
    have hreq := inst.req_le_card i
    omega
  have hex : ∃ u ∈ Xi, u ∉ T3 := by
    by_contra hall
    push Not at hall
    have hsub : Xi ⊆ T3 := fun u hu => hall u hu
    have := Finset.card_le_card hsub
    omega
  obtain ⟨u, huXi, huNotT3⟩ := hex
  have huAgent : u.agent = i := (mem_filter.1 huXi).2
  by_cases hum : ∃ v : AuxRight inst, (u, v) ∈ M
  · -- Case 2 (`main.tex:1988-1997`): replace `(u, v)` (weight ≤ 1) by `(u, type3 i p)` (weight k+1)
    obtain ⟨v, huv⟩ := hum
    have hvNot3 : ∀ i' p', v ≠ AuxRight.type3 i' p' := by
      rintro i' p' rfl
      have hedge := hmax.isMatching.1 (u, .type3 i' p') huv
      rw [auxEdge_iff_type3] at hedge
      have hi' : i' = i := hedge.symm.trans huAgent
      subst hi'
      exact huNotT3 (mem_filter.2 ⟨huXi, ⟨p', huv⟩⟩)
    let M' := insert (u, AuxRight.type3 i p) (M.erase (u, v))
    have hM' : IsMatching (auxEdge inst) M' := by
      refine isMatching_insert_of_free (isMatching_erase hmax.isMatching (u, v)) ?_ ?_ ?_
      · rw [auxEdge_iff_type3]; exact huAgent
      · intro v' hv'
        have hv'M := mem_of_mem_erase hv'
        have hveq := hmax.isMatching.2.1 u v' v hv'M huv
        subst hveq
        exact (mem_erase.1 hv').1 rfl
      · intro u' hu'
        exact hfree u' (mem_of_mem_erase hu')
    have hnotmem : (u, AuxRight.type3 i p) ∉ M.erase (u, v) :=
      fun h => hfree u (mem_of_mem_erase h)
    have hwt : auxMatchingWeight inst μ M' =
        auxMatchingWeight inst μ M - auxWeight inst μ (u, v) + ((inst.k : ℝ) + 1) := by
      simp only [auxMatchingWeight, matchingCost, M', Finset.sum_insert hnotmem,
        Finset.sum_erase_eq_sub huv, auxWeight_type3]
      ring
    have hvle : auxWeight inst μ (u, v) ≤ 1 := auxWeight_le_one_of_not_type3 hvalid u v hvNot3
    have hle := hmax.le_of_isMatching M' hM'
    have hkreal : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast hkpos
    linarith
  · -- Case 1 (`main.tex:1980-1985`): `u` is unmatched; add `(u, type3 i p)` of weight `k + 1`
    push Not at hum
    let M' := insert (u, AuxRight.type3 i p) M
    have hM' : IsMatching (auxEdge inst) M' :=
      isMatching_insert_of_free hmax.isMatching ((auxEdge_iff_type3 u i p).2 huAgent) hum hfree
    have hwt : auxMatchingWeight inst μ M' = auxMatchingWeight inst μ M + ((inst.k : ℝ) + 1) := by
      simp only [auxMatchingWeight, matchingCost, M', Finset.sum_insert (hum _), auxWeight_type3]
      ring
    have hle := hmax.le_of_isMatching M' hM'
    have hkreal : (1 : ℝ) ≤ (inst.k : ℝ) := by exact_mod_cast hkpos
    linarith

/-- **Lemma 4.3 (`lem:saturated_matching`, `main.tex:1031-1035, 1959-2025`)**: Given any
maximum-weight matching `M` of `G'` under valid benefit functions, there exists a **saturated**
maximum-weight matching `M'` with the exact same weight and the exact same type-1 edges as `M`. -/
theorem exists_saturated_of_isMaxWeightMatching {inst : MRMInstance} {μ : BenefitFamily inst}
    (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i))
    {M : Finset (AuxLeft inst × AuxRight inst)} (hmax : IsMaxWeightMatching inst μ M) :
    ∃ M' : Finset (AuxLeft inst × AuxRight inst),
      IsSaturated inst M' ∧ IsMaxWeightMatching inst μ M' ∧
      auxMatchingWeight inst μ M' = auxMatchingWeight inst μ M ∧
      ∀ (u : AuxLeft inst) (j : Fin inst.m) (h : Fin inst.k),
        (u, AuxRight.type1 j h) ∈ M' ↔ (u, AuxRight.type1 j h) ∈ M := by
  classical
  have ht3 : ∀ (i : Fin inst.n) (p : Fin ((inst.permRounds i).card - inst.req i)),
      ∃ u : AuxLeft inst, (u, AuxRight.type3 i p) ∈ M :=
    type3_matched_of_isMaxWeightMatching hvalid hmax
  let U : Fin inst.n → Finset (AuxLeft inst) := fun i =>
    (univ.filter fun u : AuxLeft inst => u.agent = i).filter fun u => ∀ v, (u, v) ∉ M
  let V2 : ∀ i : Fin inst.n, Finset (Fin (inst.req i)) := fun i =>
    univ.filter fun p : Fin (inst.req i) => ∀ u : AuxLeft inst, (u, AuxRight.type2 i p) ∉ M
  have hU_le_V2 : ∀ i : Fin inst.n, (U i).card ≤ (V2 i).card := by
    intro i
    let Xi : Finset (AuxLeft inst) := univ.filter fun u : AuxLeft inst => u.agent = i
    let M3 : Finset (AuxLeft inst) := Xi.filter fun u =>
      ∃ p : Fin ((inst.permRounds i).card - inst.req i), (u, AuxRight.type3 i p) ∈ M
    let M2 : Finset (AuxLeft inst) := Xi.filter fun u =>
      ∃ p : Fin (inst.req i), (u, AuxRight.type2 i p) ∈ M
    have hdisj1 : Disjoint (U i) M3 := by
      rw [Finset.disjoint_left]; intro u hu h3
      obtain ⟨p, hp⟩ := (mem_filter.1 h3).2; exact (mem_filter.1 hu).2 _ hp
    have hdisj2 : Disjoint (U i) M2 := by
      rw [Finset.disjoint_left]; intro u hu h2
      obtain ⟨p, hp⟩ := (mem_filter.1 h2).2; exact (mem_filter.1 hu).2 _ hp
    have hdisj3 : Disjoint M3 M2 := by
      rw [Finset.disjoint_left]; intro u h3 h2
      obtain ⟨p₃, hp₃⟩ := (mem_filter.1 h3).2; obtain ⟨p₂, hp₂⟩ := (mem_filter.1 h2).2
      have := hmax.isMatching.2.1 u _ _ hp₃ hp₂; cases this
    have hsub : U i ∪ (M3 ∪ M2) ⊆ Xi := by
      intro u hu
      rcases mem_union.1 hu with hu | hu
      · exact (mem_filter.1 hu).1
      · rcases mem_union.1 hu with hu | hu
        · exact (mem_filter.1 hu).1
        · exact (mem_filter.1 hu).1
    have hsum_le : (U i).card + M3.card + M2.card ≤ (inst.permRounds i).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hdisj1, hdisj2⟩),
        Finset.card_union_of_disjoint hdisj3, card_auxLeft_agent] at h1
      omega
    have hM3_card : M3.card = (inst.permRounds i).card - inst.req i := by
      choose g hg using ht3 i
      have hcard_fin : Fintype.card (Fin ((inst.permRounds i).card - inst.req i)) = M3.card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun p _ => g p) ?_ ?_ ?_
        · intro p _
          have hedge := hmax.isMatching.1 (g p, .type3 i p) (hg p)
          rw [auxEdge_iff_type3] at hedge
          exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hedge⟩, ⟨p, hg p⟩⟩
        · intro p₁ _ p₂ _ heq
          have h := hmax.isMatching.2.1 (g p₁) _ _ (hg p₁) (heq ▸ hg p₂)
          injection h with _ hp
        · intro u hu
          obtain ⟨p, hp⟩ := (mem_filter.1 hu).2
          exact ⟨p, mem_univ p, hmax.isMatching.2.2 (g p) u _ (hg p) hp⟩
      rw [← hcard_fin, Fintype.card_fin]
    have hM2_V2 : M2.card + (V2 i).card = inst.req i := by
      let matched2 : Finset (Fin (inst.req i)) :=
        univ.filter fun p : Fin (inst.req i) => ∃ u : AuxLeft inst, (u, AuxRight.type2 i p) ∈ M
      have hpart : matched2.card + (V2 i).card = inst.req i := by
        have hcomp : V2 i = univ \ matched2 := by ext p; simp [V2, matched2]
        have hsub' : matched2 ⊆ univ := subset_univ _
        rw [hcomp, Finset.card_sdiff_of_subset hsub', Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_univ matched2
        rw [Fintype.card_fin] at this
        omega
      have hM2_eq : M2.card = matched2.card := by
        refine Finset.card_bij (fun u hu => (mem_filter.1 hu).2.choose) ?_ ?_ ?_
        · intro u hu
          exact mem_filter.2 ⟨mem_univ _, u, (mem_filter.1 hu).2.choose_spec⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (mem_filter.1 hu₁).2.choose_spec
          have h2 := (mem_filter.1 hu₂).2.choose_spec
          exact hmax.isMatching.2.2 u₁ u₂ _ h1 (heq ▸ h2)
        · intro p hp
          obtain ⟨u, huM⟩ := (mem_filter.1 hp).2
          have hedge := hmax.isMatching.1 (u, .type2 i p) huM
          rw [auxEdge_iff_type2] at hedge
          have huM2 : u ∈ M2 := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hedge⟩, ⟨p, huM⟩⟩
          refine ⟨u, huM2, ?_⟩
          have h1 := (mem_filter.1 huM2).2.choose_spec
          have heq := hmax.isMatching.2.1 u _ _ h1 huM
          injection heq with _ hp'
      omega
    have hreq := inst.req_le_card i
    omega
  -- Choose an injection `emb i : U i ↪ V2 i` for every agent `i`
  have hexEmb : ∀ i : Fin inst.n, Nonempty ({ u // u ∈ U i } ↪ { p // p ∈ V2 i }) := by
    intro i
    have hcard : Fintype.card { u // u ∈ U i } ≤ Fintype.card { p // p ∈ V2 i } := by
      simpa using hU_le_V2 i
    exact Function.Embedding.nonempty_of_card_le hcard
  let emb : ∀ i : Fin inst.n, { u // u ∈ U i } ↪ { p // p ∈ V2 i } := fun i => (hexEmb i).some
  let added : Finset (AuxLeft inst × AuxRight inst) :=
    univ.biUnion fun i : Fin inst.n =>
      (U i).attach.image fun u => (u.1, AuxRight.type2 i (emb i u).1)
  have hmem_added : ∀ e : AuxLeft inst × AuxRight inst, e ∈ added ↔
      ∃ (i : Fin inst.n) (hu : e.1 ∈ U i), e.2 = AuxRight.type2 i (emb i ⟨e.1, hu⟩).1 := by
    intro ⟨u, v⟩
    simp only [added, mem_biUnion, mem_univ, true_and, mem_image, mem_attach, Prod.mk.injEq]
    constructor
    · rintro ⟨i, ⟨u', hu'⟩, rfl, hv⟩; exact ⟨i, hu', hv.symm⟩
    · rintro ⟨i, hu, hv⟩; exact ⟨i, ⟨u, hu⟩, rfl, hv.symm⟩
  have hdisj_M_added : Disjoint M added := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ hMmem hadd
    obtain ⟨i, hu, _⟩ := (hmem_added (u, v)).1 hadd
    exact (mem_filter.1 hu).2 v hMmem
  -- Every added edge has weight `0`
  have hwt_added_zero : ∀ e ∈ added, auxWeight inst μ e = 0 := by
    intro ⟨u, v⟩ he
    obtain ⟨i, hu, hv⟩ := (hmem_added (u, v)).1 he
    dsimp only at hv
    rw [hv]
    set p := (emb i ⟨u, hu⟩).1
    have hpV2 : p ∈ V2 i := (emb i ⟨u, hu⟩).2
    have huAgent : u.agent = i := (mem_filter.1 (mem_filter.1 hu).1).2
    have huFree : ∀ v', (u, v') ∉ M := (mem_filter.1 hu).2
    have hpFree : ∀ u', (u', AuxRight.type2 i p) ∉ M := (mem_filter.1 hpV2).2
    have hM1 : IsMatching (auxEdge inst) (insert (u, AuxRight.type2 i p) M) :=
      isMatching_insert_of_free hmax.isMatching ((auxEdge_iff_type2 u i p).2 huAgent) huFree hpFree
    have hle := hmax.le_of_isMatching _ hM1
    have hsum : auxMatchingWeight inst μ (insert (u, AuxRight.type2 i p) M) =
        auxWeight inst μ (u, AuxRight.type2 i p) + auxMatchingWeight inst μ M := by
      simp only [auxMatchingWeight, matchingCost, Finset.sum_insert (huFree _)]
    have hnonneg : 0 ≤ auxWeight inst μ (u, AuxRight.type2 i p) := by
      simp only [auxWeight_type2]
      have hle1 := (hvalid i).inc_le_one (ℓ := p.val + 1) (by omega) (by omega)
      linarith
    linarith
  let M' : Finset (AuxLeft inst × AuxRight inst) := M ∪ added
  have hM'_match : IsMatching (auxEdge inst) M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨u, v⟩ he
      rcases mem_union.1 he with h1 | h2
      · exact hmax.isMatching.1 _ h1
      · obtain ⟨i, hu, hv⟩ := (hmem_added (u, v)).1 h2
        dsimp only at hv
        rw [hv, auxEdge_iff_type2]
        exact (mem_filter.1 (mem_filter.1 hu).1).2
    · intro u v₁ v₂ h1 h2
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · exact hmax.isMatching.2.1 u v₁ v₂ h1 h2
      · obtain ⟨i, hu, _⟩ := (hmem_added (u, v₂)).1 h2
        exact absurd h1 ((mem_filter.1 hu).2 v₁)
      · obtain ⟨i, hu, _⟩ := (hmem_added (u, v₁)).1 h1
        exact absurd h2 ((mem_filter.1 hu).2 v₂)
      · obtain ⟨i₁, hu₁, hv₁⟩ := (hmem_added (u, v₁)).1 h1
        obtain ⟨i₂, hu₂, hv₂⟩ := (hmem_added (u, v₂)).1 h2
        have hi : i₁ = i₂ :=
          ((mem_filter.1 (mem_filter.1 hu₁).1).2).symm.trans (mem_filter.1 (mem_filter.1 hu₂).1).2
        subst hi
        exact hv₁.trans hv₂.symm
    · intro u₁ u₂ v h1 h2
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · exact hmax.isMatching.2.2 u₁ u₂ v h1 h2
      · obtain ⟨i, hu₂, hv⟩ := (hmem_added (u₂, v)).1 h2
        exact absurd (hv ▸ h1) ((mem_filter.1 (emb i ⟨u₂, hu₂⟩).2).2 u₁)
      · obtain ⟨i, hu₁, hv⟩ := (hmem_added (u₁, v)).1 h1
        exact absurd (hv ▸ h2) ((mem_filter.1 (emb i ⟨u₁, hu₁⟩).2).2 u₂)
      · obtain ⟨i₁, hu₁, hv₁⟩ := (hmem_added (u₁, v)).1 h1
        obtain ⟨i₂, hu₂, hv₂⟩ := (hmem_added (u₂, v)).1 h2
        have hveq : AuxRight.type2 i₁ (emb i₁ ⟨u₁, hu₁⟩).1 =
            AuxRight.type2 i₂ (emb i₂ ⟨u₂, hu₂⟩).1 := hv₁.symm.trans hv₂
        injection hveq with hi hp
        subst hi
        have hsubeq : emb i₁ ⟨u₁, hu₁⟩ = emb i₁ ⟨u₂, hu₂⟩ := Subtype.ext (eq_of_heq hp)
        exact congrArg Subtype.val ((emb i₁).injective hsubeq)
  have hwt_eq : auxMatchingWeight inst μ M' = auxMatchingWeight inst μ M := by
    simp only [auxMatchingWeight, matchingCost, M', Finset.sum_union hdisj_M_added,
      Finset.sum_eq_zero hwt_added_zero, add_zero]
  refine ⟨M', ⟨hM'_match, ?_, ?_⟩,
    ⟨hM'_match, fun M'' hM'' => hwt_eq.symm ▸ hmax.le_of_isMatching M'' hM''⟩,
    hwt_eq, ?_⟩
  · intro u
    by_cases hum : ∃ v, (u, v) ∈ M
    · obtain ⟨v, hv⟩ := hum
      exact ⟨v, mem_union_left added hv⟩
    · push Not at hum
      have huU : u ∈ U u.agent := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, hum⟩
      exact ⟨AuxRight.type2 u.agent (emb u.agent ⟨u, huU⟩).1,
        mem_union_right M ((hmem_added _).2 ⟨u.agent, huU, rfl⟩)⟩
  · intro i p
    obtain ⟨u, hu⟩ := ht3 i p
    exact ⟨u, mem_union_left added hu⟩
  · intro u j h
    simp only [M', mem_union, hmem_added]
    constructor
    · rintro (hMmem | ⟨_, _, hcon⟩)
      · exact hMmem
      · cases hcon
    · exact Or.inl

/-! ### Weight analysis of saturated matchings (Lemmas 4.4 and 4.5) -/

/-- For any saturated matching `M` of `G'`, the extracted `k`-round matching `extractMatching M`
is bounded (`γ_i ≤ ρ_i`) and satisfies `auxMatchingWeight M ≤ totalBenefit + lambdaOffset`. -/
theorem saturated_matching_extract_bounded_and_weight_le {inst : MRMInstance}
    {μ : BenefitFamily inst} (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i))
    {M : Finset (AuxLeft inst × AuxRight inst)} (hsat : IsSaturated inst M) :
    (extractMatching M hsat.isMatching).IsBounded ∧
      auxMatchingWeight inst μ M ≤
        totalBenefit μ (extractMatching M hsat.isMatching) + lambdaOffset inst μ := by
  classical
  let sol := extractMatching M hsat.isMatching
  have hM_sum : auxMatchingWeight inst μ M =
      ∑ i : Fin inst.n, ∑ e ∈ M.filter (fun e => e.1.agent = i), auxWeight inst μ e := by
    simp only [auxMatchingWeight, matchingCost]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : AuxLeft inst × AuxRight inst => e.1.agent)
      (fun _ _ => mem_univ _)]
  have hagent : ∀ i : Fin inst.n,
      sol.assignedCount i ≤ inst.req i ∧
      ∑ e ∈ M.filter (fun e => e.1.agent = i), auxWeight inst μ e ≤
        μ i (sol.assignedCount i) +
          (((inst.k : ℝ) + 1) * (((inst.permRounds i).card - inst.req i : ℕ) : ℝ) +
            ∑ p ∈ Finset.range (inst.req i), (1 - incrementalBenefit (μ i) (p + 1))) := by
    intro i
    let Mi := M.filter fun e : AuxLeft inst × AuxRight inst => e.1.agent = i
    let M1 := Mi.filter fun e => match e.2 with | .type1 _ _ => true | _ => false
    let M2 := Mi.filter fun e => match e.2 with | .type2 _ _ => true | _ => false
    let M3 := Mi.filter fun e => match e.2 with | .type3 _ _ => true | _ => false
    have hdisj12 : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2; cases v <;> simp [M1, M2] at h1 h2
    have hdisj13 : Disjoint M1 M3 := by
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h3; cases v <;> simp [M1, M3] at h1 h3
    have hdisj23 : Disjoint M2 M3 := by
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h2 h3; cases v <;> simp [M2, M3] at h2 h3
    have hMi_eq : Mi = M1 ∪ (M2 ∪ M3) := by
      ext ⟨u, v⟩; cases v <;> simp [M1, M2, M3]
    have hMi_card : Mi.card = (inst.permRounds i).card := by
      rw [← card_auxLeft_agent inst i]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
      · intro e₁ h₁ e₂ h₂ hfst
        exact Prod.ext hfst (hsat.isMatching.2.1 e₁.1 e₁.2 e₂.2 (mem_filter.1 h₁).1
          (hfst ▸ (mem_filter.1 h₂).1))
      · intro u hu
        obtain ⟨v, hv⟩ := hsat.left_covered u
        exact ⟨(u, v), mem_filter.2 ⟨hv, (mem_filter.1 hu).2⟩, rfl⟩
    have hM3_card : M3.card = (inst.permRounds i).card - inst.req i := by
      have hbij : Fintype.card (Fin ((inst.permRounds i).card - inst.req i)) = M3.card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun p _ => ((hsat.type3_covered i p).choose, AuxRight.type3 i p)) ?_ ?_ ?_
        · intro p _
          have hmem := (hsat.type3_covered i p).choose_spec
          have hedge := hsat.isMatching.1 _ hmem
          rw [auxEdge_iff_type3] at hedge
          exact mem_filter.2 ⟨mem_filter.2 ⟨hmem, hedge⟩, rfl⟩
        · intro p₁ _ p₂ _ heq
          have hv := (Prod.mk.inj heq).2
          injection hv with _ hp
        · intro ⟨u, v⟩ he
          cases v with
          | type1 _ _ => simp [M3] at he
          | type2 _ _ => simp [M3] at he
          | type3 i' p =>
            have hmem := (mem_filter.1 (mem_filter.1 he).1).1
            have huAgent := (mem_filter.1 (mem_filter.1 he).1).2
            have hedge := hsat.isMatching.1 _ hmem
            rw [auxEdge_iff_type3] at hedge
            have hi' : i' = i := hedge.symm.trans huAgent
            rcases hi' with rfl
            refine ⟨p, mem_univ p, Prod.ext ?_ rfl⟩
            exact hsat.isMatching.2.2 _ _ _ (hsat.type3_covered i' p).choose_spec hmem
      rw [← hbij, Fintype.card_fin]
    have hM1_card : M1.card = sol.assignedCount i := by
      rw [KRoundMatching.assignedCount_eq_card]
      refine Finset.card_bij (fun e _ => e.1.round) ?_ ?_ ?_
      · intro ⟨u, v⟩ he
        cases v with
        | type1 j h =>
          have hmem := (mem_filter.1 (mem_filter.1 he).1).1
          have huAgent := (mem_filter.1 (mem_filter.1 he).1).2
          have hedge := hsat.isMatching.1 _ hmem
          rw [auxEdge_iff_type1] at hedge
          rw [KRoundMatching.mem_matchedRounds_iff]
          refine ⟨j, (mem_extractMatching_round_iff hsat.isMatching u.round i j).2
            ⟨huAgent ▸ u.mem, ?_⟩⟩
          have hu_eq : (⟨i, u.round, huAgent ▸ u.mem⟩ : AuxLeft inst) = u :=
            AuxLeft.ext huAgent.symm rfl
          rw [hu_eq, hedge.1]
          exact hmem
        | type2 _ _ => simp [M1] at he
        | type3 _ _ => simp [M1] at he
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hr
        have hu₁ := (mem_filter.1 (mem_filter.1 h₁).1).2
        have hu₂ := (mem_filter.1 (mem_filter.1 h₂).1).2
        have hu_eq : u₁ = u₂ := AuxLeft.ext (hu₁.trans hu₂.symm) hr
        exact Prod.ext hu_eq (hsat.isMatching.2.1 u₁ v₁ v₂ (mem_filter.1 (mem_filter.1 h₁).1).1
          (hu_eq ▸ (mem_filter.1 (mem_filter.1 h₂).1).1))
      · intro h hh
        rw [KRoundMatching.mem_matchedRounds_iff] at hh
        obtain ⟨j, hj⟩ := hh
        obtain ⟨hm, hmem⟩ := (mem_extractMatching_round_iff hsat.isMatching h i j).1 hj
        exact ⟨(⟨i, h, hm⟩, AuxRight.type1 j h),
          mem_filter.2 ⟨mem_filter.2 ⟨hmem, rfl⟩, rfl⟩, rfl⟩
    have hcard_sum : M1.card + M2.card + M3.card = (inst.permRounds i).card := by
      rw [← hMi_card, hMi_eq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hdisj12, hdisj13⟩),
        Finset.card_union_of_disjoint hdisj23]
      omega
    have hreq := inst.req_le_card i
    have hγ_le : sol.assignedCount i ≤ inst.req i := by omega
    have hM2_card : M2.card = inst.req i - sol.assignedCount i := by omega
    have hsum1 : ∑ e ∈ M1, auxWeight inst μ e = (sol.assignedCount i : ℝ) := by
      have h1 : ∀ e ∈ M1, auxWeight inst μ e = 1 := by
        intro ⟨u, v⟩ he
        cases v with
        | type1 _ _ => rfl
        | type2 _ _ => simp [M1] at he
        | type3 _ _ => simp [M1] at he
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hM1_card]
    have hsum3 : ∑ e ∈ M3, auxWeight inst μ e =
        ((inst.k : ℝ) + 1) * (((inst.permRounds i).card - inst.req i : ℕ) : ℝ) := by
      have h3 : ∀ e ∈ M3, auxWeight inst μ e = (inst.k : ℝ) + 1 := by
        intro ⟨u, v⟩ he
        cases v with
        | type1 _ _ => simp [M3] at he
        | type2 _ _ => simp [M3] at he
        | type3 _ _ => rfl
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, hM3_card, mul_comm]
    have hM2_idx : ∀ e ∈ M2, ∃ p : Fin (inst.req i), e.2 = AuxRight.type2 i p := by
      intro ⟨u, v⟩ he
      cases v with
      | type1 _ _ => simp [M2] at he
      | type3 _ _ => simp [M2] at he
      | type2 i' p =>
        have hmem := (mem_filter.1 (mem_filter.1 he).1).1
        have huAgent := (mem_filter.1 (mem_filter.1 he).1).2
        have hedge := hsat.isMatching.1 _ hmem
        rw [auxEdge_iff_type2] at hedge
        have hi' : i' = i := hedge.symm.trans huAgent
        subst hi'
        exact ⟨p, rfl⟩
    let S2 : Finset ℕ := M2.attach.image fun e => (hM2_idx e.1 e.2).choose.val
    have hS2_sub : S2 ⊆ Finset.range (inst.req i) := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hM2_idx e.1 e.2).choose.isLt
    have hS2_inj : ∀ e₁ ∈ M2.attach, ∀ e₂ ∈ M2.attach,
        (hM2_idx e₁.1 e₁.2).choose.val = (hM2_idx e₂.1 e₂.2).choose.val → e₁ = e₂ := by
      intro e₁ _ e₂ _ hval
      apply Subtype.ext
      have hp : (hM2_idx e₁.1 e₁.2).choose = (hM2_idx e₂.1 e₂.2).choose := Fin.ext hval
      have hv : e₁.1.2 = e₂.1.2 :=
        (hM2_idx e₁.1 e₁.2).choose_spec.trans (hp ▸ (hM2_idx e₂.1 e₂.2).choose_spec.symm)
      have h1M := (mem_filter.1 (mem_filter.1 e₁.2).1).1
      have h2M := (mem_filter.1 (mem_filter.1 e₂.2).1).1
      have hu := hsat.isMatching.2.2 e₁.1.1 e₂.1.1 e₁.1.2 h1M (hv ▸ h2M)
      exact Prod.ext hu hv
    have hS2_card : S2.card = inst.req i - sol.assignedCount i := by
      rw [Finset.card_image_of_injOn hS2_inj, Finset.card_attach, hM2_card]
    have hsum2_eq : ∑ e ∈ M2, auxWeight inst μ e =
        ∑ p ∈ S2, (1 - incrementalBenefit (μ i) (p + 1)) := by
      rw [Finset.sum_image hS2_inj, ← Finset.sum_attach M2]
      refine Finset.sum_congr rfl fun e _ => ?_
      set p := (hM2_idx e.1 e.2).choose
      have hv : e.1.2 = AuxRight.type2 i p := (hM2_idx e.1 e.2).choose_spec
      change auxWeight inst μ (e.1.1, e.1.2) = 1 - incrementalBenefit (μ i) (p.val + 1)
      rw [hv, auxWeight_type2]
    have hsum2_le : ∑ e ∈ M2, auxWeight inst μ e ≤
        ∑ p ∈ Finset.Ico (sol.assignedCount i) (inst.req i),
          (1 - incrementalBenefit (μ i) (p + 1)) := by
      rw [hsum2_eq]
      refine sum_le_sum_Ico_of_monotone (fun a b hab hb => ?_) hS2_sub hS2_card
      have hant := (hvalid i).inc_antitone (a := a + 1) (b := b + 1)
        (by omega) (by omega) (by omega)
      linarith
    have hsum_Mi : ∑ e ∈ Mi, auxWeight inst μ e =
        ∑ e ∈ M1, auxWeight inst μ e + ∑ e ∈ M2, auxWeight inst μ e +
          ∑ e ∈ M3, auxWeight inst μ e := by
      rw [hMi_eq,
        Finset.sum_union (Finset.disjoint_union_right.2 ⟨hdisj12, hdisj13⟩),
        Finset.sum_union hdisj23]
      ring
    have hid := sum_type1_type2_identity hγ_le (hvalid i).zero_eq
    refine ⟨hγ_le, ?_⟩
    rw [hsum_Mi, hsum1, hsum3]
    linarith
  refine ⟨(KRoundMatching.isBounded_iff sol).2 fun i => (hagent i).1, ?_⟩
  rw [hM_sum, totalBenefit_eq_sum, lambdaOffset, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hagent i).2

/-- **Lemma 4.5 (`lem:benefit-to-matching`, `main.tex:1121-1124, 2030-2080`)**: Given any bounded
`k`-round matching `sol` with benefit `Q`, there exists a saturated matching `M` of `G'` with
weight `Q + λ` (requiring only `(P1)` `μ_i(0) = 0`). -/
theorem exists_saturated_matching_of_solution {inst : MRMInstance} {μ : BenefitFamily inst}
    (h0 : ∀ i, μ i 0 = 0) {sol : KRoundMatching inst} (hB : sol.IsBounded) :
    ∃ M : Finset (AuxLeft inst × AuxRight inst),
      IsSaturated inst M ∧
      auxMatchingWeight inst μ M = totalBenefit μ sol + lambdaOffset inst μ := by
  classical
  have hB' := (KRoundMatching.isBounded_iff sol).1 hB
  have hpart : ∀ i : Fin inst.n,
      ∃ (R3 R2 : Finset (Fin inst.k)),
        R3 ⊆ inst.permRounds i \ sol.matchedRounds i ∧
        R2 = (inst.permRounds i \ sol.matchedRounds i) \ R3 ∧
        R3.card = (inst.permRounds i).card - inst.req i ∧
        R2.card = inst.req i - sol.assignedCount i := by
    intro i
    have hsub := sol.matchedRounds_subset_permRounds i
    have hcard_rem : (inst.permRounds i \ sol.matchedRounds i).card =
        (inst.permRounds i).card - sol.assignedCount i := by
      rw [Finset.card_sdiff_of_subset hsub, KRoundMatching.assignedCount_eq_card]
    have hγ := hB' i
    have hreq := inst.req_le_card i
    obtain ⟨R3, hR3sub, hR3card⟩ :=
      Finset.exists_subset_card_eq (s := inst.permRounds i \ sol.matchedRounds i)
        (n := (inst.permRounds i).card - inst.req i) (by omega)
    refine ⟨R3, (inst.permRounds i \ sol.matchedRounds i) \ R3, hR3sub, rfl, hR3card, ?_⟩
    rw [Finset.card_sdiff_of_subset hR3sub, hcard_rem, hR3card]
    omega
  choose R3 R2 hR3sub hR2eq hR3card hR2card using hpart
  let e3 : ∀ i : Fin inst.n, R3 i ≃ Fin ((inst.permRounds i).card - inst.req i) := fun i =>
    Fintype.equivFinOfCardEq (by simpa using hR3card i)
  let e2 : ∀ i : Fin inst.n, R2 i ≃ Finset.Ico (sol.assignedCount i) (inst.req i) := fun i =>
    Finset.equivOfCardEq (by rw [hR2card i, Nat.card_Ico])
  let edges1 : Finset (AuxLeft inst × AuxRight inst) :=
    univ.biUnion fun h : Fin inst.k =>
      (sol.round h).attach.image fun e =>
        (⟨e.1.1, h, sol.mem_permRounds h e.1 e.2⟩, AuxRight.type1 e.1.2 h)
  let edges2 : Finset (AuxLeft inst × AuxRight inst) :=
    univ.biUnion fun i : Fin inst.n =>
      (R2 i).attach.image fun (r : { x // x ∈ R2 i }) =>
        let hrK : r.1 ∈ inst.permRounds i := by
          have hr : r.1 ∈ (inst.permRounds i \ sol.matchedRounds i) \ R3 i := by
            simpa only [← hR2eq i] using r.2
          exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hr).1).1
        let idx : Fin (inst.req i) :=
          ⟨(e2 i r).1, (Finset.mem_Ico.1 (e2 i r).2).2⟩
        (⟨i, r.1, hrK⟩, AuxRight.type2 i idx)
  let edges3 : Finset (AuxLeft inst × AuxRight inst) :=
    univ.biUnion fun i : Fin inst.n =>
      (R3 i).attach.image fun (r : { x // x ∈ R3 i }) =>
        let hrK : r.1 ∈ inst.permRounds i :=
          (Finset.mem_sdiff.1 (hR3sub i r.2)).1
        (⟨i, r.1, hrK⟩, AuxRight.type3 i (e3 i r))
  let M : Finset (AuxLeft inst × AuxRight inst) := edges1 ∪ (edges2 ∪ edges3)
  have hmem1 : ∀ e, e ∈ edges1 ↔ ∃ (j : Fin inst.m),
      (e.1.agent, j) ∈ sol.round e.1.round ∧ e.2 = AuxRight.type1 j e.1.round := by
    intro ⟨u, v⟩
    simp only [edges1, mem_biUnion, mem_univ, true_and, mem_image, mem_attach, Prod.mk.injEq]
    constructor
    · rintro ⟨h, ⟨⟨i, j⟩, hij⟩, hu, rfl⟩
      rcases u with ⟨ua, ur, um⟩
      have hu1 : ua = i := congrArg AuxLeft.agent hu.symm
      have hu2 : ur = h := congrArg AuxLeft.round hu.symm
      subst hu1; subst hu2
      exact ⟨j, hij, rfl⟩
    · rintro ⟨j, hij, rfl⟩
      exact ⟨u.round, ⟨(u.agent, j), hij⟩, AuxLeft.ext rfl rfl, rfl⟩
  have hmem2 : ∀ e, e ∈ edges2 ↔ ∃ (hr : e.1.round ∈ R2 e.1.agent),
      e.2 = AuxRight.type2 e.1.agent
        ⟨(e2 e.1.agent ⟨e.1.round, hr⟩).1,
          (Finset.mem_Ico.1 (e2 e.1.agent ⟨e.1.round, hr⟩).2).2⟩ := by
    intro ⟨u, v⟩
    simp only [edges2, mem_biUnion, mem_univ, true_and, mem_image, mem_attach, Prod.mk.injEq]
    constructor
    · rintro ⟨i, ⟨r, hr⟩, hu, hv⟩
      rcases u with ⟨ua, ur, um⟩
      have hu1 : ua = i := congrArg AuxLeft.agent hu.symm
      have hu2 : ur = r := congrArg AuxLeft.round hu.symm
      subst hu1; subst hu2
      exact ⟨hr, hv.symm⟩
    · rintro ⟨hr, hv⟩
      exact ⟨u.agent, ⟨u.round, hr⟩, AuxLeft.ext rfl rfl, hv.symm⟩
  have hmem3 : ∀ e, e ∈ edges3 ↔ ∃ (hr : e.1.round ∈ R3 e.1.agent),
      e.2 = AuxRight.type3 e.1.agent (e3 e.1.agent ⟨e.1.round, hr⟩) := by
    intro ⟨u, v⟩
    simp only [edges3, mem_biUnion, mem_univ, true_and, mem_image, mem_attach, Prod.mk.injEq]
    constructor
    · rintro ⟨i, ⟨r, hr⟩, hu, hv⟩
      rcases u with ⟨ua, ur, um⟩
      have hu1 : ua = i := congrArg AuxLeft.agent hu.symm
      have hu2 : ur = r := congrArg AuxLeft.round hu.symm
      subst hu1; subst hu2
      exact ⟨hr, hv.symm⟩
    · rintro ⟨hr, hv⟩
      exact ⟨u.agent, ⟨u.round, hr⟩, AuxLeft.ext rfl rfl, hv.symm⟩
  have hdisj12 : Disjoint edges1 edges2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨_, _, hv1⟩ := (hmem1 e).1 h1; obtain ⟨_, hv2⟩ := (hmem2 e).1 h2
    rw [hv1] at hv2; cases hv2
  have hdisj13 : Disjoint edges1 edges3 := by
    rw [Finset.disjoint_left]; intro e h1 h3
    obtain ⟨_, _, hv1⟩ := (hmem1 e).1 h1; obtain ⟨_, hv3⟩ := (hmem3 e).1 h3
    rw [hv1] at hv3; cases hv3
  have hdisj23 : Disjoint edges2 edges3 := by
    rw [Finset.disjoint_left]; intro e h2 h3
    obtain ⟨_, hv2⟩ := (hmem2 e).1 h2; obtain ⟨_, hv3⟩ := (hmem3 e).1 h3
    rw [hv2] at hv3; cases hv3
  have hr_disj12 : ∀ i r, r ∈ sol.matchedRounds i → r ∉ R2 i := by
    intro i r hr hr2; rw [hR2eq i] at hr2
    exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hr2).1).2 hr
  have hr_disj13 : ∀ i r, r ∈ sol.matchedRounds i → r ∉ R3 i := fun i r hr hr3 =>
    (Finset.mem_sdiff.1 (hR3sub i hr3)).2 hr
  have hr_disj23 : ∀ i r, r ∈ R2 i → r ∉ R3 i := by
    intro i r hr2; rw [hR2eq i] at hr2
    exact (Finset.mem_sdiff.1 hr2).2
  have hM_match : IsMatching (auxEdge inst) M := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨u, v⟩ he
      rcases mem_union.1 he with h1 | h23
      · obtain ⟨j, hij, hv⟩ := (hmem1 (u, v)).1 h1
        dsimp only at hij hv
        rw [hv, auxEdge_iff_type1]
        exact ⟨rfl, (sol.isMatching u.round).1 _ hij⟩
      · rcases mem_union.1 h23 with h2 | h3
        · obtain ⟨_, hv⟩ := (hmem2 (u, v)).1 h2; dsimp only at hv; rw [hv, auxEdge_iff_type2]
        · obtain ⟨_, hv⟩ := (hmem3 (u, v)).1 h3; dsimp only at hv; rw [hv, auxEdge_iff_type3]
    · intro u v₁ v₂ h1 h2
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · obtain ⟨j₁, hj₁, hv₁⟩ := (hmem1 (u, v₁)).1 h1
        obtain ⟨j₂, hj₂, hv₂⟩ := (hmem1 (u, v₂)).1 h2
        dsimp only at hj₁ hv₁ hj₂ hv₂
        rw [hv₁, hv₂, (sol.isMatching u.round).2.1 u.agent j₁ j₂ hj₁ hj₂]
      · obtain ⟨j₁, hj₁, _⟩ := (hmem1 (u, v₁)).1 h1
        have hmr : u.round ∈ sol.matchedRounds u.agent := (sol.mem_matchedRounds_iff).2 ⟨j₁, hj₁⟩
        rcases mem_union.1 h2 with h2 | h2
        · obtain ⟨hr2, _⟩ := (hmem2 (u, v₂)).1 h2; exact absurd hr2 (hr_disj12 _ _ hmr)
        · obtain ⟨hr3, _⟩ := (hmem3 (u, v₂)).1 h2; exact absurd hr3 (hr_disj13 _ _ hmr)
      · obtain ⟨j₂, hj₂, _⟩ := (hmem1 (u, v₂)).1 h2
        have hmr : u.round ∈ sol.matchedRounds u.agent := (sol.mem_matchedRounds_iff).2 ⟨j₂, hj₂⟩
        rcases mem_union.1 h1 with h1 | h1
        · obtain ⟨hr2, _⟩ := (hmem2 (u, v₁)).1 h1; exact absurd hr2 (hr_disj12 _ _ hmr)
        · obtain ⟨hr3, _⟩ := (hmem3 (u, v₁)).1 h1; exact absurd hr3 (hr_disj13 _ _ hmr)
      · rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
        · obtain ⟨_, hv1⟩ := (hmem2 (u, v₁)).1 h1
          obtain ⟨_, hv2⟩ := (hmem2 (u, v₂)).1 h2
          exact hv1.trans hv2.symm
        · obtain ⟨hr2, _⟩ := (hmem2 (u, v₁)).1 h1
          obtain ⟨hr3, _⟩ := (hmem3 (u, v₂)).1 h2
          exact absurd hr3 (hr_disj23 _ _ hr2)
        · obtain ⟨hr3, _⟩ := (hmem3 (u, v₁)).1 h1
          obtain ⟨hr2, _⟩ := (hmem2 (u, v₂)).1 h2
          exact absurd hr3 (hr_disj23 _ _ hr2)
        · obtain ⟨_, hv1⟩ := (hmem3 (u, v₁)).1 h1
          obtain ⟨_, hv2⟩ := (hmem3 (u, v₂)).1 h2
          exact hv1.trans hv2.symm
    · intro u₁ u₂ v h1 h2
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · obtain ⟨j₁, hj₁, hv₁⟩ := (hmem1 (u₁, v)).1 h1
        obtain ⟨j₂, hj₂, hv₂⟩ := (hmem1 (u₂, v)).1 h2
        have hv := hv₁.symm.trans hv₂
        injection hv with hj hr
        subst hj
        have ha := (sol.isMatching u₁.round).2.2 u₁.agent u₂.agent j₁ hj₁ (hr ▸ hj₂)
        exact AuxLeft.ext ha hr
      · obtain ⟨_, _, hv₁⟩ := (hmem1 (u₁, v)).1 h1
        rcases mem_union.1 h2 with h2 | h2
        · obtain ⟨_, hv₂⟩ := (hmem2 (u₂, v)).1 h2; rw [hv₁] at hv₂; cases hv₂
        · obtain ⟨_, hv₂⟩ := (hmem3 (u₂, v)).1 h2; rw [hv₁] at hv₂; cases hv₂
      · obtain ⟨_, _, hv₂⟩ := (hmem1 (u₂, v)).1 h2
        rcases mem_union.1 h1 with h1 | h1
        · obtain ⟨_, hv₁⟩ := (hmem2 (u₁, v)).1 h1; rw [hv₁] at hv₂; cases hv₂
        · obtain ⟨_, hv₁⟩ := (hmem3 (u₁, v)).1 h1; rw [hv₁] at hv₂; cases hv₂
      · rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
        · obtain ⟨hr1, hv1⟩ := (hmem2 (u₁, v)).1 h1
          obtain ⟨hr2, hv2⟩ := (hmem2 (u₂, v)).1 h2
          have hv := hv1.symm.trans hv2
          injection hv with ha hp
          rcases u₁ with ⟨a₁, r₁, m₁⟩
          rcases u₂ with ⟨a₂, r₂, m₂⟩
          dsimp only at ha hp hr1 hr2 ⊢
          subst ha
          have hfin : (⟨(e2 a₁ ⟨r₁, hr1⟩).1, _⟩ : Fin (inst.req a₁)) =
              ⟨(e2 a₁ ⟨r₂, hr2⟩).1, _⟩ := eq_of_heq hp
          have hsub : e2 a₁ ⟨r₁, hr1⟩ = e2 a₁ ⟨r₂, hr2⟩ := Subtype.ext (congrArg Fin.val hfin)
          have hr : r₁ = r₂ := congrArg Subtype.val ((e2 a₁).injective hsub)
          exact AuxLeft.ext rfl hr
        · obtain ⟨_, hv1⟩ := (hmem2 (u₁, v)).1 h1
          obtain ⟨_, hv2⟩ := (hmem3 (u₂, v)).1 h2
          rw [hv1] at hv2; cases hv2
        · obtain ⟨_, hv1⟩ := (hmem3 (u₁, v)).1 h1
          obtain ⟨_, hv2⟩ := (hmem2 (u₂, v)).1 h2
          rw [hv1] at hv2; cases hv2
        · obtain ⟨hr1, hv1⟩ := (hmem3 (u₁, v)).1 h1
          obtain ⟨hr2, hv2⟩ := (hmem3 (u₂, v)).1 h2
          have hv := hv1.symm.trans hv2
          injection hv with ha hp
          rcases u₁ with ⟨a₁, r₁, m₁⟩
          rcases u₂ with ⟨a₂, r₂, m₂⟩
          dsimp only at ha hp hr1 hr2 ⊢
          subst ha
          have he3eq : e3 a₁ ⟨r₁, hr1⟩ = e3 a₁ ⟨r₂, hr2⟩ := eq_of_heq hp
          have hr : r₁ = r₂ := congrArg Subtype.val ((e3 a₁).injective he3eq)
          exact AuxLeft.ext rfl hr
  have hsat : IsSaturated inst M := by
    refine ⟨hM_match, ?_, ?_⟩
    · intro u
      by_cases hmr : u.round ∈ sol.matchedRounds u.agent
      · obtain ⟨j, hj⟩ := (sol.mem_matchedRounds_iff).1 hmr
        exact ⟨AuxRight.type1 j u.round, mem_union_left _ ((hmem1 _).2 ⟨j, hj, rfl⟩)⟩
      · by_cases hr3 : u.round ∈ R3 u.agent
        · exact ⟨AuxRight.type3 u.agent (e3 u.agent ⟨u.round, hr3⟩),
            mem_union_right _ (mem_union_right _ ((hmem3 _).2 ⟨hr3, rfl⟩))⟩
        · have hr2 : u.round ∈ R2 u.agent := by
            rw [hR2eq u.agent]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨u.mem, hmr⟩, hr3⟩
          let idx : Fin (inst.req u.agent) :=
            ⟨(e2 u.agent ⟨u.round, hr2⟩).1, (Finset.mem_Ico.1 (e2 u.agent ⟨u.round, hr2⟩).2).2⟩
          exact ⟨AuxRight.type2 u.agent idx,
            mem_union_right _ (mem_union_left _
              ((hmem2 (u, AuxRight.type2 u.agent idx)).2 ⟨hr2, rfl⟩))⟩
    · intro i p
      let r := (e3 i).symm p
      have hrK : r.1 ∈ inst.permRounds i := (Finset.mem_sdiff.1 (hR3sub i r.2)).1
      refine ⟨⟨i, r.1, hrK⟩, mem_union_right _ (mem_union_right _ ((hmem3 _).2 ⟨r.2, ?_⟩))⟩
      simp [r]
  have hwt1 : ∑ e ∈ edges1, auxWeight inst μ e = ∑ i : Fin inst.n, (sol.assignedCount i : ℝ) := by
    have h1 : ∀ e ∈ edges1, auxWeight inst μ e = 1 := fun e he => by
      obtain ⟨_, _, hv⟩ := (hmem1 e).1 he; change auxWeight inst μ (e.1, e.2) = 1; rw [hv]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard1 : edges1.card = sol.totalAssigned := by
      rw [← sol.sum_card_round_eq_totalAssigned, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.card_image_of_injOn, Finset.card_attach]
        intro ⟨⟨i₁, j₁⟩, _⟩ _ ⟨⟨i₂, j₂⟩, _⟩ _ heq
        apply Subtype.ext
        have hu := (Prod.mk.inj heq).1
        have hv := (Prod.mk.inj heq).2
        injection hv with hj _
        exact Prod.ext (congrArg AuxLeft.agent hu) hj
      · intro h₁ _ h₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨_, _, rfl⟩ := mem_image.1 he1
        obtain ⟨_, _, heq⟩ := mem_image.1 he2
        exact hne (congrArg AuxLeft.round (Prod.mk.inj heq).1).symm
    rw [hcard1, KRoundMatching.totalAssigned_eq_sum, Nat.cast_sum]
  have hwt2 : ∑ e ∈ edges2, auxWeight inst μ e =
      ∑ i : Fin inst.n, ∑ p ∈ Finset.Ico (sol.assignedCount i) (inst.req i),
        (1 - incrementalBenefit (μ i) (p + 1)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image]
      · change ∑ r ∈ (R2 i).attach,
            auxWeight inst μ (_, AuxRight.type2 i ⟨(e2 i r).1, _⟩) = _
        simp only [auxWeight_type2]
        rw [← Finset.sum_coe_sort (Finset.Ico (sol.assignedCount i) (inst.req i))]
        exact Fintype.sum_equiv (e2 i) _ _ fun _ => rfl
      · intro r₁ _ r₂ _ heq
        exact Subtype.ext (congrArg AuxLeft.round (Prod.mk.inj heq).1)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨_, _, rfl⟩ := mem_image.1 he1
      obtain ⟨_, _, heq⟩ := mem_image.1 he2
      exact hne (congrArg AuxLeft.agent (Prod.mk.inj heq).1).symm
  have hwt3 : ∑ e ∈ edges3, auxWeight inst μ e =
      ∑ i : Fin inst.n,
        ((inst.k : ℝ) + 1) * (((inst.permRounds i).card - inst.req i : ℕ) : ℝ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image]
      · simp only [auxWeight_type3, Finset.sum_const, Finset.card_attach, hR3card i, nsmul_eq_mul,
          mul_comm]
      · intro r₁ _ r₂ _ heq
        exact Subtype.ext (congrArg AuxLeft.round (Prod.mk.inj heq).1)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨_, _, rfl⟩ := mem_image.1 he1
      obtain ⟨_, _, heq⟩ := mem_image.1 he2
      exact hne (congrArg AuxLeft.agent (Prod.mk.inj heq).1).symm
  refine ⟨M, hsat, ?_⟩
  simp only [auxMatchingWeight, matchingCost, M,
    Finset.sum_union (Finset.disjoint_union_right.2 ⟨hdisj12, hdisj13⟩),
    Finset.sum_union hdisj23, hwt1, hwt2, hwt3, totalBenefit_eq_sum, lambdaOffset]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hid := sum_type1_type2_identity (hB' i) (h0 i)
  linarith

/-! ### Lemmas 4.4 & 4.6 and Theorem 4.1 (`main.tex:1015-1159`) -/

/-- **Lemma 4.4 (`lem:matching-to-benefit`, `main.tex:1066-1118`)**: Given a maximum-weight
saturated matching `M` for `G'` with weight `W`, extracting type-1 edges yields a bounded
`k`-round matching with benefit `W - λ` when every `μ_i` is valid. -/
theorem saturated_maxWeight_benefit_eq {inst : MRMInstance} {μ : BenefitFamily inst}
    (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i))
    {M : Finset (AuxLeft inst × AuxRight inst)} (hmax : IsMaxWeightSaturated inst μ M) :
    (extractMatching M hmax.isSaturated.isMatching).IsBounded ∧
      totalBenefit μ (extractMatching M hmax.isSaturated.isMatching) =
        auxMatchingWeight inst μ M - lambdaOffset inst μ := by
  obtain ⟨hB, hle⟩ := saturated_matching_extract_bounded_and_weight_le hvalid hmax.isSaturated
  obtain ⟨M', hsat', hwt'⟩ :=
    exists_saturated_matching_of_solution (fun i => (hvalid i).zero_eq) hB
  have hge : auxMatchingWeight inst μ M' ≤ auxMatchingWeight inst μ M :=
    hmax.le_of_isSaturated M' hsat'
  exact ⟨hB, by linarith⟩

/-- **Lemma 4.6 (`lem:opt-benefit-matching`, `main.tex:1137-1141, 2087-2109`)**: Under valid
benefit functions, there is an optimal `MaxTB-MRM` solution with benefit `Q*` if and only if
there is a maximum-weight saturated matching of `G'` with weight `Q* + λ`. -/
theorem optimal_benefit_iff_maxWeight_saturated {inst : MRMInstance} {μ : BenefitFamily inst}
    (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i)) (Q : ℝ) :
    (∃ sol : KRoundMatching inst, IsOptimalMaxTB μ sol ∧ totalBenefit μ sol = Q) ↔
      ∃ M : Finset (AuxLeft inst × AuxRight inst),
        IsMaxWeightSaturated inst μ M ∧ auxMatchingWeight inst μ M = Q + lambdaOffset inst μ := by
  constructor
  · rintro ⟨sol, hopt, rfl⟩
    obtain ⟨M, hsat, hwt⟩ :=
      exists_saturated_matching_of_solution (fun i => (hvalid i).zero_eq) hopt.bounded
    refine ⟨M, ⟨hsat, fun M' hsat' => ?_⟩, hwt⟩
    obtain ⟨hB', hle'⟩ := saturated_matching_extract_bounded_and_weight_le hvalid hsat'
    have := hopt.le_of_bounded _ hB'
    linarith
  · rintro ⟨M, hmax, hwt⟩
    obtain ⟨hB, heq⟩ := saturated_maxWeight_benefit_eq hvalid hmax
    refine ⟨extractMatching M hmax.isSaturated.isMatching, ⟨hB, fun sol' hB' => ?_⟩, by linarith⟩
    obtain ⟨M', hsat', hwt'⟩ :=
      exists_saturated_matching_of_solution (fun i => (hvalid i).zero_eq) hB'
    have := hmax.le_of_isSaturated M' hsat'
    linarith

/-- **Theorem 4.1 (`thm:alg-correctness`, `main.tex:1015-1019`)**: For any valid benefit family,
extracting the type-1 edges from **any** maximum-weight matching `M*` of `G'` (Step 3 of
`Alg-MaxTB-MRM`, Figure 2) produces an optimal solution to `MaxTB-MRM`. -/
theorem algMaxTBMRM_correct {inst : MRMInstance} {μ : BenefitFamily inst}
    (hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i))
    {M : Finset (AuxLeft inst × AuxRight inst)} (hmax : IsMaxWeightMatching inst μ M) :
    IsOptimalMaxTB μ (extractMatching M hmax.isMatching) := by
  obtain ⟨M', hsat', hmax', _, htype1⟩ :=
    exists_saturated_of_isMaxWeightMatching hvalid hmax
  have hext : extractMatching M hmax.isMatching = extractMatching M' hsat'.isMatching := by
    ext h ⟨i, j⟩
    rw [mem_extractMatching_round_iff, mem_extractMatching_round_iff]
    constructor
    · rintro ⟨hm, hmem⟩; exact ⟨hm, (htype1 ⟨i, h, hm⟩ j h).2 hmem⟩
    · rintro ⟨hm, hmem⟩; exact ⟨hm, (htype1 ⟨i, h, hm⟩ j h).1 hmem⟩
  rw [hext]
  have hmaxSat : IsMaxWeightSaturated inst μ M' :=
    ⟨hsat', fun M'' h'' => hmax'.le_of_isMatching M'' h''.isMatching⟩
  obtain ⟨hB, heq⟩ := saturated_maxWeight_benefit_eq hvalid hmaxSat
  refine ⟨hB, fun sol' hB' => ?_⟩
  obtain ⟨M'', hsat'', hwt''⟩ :=
    exists_saturated_matching_of_solution (fun i => (hvalid i).zero_eq) hB'
  have := hmaxSat.le_of_isSaturated M'' hsat''
  linarith

/-! ### Section 4.2: Maximizing Utilitarian Social Welfare (`main.tex:1178-1242`) -/

/-- Utilitarian benefit function `μ_i(ℓ) = ℓ` (`main.tex:1183-1184`). -/
def utilitarianBenefit (inst : MRMInstance) : BenefitFamily inst :=
  fun _ ℓ => (ℓ : ℝ)

/-- Value of `utilitarianBenefit`. -/
@[simp] theorem utilitarianBenefit_apply (inst : MRMInstance) (i : Fin inst.n) (ℓ : ℕ) :
    utilitarianBenefit inst i ℓ = (ℓ : ℝ) := by rfl

/-- The utilitarian benefit function `μ_i(ℓ) = ℓ` is valid (`main.tex:1185-1186`). -/
theorem isValidBenefit_utilitarian (inst : MRMInstance) (i : Fin inst.n) :
    IsValidBenefit (inst.req i) (utilitarianBenefit inst i) where
  zero_eq := by simp
  monotone := fun a b hab _ => by
    simp only [utilitarianBenefit_apply]
    exact_mod_cast hab
  diminishing := fun ℓ h2 _ => by
    rw [incrementalBenefit_eq, incrementalBenefit_eq]
    simp only [utilitarianBenefit_apply]
    have h1 : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ - 1 + 1 = ℓ)
    have h2' : ((ℓ - 1 - 1 : ℕ) : ℝ) + 2 = (ℓ : ℝ) := by
      exact_mod_cast (by omega : ℓ - 1 - 1 + 2 = ℓ)
    linarith
  inc_le_one := fun ℓ h1 _ => by
    rw [incrementalBenefit_eq]
    simp only [utilitarianBenefit_apply]
    have h : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ - 1 + 1 = ℓ)
    linarith

/-- Total utilitarian benefit equals the total number of assigned rounds. -/
theorem utilitarian_totalBenefit_eq {inst : MRMInstance} (M : KRoundMatching inst) :
    totalBenefit (utilitarianBenefit inst) M = (M.totalAssigned : ℝ) := by
  rw [totalBenefit_eq_sum _ M, KRoundMatching.totalAssigned_eq_sum M, Nat.cast_sum]
  simp only [utilitarianBenefit_apply]

/-- Exact characterization in the proof of Proposition `pro:mrm_solution` (`main.tex:1210-1236`):
an `MRM` instance has a solution satisfying all agents if and only if the optimal `MaxTB-MRM`
solution under `utilitarianBenefit` achieves total benefit `∑_i ρ_i`. -/
theorem utilitarian_opt_eq_sum_req_iff_mrm_solvable (inst : MRMInstance) :
    (∃ M : KRoundMatching inst, M.IsSatisfyingAll) ↔
      ∃ M : KRoundMatching inst,
        IsOptimalMaxTB (utilitarianBenefit inst) M ∧
        totalBenefit (utilitarianBenefit inst) M = ∑ i : Fin inst.n, (inst.req i : ℝ) := by
  rw [KRoundMatching.exists_satisfyingAll_iff_exists_bounded_eq]
  constructor
  · rintro ⟨M, hB, heq⟩
    refine ⟨M, ⟨hB, fun M' hB' => ?_⟩, ?_⟩
    · rw [totalBenefit_eq_sum, totalBenefit_eq_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [utilitarianBenefit_apply, heq i]
      exact_mod_cast (KRoundMatching.isBounded_iff M').1 hB' i
    · rw [totalBenefit_eq_sum]
      simp only [utilitarianBenefit_apply, heq]
  · rintro ⟨M, hopt, htot⟩
    refine ⟨M, hopt.bounded, fun i => ?_⟩
    rw [totalBenefit_eq_sum] at htot
    simp only [utilitarianBenefit_apply] at htot
    have hle : ∀ j ∈ (univ : Finset (Fin inst.n)),
        (M.assignedCount j : ℝ) ≤ (inst.req j : ℝ) := fun j _ => by
      exact_mod_cast (KRoundMatching.isBounded_iff M).1 hopt.bounded j
    have heq_real := (Finset.sum_eq_sum_iff_of_le hle).1 htot i (mem_univ i)
    exact_mod_cast heq_real

/-! ### Source Note #1: Counterexample to literal `λ` (`main.tex:1056`) -/

/-- Counterexample showing that the literal `λ` expression in `main.tex:1056` (with coefficient
`k` rather than `k + 1` on `|K_i| - ρ_i`) is inconsistent with the type-3 edge weights `k + 1` in
Figure 2 (`main.tex:996`): on a 1-agent, 1-resource, 2-round instance with `K_1 = {0, 1}`,
`ρ_1 = 1`, and `μ_1(ℓ) = ℓ`, a saturated maximum-weight matching `M` has weight `W = 4` while
`literalLambdaOffset = 2`, giving `W - λ_lit = 2`, yet no bounded solution has benefit `2`. -/
theorem literal_lambda_counterexample :
    ∃ (inst : MRMInstance) (μ : BenefitFamily inst) (M : Finset (AuxLeft inst × AuxRight inst)),
      (∀ i, IsValidBenefit (inst.req i) (μ i)) ∧
      IsMaxWeightSaturated inst μ M ∧
      auxMatchingWeight inst μ M - literalLambdaOffset inst μ = 2 ∧
      ∀ sol : KRoundMatching inst, sol.IsBounded → totalBenefit μ sol ≤ 1 := by
  let inst : MRMInstance := {
    n := 1
    m := 1
    k := 2
    compat := fun _ => true
    permRounds := fun _ => univ
    req := fun _ => 1
    req_le_card := fun _ => by decide
  }
  let μ : BenefitFamily inst := utilitarianBenefit inst
  have hvalid : ∀ i, IsValidBenefit (inst.req i) (μ i) := isValidBenefit_utilitarian inst
  let sol1 : KRoundMatching inst := {
    round := fun r => if r = 0 then {(0, 0)} else ∅
    isMatching := fun r => by
      split_ifs
      · refine ⟨by simp [inst], ?_, ?_⟩ <;> simp
      · exact ⟨by simp, by simp, by simp⟩
    mem_permRounds := fun r _ _ => by simp [inst]
  }
  have hsol1_cnt : sol1.assignedCount 0 = 1 := by
    have hmr : sol1.matchedRounds 0 = {0} := by
      ext r
      rw [KRoundMatching.mem_matchedRounds_iff]
      fin_cases r <;> simp [sol1]
    rw [KRoundMatching.assignedCount_eq_card, hmr]
    simp
  have hsol1_B : sol1.IsBounded := (KRoundMatching.isBounded_iff sol1).2 fun i => by
    fin_cases i; simp [hsol1_cnt, inst]
  have hsol1_opt : IsOptimalMaxTB μ sol1 := by
    refine ⟨hsol1_B, fun sol' hB' => ?_⟩
    have h0 : sol'.assignedCount 0 ≤ 1 := (KRoundMatching.isBounded_iff sol').1 hB' 0
    rw [totalBenefit_eq_sum, totalBenefit_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [μ, utilitarianBenefit_apply, hsol1_cnt]
    exact_mod_cast h0
  obtain ⟨M, hmax, hwt⟩ :=
    (optimal_benefit_iff_maxWeight_saturated hvalid (totalBenefit μ sol1)).1 ⟨sol1, hsol1_opt, rfl⟩
  refine ⟨inst, μ, M, hvalid, hmax, ?_, ?_⟩
  · have htot : totalBenefit μ sol1 = 1 := by
      rw [totalBenefit_eq_sum, Fin.sum_univ_one]
      simp [μ, hsol1_cnt]
    have hlam : lambdaOffset inst μ = 3 := by
      simp only [lambdaOffset, Fin.sum_univ_one, inst, μ, Finset.card_univ, Fintype.card_fin,
        Finset.sum_range_one, incrementalBenefit_eq, utilitarianBenefit_apply]
      norm_num
    have hlit : literalLambdaOffset inst μ = 2 := by
      simp only [literalLambdaOffset, Fin.sum_univ_one, inst, μ, Finset.card_univ, Fintype.card_fin,
        Finset.sum_range_one, incrementalBenefit_eq, utilitarianBenefit_apply]
      norm_num
    linarith
  · intro sol hB
    have h0 : sol.assignedCount 0 ≤ 1 := (KRoundMatching.isBounded_iff sol).1 hB 0
    rw [totalBenefit_eq_sum, Fin.sum_univ_one]
    simp only [μ, utilitarianBenefit_apply]
    exact_mod_cast h0

end Papers.arxiv_2211_17199
