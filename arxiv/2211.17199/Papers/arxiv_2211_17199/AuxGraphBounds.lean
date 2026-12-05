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

public import «Papers».arxiv_2211_17199.MaxTotalBenefit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Graph Size Bounds and Running-Time Analysis (Proposition 4.7)

Formalizes the exact vertex and edge counts of the auxiliary bipartite graph `G'(X', Y', E', w)`
from Figure 2 and audits Proposition 4.7 (`pro:time-algmaxtbmrm`, `main.tex:1164-1170, 2116-2154`)
of Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz, *"Resource Sharing Through Multi-Round
Matchings"* (`arXiv:2211.17199`).

## Main definitions

* `Papers.«arxiv-2211.17199».compatEdgeCount`: number of edges `|E|` in `G(X, Y, E)`.
* `Papers.«arxiv-2211.17199».auxEdgeCount`: number of edges `|E'|` in `G'(X', Y', E')`.

## Main results

* `Papers.«arxiv-2211.17199».card_auxVertices_le`: `|X'| + |Y'| ≤ 2kn + km ≤ 3kn + km`.
* `Papers.«arxiv-2211.17199».auxEdgeCount_eq` and `Papers.«arxiv-2211.17199».auxEdgeCount_le`:
  exact edge count `|E'| = ∑_i (|K_i|^2 + |K_i| deg_G(x_i))` and sharp upper bound
  `|E'| ≤ k|E| + k^2 n`.
* `Papers.«arxiv-2211.17199».literal_edge_bound_counterexample`: refutes `|E'| ≤ k|E| + 2kn`
  (`main.tex:2145`) on `n = 1, m = 0, k = 3, E = ∅`.
* `Papers.«arxiv-2211.17199».literal_runtime_bound_counterexample`: refutes the asymptotic
  `O(k^{3/2}(n + |E|)√(n + m))` bound (`main.tex:1166`) for constructing `G'`.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset

/-- Number of edges in the compatibility graph `G(X, Y, E)`. -/
def compatEdgeCount (inst : MRMInstance) : ℕ :=
  (univ.filter fun e : Fin inst.n × Fin inst.m => inst.compat e = true).card

/-- Number of edges in the auxiliary bipartite graph `G'(X', Y', E')`. -/
def auxEdgeCount (inst : MRMInstance) : ℕ :=
  (univ.filter fun e : AuxLeft inst × AuxRight inst => auxEdge inst e = true).card

/-- Exact cardinality of `X'`: `|X'| = ∑_i |K_i|`. -/
theorem card_auxLeft (inst : MRMInstance) :
    Fintype.card (AuxLeft inst) = ∑ i : Fin inst.n, (inst.permRounds i).card := by
  rw [Fintype.card_congr (auxLeftEquiv inst), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => Fintype.card_coe _

/-- Exact cardinality of `Y'`: `|Y'| = k * m + ∑_i |K_i|`. -/
theorem card_auxRight (inst : MRMInstance) :
    Fintype.card (AuxRight inst) =
      inst.m * inst.k + ∑ i : Fin inst.n, (inst.permRounds i).card := by
  rw [Fintype.card_congr (auxRightEquiv inst), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_sigma, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (inst.req_le_card i)

/-- Vertex bound in Proposition `pro:time-algmaxtbmrm` (`main.tex:2137`):
`|X'| + |Y'| ≤ 2kn + km` (hence `≤ 3kn + km`). -/
theorem card_auxVertices_le (inst : MRMInstance) :
    Fintype.card (AuxLeft inst) + Fintype.card (AuxRight inst) ≤
      2 * inst.k * inst.n + inst.k * inst.m := by
  rw [card_auxLeft, card_auxRight]
  have hsum : ∑ i : Fin inst.n, (inst.permRounds i).card ≤ inst.n * inst.k := by
    calc ∑ i : Fin inst.n, (inst.permRounds i).card
        ≤ ∑ _i : Fin inst.n, inst.k :=
          Finset.sum_le_sum fun i _ => by simpa using Finset.card_le_univ (inst.permRounds i)
      _ = inst.n * inst.k := by simp
  nlinarith

/-- Exact edge count of `G'` (`main.tex:989-996`): each agent `i` contributes `|K_i|^2` edges to
its type-2 and type-3 nodes plus `|K_i|` edges per compatible resource `y_j`. -/
theorem auxEdgeCount_eq (inst : MRMInstance) :
    auxEdgeCount inst =
      ∑ i : Fin inst.n,
        ((inst.permRounds i).card * (inst.permRounds i).card +
          (inst.permRounds i).card *
            (univ.filter fun j : Fin inst.m => inst.compat (i, j) = true).card) := by
  classical
  have hfib : auxEdgeCount inst =
      ∑ u : AuxLeft inst,
        (univ.filter fun v : AuxRight inst => auxEdge inst (u, v) = true).card := by
    simp only [auxEdgeCount]
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨u', v⟩ he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.2 ▸ he.1
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) hv
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨(u, v), by simp [hv], rfl⟩
  have hdeg : ∀ u : AuxLeft inst,
      (univ.filter fun v : AuxRight inst => auxEdge inst (u, v) = true).card =
        (inst.permRounds u.agent).card +
          (univ.filter fun j : Fin inst.m => inst.compat (u.agent, j) = true).card := by
    intro u
    let S := univ.filter fun v : AuxRight inst => auxEdge inst (u, v) = true
    let S1 := S.filter fun v => match v with | .type1 _ _ => true | _ => false
    let S2 := S.filter fun v => match v with | .type2 _ _ => true | _ => false
    let S3 := S.filter fun v => match v with | .type3 _ _ => true | _ => false
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp [S1, S2] at h1 h2
    have hd13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro v h1 h3; cases v <;> simp [S1, S3] at h1 h3
    have hd23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro v h2 h3; cases v <;> simp [S2, S3] at h2 h3
    have hS : S = S1 ∪ (S2 ∪ S3) := by ext v; cases v <;> simp [S1, S2, S3]
    have h1 :
        (univ.filter fun j : Fin inst.m => inst.compat (u.agent, j) = true).card = S1.card := by
      refine Finset.card_bij (fun j _ => AuxRight.type1 j u.round) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        simp [S1, S, auxEdge_iff_type1, hj]
      · intro j₁ _ j₂ _ heq; injection heq
      · intro v hv
        cases v with
        | type1 j h =>
          simp only [S1, S, mem_filter, mem_univ, true_and, auxEdge_iff_type1] at hv
          exact ⟨j, mem_filter.2 ⟨mem_univ j, hv.1.2⟩, by rw [hv.1.1]⟩
        | type2 _ _ => simp [S1] at hv
        | type3 _ _ => simp [S1] at hv
    have h2 : inst.req u.agent = S2.card := by
      rw [← Fintype.card_fin (inst.req u.agent), ← Finset.card_univ]
      refine Finset.card_bij (fun p _ => AuxRight.type2 u.agent p) ?_ ?_ ?_
      · intro p _; simp [S2, S, auxEdge_iff_type2]
      · intro p₁ _ p₂ _ heq; injection heq with _ hp
      · intro v hv
        cases v with
        | type1 _ _ => simp [S2] at hv
        | type3 _ _ => simp [S2] at hv
        | type2 i p =>
          simp only [S2, S, mem_filter, mem_univ, true_and, auxEdge_iff_type2] at hv
          have hi : i = u.agent := hv.1.symm
          subst hi
          exact ⟨p, mem_univ p, rfl⟩
    have h3 : (inst.permRounds u.agent).card - inst.req u.agent = S3.card := by
      rw [← Fintype.card_fin ((inst.permRounds u.agent).card - inst.req u.agent),
        ← Finset.card_univ]
      refine Finset.card_bij (fun p _ => AuxRight.type3 u.agent p) ?_ ?_ ?_
      · intro p _; simp [S3, S, auxEdge_iff_type3]
      · intro p₁ _ p₂ _ heq; injection heq with _ hp
      · intro v hv
        cases v with
        | type1 _ _ => simp [S3] at hv
        | type2 _ _ => simp [S3] at hv
        | type3 i p =>
          simp only [S3, S, mem_filter, mem_univ, true_and, auxEdge_iff_type3] at hv
          have hi : i = u.agent := hv.1.symm
          subst hi
          exact ⟨p, mem_univ p, rfl⟩
    have hScard : S.card = S1.card + S2.card + S3.card := by
      rw [hS, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hd12, hd13⟩),
        Finset.card_union_of_disjoint hd23]
      omega
    have hreq := inst.req_le_card u.agent
    change S.card = _
    omega
  rw [hfib]
  simp_rw [hdeg]
  rw [← Finset.sum_fiberwise_of_maps_to (g := AuxLeft.agent) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ u ∈ univ.filter (fun u : AuxLeft inst => u.agent = i),
      (inst.permRounds u.agent).card +
        (univ.filter fun j : Fin inst.m => inst.compat (u.agent, j) = true).card =
      (inst.permRounds i).card +
        (univ.filter fun j : Fin inst.m => inst.compat (i, j) = true).card := by
    intro u hu
    rw [(mem_filter.1 hu).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_auxLeft_agent, smul_eq_mul, mul_add]

/-- Sharp upper bound on `|E'|`: `|E'| ≤ k * |E| + k^2 * n`. -/
theorem auxEdgeCount_le (inst : MRMInstance) :
    auxEdgeCount inst ≤ inst.k * compatEdgeCount inst + inst.k * inst.k * inst.n := by
  classical
  rw [auxEdgeCount_eq]
  have hcompat : compatEdgeCount inst =
      ∑ i : Fin inst.n, (univ.filter fun j : Fin inst.m => inst.compat (i, j) = true).card := by
    simp only [compatEdgeCount]
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨i', j⟩ he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.2 ▸ he.1
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hj
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) hj
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact ⟨(i, j), by simp [hj], rfl⟩
  rw [hcompat, Finset.mul_sum]
  have hkn : inst.k * inst.k * inst.n = ∑ _i : Fin inst.n, inst.k * inst.k := by
    simp [mul_comm]
  rw [hkn, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hKi : (inst.permRounds i).card ≤ inst.k := by
    simpa using Finset.card_le_univ (inst.permRounds i)
  nlinarith

/-- Counterexample to the intermediate edge bound `|E'| ≤ k|E| + 2kn` in the proof of
Proposition `pro:time-algmaxtbmrm` (`main.tex:2145`): for `n = 1, m = 0, k = 3, K_1 = {0,1,2}`,
`E = ∅`, the auxiliary graph `G'` has `|E'| = 9 > 6 = k|E| + 2kn`. -/
theorem literal_edge_bound_counterexample :
    ∃ inst : MRMInstance,
      inst.n = 1 ∧ inst.m = 0 ∧ inst.k = 3 ∧ compatEdgeCount inst = 0 ∧
      auxEdgeCount inst = 9 ∧
      inst.k * compatEdgeCount inst + 2 * inst.k * inst.n < auxEdgeCount inst := by
  let inst : MRMInstance := {
    n := 1
    m := 0
    k := 3
    compat := fun _ => false
    permRounds := fun _ => univ
    req := fun _ => 1
    req_le_card := fun _ => by decide
  }
  have hc : compatEdgeCount inst = 0 := by simp [compatEdgeCount, inst]
  have he : auxEdgeCount inst = 9 := by
    rw [auxEdgeCount_eq]
    simp [inst]
  refine ⟨inst, rfl, rfl, rfl, hc, he, ?_⟩
  rw [hc, he]
  decide

/-- Asymptotic counterexample to the literal running-time bound
`O(k^{3/2}(n + |E|)√(n + m))` claimed in Proposition `pro:time-algmaxtbmrm` (`main.tex:1164-1170`):
for every `k ≥ 1`, there is a 1-agent, 0-resource, 0-edge instance whose auxiliary graph `G'`
constructed in Step 1 of `Alg-MaxTB-MRM` has `|E'| = k^2` edges, which cannot be bounded by
`C * k^{3/2} * (n + |E|) * √(n + m) = C * k^{3/2}` for any constant `C : ℝ`. -/
theorem literal_runtime_bound_counterexample :
    (∀ k : ℕ, 1 ≤ k → ∃ inst : MRMInstance,
        inst.n = 1 ∧ inst.m = 0 ∧ inst.k = k ∧ compatEdgeCount inst = 0 ∧
        auxEdgeCount inst = k * k) ∧
    ¬ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        ((k * k : ℕ) : ℝ) ≤
          C * ((k : ℝ) ^ ((3 : ℝ) / 2)) * ((1 + 0 : ℕ) : ℝ) * Real.sqrt ((1 + 0 : ℕ) : ℝ) := by
  constructor
  · intro k _
    let inst : MRMInstance := {
      n := 1
      m := 0
      k := k
      compat := fun _ => false
      permRounds := fun _ => univ
      req := fun _ => 0
      req_le_card := fun _ => Nat.zero_le _
    }
    refine ⟨inst, rfl, rfl, rfl, by simp [compatEdgeCount, inst], ?_⟩
    rw [auxEdgeCount_eq]
    simp [inst]
  · rintro ⟨C, hC⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    let k : ℕ := (m + 1) * (m + 1)
    have hk1 : 1 ≤ k := by dsimp only [k]; nlinarith
    have hbound := hC k hk1
    simp only [Nat.cast_mul, Nat.add_zero, Nat.cast_one, mul_one, Real.sqrt_one] at hbound
    have hpow : ((k : ℝ) ^ ((3 : ℝ) / 2)) = ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have hk_cast : (k : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by simp [k, pow_two]
      rw [hk_cast, ← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hkk : (k : ℝ) * (k : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 4 := by
      have hk_cast : (k : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by simp [k, pow_two]
      rw [hk_cast]; ring
    rw [hpow, hkk] at hbound
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 3 := by positivity
    have hCm : ((m + 1 : ℕ) : ℝ) ≤ C := by
      have : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ C * ((m + 1 : ℕ) : ℝ) ^ 3 := by
        linarith [show ((m + 1 : ℕ) : ℝ) ^ 4 =
          ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right this hmpos
    push_cast at hCm
    linarith

end Papers.arxiv_2211_17199
