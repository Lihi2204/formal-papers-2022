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
public import «Papers».arxiv_2211_17199.MRMPolyTime
public import «Papers».arxiv_2211_17199.CubicVertexCover
public import «Papers».arxiv_2211_17199.MaxSAMRMNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of `MaxSA-MRM` (Section 5 / Theorem `thm:max_sat_agents_npc`)

Formalizes the supplement hardness proof (`main.tex:2341-2495`) of Theorem
`thm:max_sat_agents_npc` (`main.tex:1335-1337`) in Trabelsi, Adiga, Kraus, Ravi, and Rosenkrantz
(*Resource Sharing Through Multi-Round Matchings*):

1. **Claim 1** (`claim1_modify_all_simple_satisfied`): any `3`-round matching of the reduced
   instance `mvccToRawMRM G` can be modified without decreasing the number of satisfied agents so
   that every simple agent is satisfied.
2. **Theorem `thm:max_sat_agents_npc`** (`MaxSAMRM3Lang_npComplete`, `MaxSAMRMLang_npComplete`):
   `MaxSA-MRM` is NP-complete even when the number of rounds is fixed at `k = 3`, proved by a
   polynomial-time reduction `mvccToMaxSAMRM3` from `MVCCubic`.

## Main definitions

- `canonEdges`, `mvccToRawMRM`, `maxSA3NoInstance`, `mvccToMaxSAMRM3`.

## Main results

- `claim1_modify_all_simple_satisfied`: Claim 1 (`main.tex:2450-2469`).
- `mvccToMaxSAMRM3_mem_iff`, `computableInPolyTime_mvccToMaxSAMRM3`.
- `polyTimeReducible_MVCCubic_MaxSAMRM3`, `MaxSAMRM3Lang_npHard`, `MaxSAMRM3Lang_npComplete`,
  `MaxSAMRMLang_npHard`, `MaxSAMRMLang_npComplete`.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

attribute [local fun_prop] encRawMRMInstance_numResources_polyTime
  encRawMRMInstance_numRounds_polyTime encRawMRMInstance_edges_polyTime
  encRawMRMInstance_agents_polyTime encRawMRMInstance_mk_polyTime

/-! ### Reduction `MVCCubic ≤_p MaxSAMRM3Lang` (`main.tex:2366-2495`) -/

/-- Canonical list of undirected edges `(a, b)` (`a < b`) of `G` indexed in `G.distinctVertices`. -/
@[expose] def canonEdges (G : Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun a =>
    ((List.range G.distinctVertices.length).filter fun b =>
        decide (a < b) &&
          G.adjBool (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)).map fun b =>
      (a, b)

/-- `3`-round `RawMRMInstance` constructed from a cubic graph `G` (`main.tex:2370-2399`). -/
@[expose] def mvccToRawMRM (G : Graph) : RawMRMInstance :=
  let n := G.distinctVertices.length
  let E := canonEdges G
  let m := E.length
  { numResources := m
    numRounds := 3
    edges := E.zipIdx.flatMap fun p =>
      [(p.1.1, p.2), (p.1.2, p.2), (n + 2 * p.2, p.2), (n + 2 * p.2 + 1, p.2)]
    agents := List.replicate n ([0, 1, 2], 3) ++ List.replicate (2 * m) ([0, 1, 2], 1) }

/-- Fixed `3`-round NO instance of `MaxSAMRM3Lang` (zero agents, target `Q = 1`). -/
def maxSA3NoInstance : RawMRMInstance × ℕ :=
  (⟨0, 3, [], []⟩, 1)

/-- Polynomial-time reduction from `MVCCubic` to `MaxSAMRM3Lang` (`main.tex:2366-2403`). -/
@[expose] def mvccToMaxSAMRM3 (x : VertexCoverInstance) : RawMRMInstance × ℕ :=
  let G := x.graph
  let n := G.distinctVertices.length
  let m := (canonEdges G).length
  let h := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  if isCubicBool G && decide (h = x.k) then
    (mvccToRawMRM G, 2 * m + n - h)
  else
    maxSA3NoInstance

private theorem maxSA3NoInstance_not_mem : maxSA3NoInstance ∉ MaxSAMRM3Lang := by
  intro h
  rw [maxSA3NoInstance, mem_MaxSAMRM3Lang_iff, mem_MaxSAMRMLang_iff] at h
  rcases h with ⟨⟨_, M, hQ⟩, _⟩
  have h0 : M.satCount = 0 := by
    rw [KRoundMatching.satCount_eq_card]
    exact Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun i _ => Fin.elim0 i)
  omega

private theorem mem_canonEdges_iff (G : Graph) (a b : ℕ) :
    (a, b) ∈ canonEdges G ↔
      a < G.distinctVertices.length ∧ b < G.distinctVertices.length ∧ a < b ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0) := by
  simp only [canonEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb', hab, hadj⟩, rfl, rfl⟩; exact ⟨ha', hb', hab, hadj⟩
  · rintro ⟨ha, hb, hab, hadj⟩; exact ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩

private theorem nodup_canonEdges (G : Graph) : (canonEdges G).Nodup := by
  unfold canonEdges
  refine List.nodup_flatMap.2
    ⟨fun a _ => ((List.nodup_range).filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a₁ a₂ _ _ hne p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, heq⟩ := hp₂
  exact hne (Prod.mk.inj heq).1.symm

private theorem mvccToRawMRM_isWellFormed (G : Graph) : (mvccToRawMRM G).IsWellFormed := by
  rw [← RawMRMInstance.isWellFormedBool_eq_true_iff]
  unfold RawMRMInstance.isWellFormedBool
  simp only [mvccToRawMRM, List.all_append, List.all_replicate, Bool.and_eq_true]
  constructor
  · split_ifs
    · rfl
    · exact (by decide : decide (3 ≤ RawMRMInstance.validRoundCount 3 [0, 1, 2]) = true)
  · split_ifs
    · rfl
    · exact (by decide : decide (1 ≤ RawMRMInstance.validRoundCount 3 [0, 1, 2]) = true)

private theorem mvccToRawMRM_permRounds_univ (G : Graph)
    (i : Fin (mvccToRawMRM G).toMRMInstance.n) (r : Fin (mvccToRawMRM G).toMRMInstance.k) :
    r ∈ (mvccToRawMRM G).toMRMInstance.permRounds i := by
  have hi : i.val < (mvccToRawMRM G).agents.length := i.isLt
  have h1 : ((mvccToRawMRM G).agents[i.val]'hi).1 = [0, 1, 2] := by
    have hmem : (mvccToRawMRM G).agents[i.val]'hi ∈ (mvccToRawMRM G).agents := List.getElem_mem hi
    have hmem' : (mvccToRawMRM G).agents[i.val]'hi ∈
        List.replicate G.distinctVertices.length ([0, 1, 2], 3) ++
        List.replicate (2 * (canonEdges G).length) ([0, 1, 2], 1) := hmem
    simp only [List.mem_append, List.mem_replicate] at hmem'
    rcases hmem' with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> rw [hEq]
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  change r.val ∈ ((mvccToRawMRM G).agents[i.val]'hi).1
  rw [h1]
  have hr : r.val < 3 := r.isLt
  interval_cases h : r.val <;> decide

private theorem mvccToRawMRM_req_special (G : Graph)
    (i : Fin (mvccToRawMRM G).toMRMInstance.n) (hi : i.val < G.distinctVertices.length) :
    (mvccToRawMRM G).toMRMInstance.req i = 3 := by
  rw [RawMRMInstance.toMRMInstance_req_of_isWellFormed (mvccToRawMRM_isWellFormed G) i]
  have hiLt : i.val < (mvccToRawMRM G).agents.length := i.isLt
  change ((mvccToRawMRM G).agents[i.val]'hiLt).2 = 3
  have heq : (mvccToRawMRM G).agents[i.val]'hiLt = ([0, 1, 2], 3) := by
    simp only [mvccToRawMRM]
    rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
  rw [heq]

private theorem mvccToRawMRM_req_simple (G : Graph)
    (i : Fin (mvccToRawMRM G).toMRMInstance.n) (hi : G.distinctVertices.length ≤ i.val) :
    (mvccToRawMRM G).toMRMInstance.req i = 1 := by
  rw [RawMRMInstance.toMRMInstance_req_of_isWellFormed (mvccToRawMRM_isWellFormed G) i]
  have hiLt : i.val < (mvccToRawMRM G).agents.length := i.isLt
  change ((mvccToRawMRM G).agents[i.val]'hiLt).2 = 1
  have heq : (mvccToRawMRM G).agents[i.val]'hiLt = ([0, 1, 2], 1) := by
    simp only [mvccToRawMRM]
    rw [List.getElem_append_right (by simp [hi]), List.getElem_replicate]
  rw [heq]

private theorem mvccToRawMRM_compat_iff (G : Graph)
    (i : Fin (mvccToRawMRM G).toMRMInstance.n) (j : Fin (mvccToRawMRM G).toMRMInstance.m) :
    (mvccToRawMRM G).toMRMInstance.compat (i, j) = true ↔
      i.val = ((canonEdges G)[j.val]'j.isLt).1 ∨
      i.val = ((canonEdges G)[j.val]'j.isLt).2 ∨
      i.val = G.distinctVertices.length + 2 * j.val ∨
      i.val = G.distinctVertices.length + 2 * j.val + 1 := by
  simp only [RawMRMInstance.toMRMInstance, mvccToRawMRM, decide_eq_true_eq, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e, j'⟩, hzip, h⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hzip
    have hidx' : idx < (canonEdges G).length := by
      simpa only [List.length_zipIdx] using hidx
    have hpair : ((canonEdges G)[idx]'hidx', 0 + idx) = (e, j') := by
      simpa only [List.getElem_zipIdx] using hget
    obtain ⟨he_eq, hj_eq⟩ := Prod.mk.inj hpair
    simp only [Nat.zero_add] at hj_eq
    subst hj_eq; subst he_eq
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
  · intro h
    have hj : j.val < (canonEdges G).length := j.isLt
    refine ⟨((canonEdges G)[j.val]'hj, j.val), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      exact ⟨j.val, by rw [List.length_zipIdx]; exact hj, by simp⟩
    · rcases h with h | h | h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))

private theorem mvccToRawMRM_simple_unique_resource (G : Graph)
    {i : Fin (mvccToRawMRM G).toMRMInstance.n} {j : Fin (mvccToRawMRM G).toMRMInstance.m}
    (hsimple : G.distinctVertices.length ≤ i.val)
    (hcomp : (mvccToRawMRM G).toMRMInstance.compat (i, j) = true) :
    i.val = G.distinctVertices.length + 2 * j.val ∨
    i.val = G.distinctVertices.length + 2 * j.val + 1 := by
  have hj : j.val < (canonEdges G).length := j.isLt
  have he := (mem_canonEdges_iff G ((canonEdges G)[j.val]'hj).1 ((canonEdges G)[j.val]'hj).2).1
    (List.getElem_mem hj)
  have h1 := he.1; have h2 := he.2.1
  rcases (mvccToRawMRM_compat_iff G i j).1 hcomp with h | h | h | h
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr h

/-! ### Claim 1 (`main.tex:2450-2469`) -/

/-- Replacement helper: in round `r₀`, replace any existing match on resource `j` by `(s, j)`. -/
private def replaceResourceInRound (G : Graph)
    (M : KRoundMatching (mvccToRawMRM G).toMRMInstance)
    (r₀ : Fin (mvccToRawMRM G).toMRMInstance.k)
    (s : Fin (mvccToRawMRM G).toMRMInstance.n)
    (j : Fin (mvccToRawMRM G).toMRMInstance.m)
    (hs_free : ∀ j', (s, j') ∉ M.round r₀)
    (hcomp : (mvccToRawMRM G).toMRMInstance.compat (s, j) = true) :
    KRoundMatching (mvccToRawMRM G).toMRMInstance where
  round := fun r =>
    if r = r₀ then insert (s, j) ((M.round r₀).filter fun e => e.2 ≠ j) else M.round r
  isMatching := fun r => by
    split_ifs with hr
    · subst hr
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he'
        · exact hcomp
        · exact (M.isMatching r).1 e (Finset.mem_filter.1 he').1
      · intro i j₁ j₂ h₁ h₂
        rcases Finset.mem_insert.1 h₁ with h1 | h1 <;> rcases Finset.mem_insert.1 h₂ with h2 | h2
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
          exact absurd (Finset.mem_filter.1 h2).1 (hs_free j₂)
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h2
          exact absurd (Finset.mem_filter.1 h1).1 (hs_free j₁)
        · exact (M.isMatching r).2.1 i j₁ j₂ (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1
      · intro i₁ i₂ j' h₁ h₂
        rcases Finset.mem_insert.1 h₁ with h1 | h1 <;> rcases Finset.mem_insert.1 h₂ with h2 | h2
        · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
        · obtain ⟨_, rfl⟩ := Prod.mk.inj h1
          exact absurd rfl (Finset.mem_filter.1 h2).2
        · obtain ⟨_, rfl⟩ := Prod.mk.inj h2
          exact absurd rfl (Finset.mem_filter.1 h1).2
        · exact (M.isMatching r).2.2 i₁ i₂ j' (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1
    · exact M.isMatching r
  mem_permRounds := fun r e _ => mvccToRawMRM_permRounds_univ G e.1 r

/-- **Claim 1 (`main.tex:2450-2469`)**: Any `3`-round matching of `mvccToRawMRM G` can be modified
without decreasing the number of satisfied agents so that every simple agent is satisfied. -/
theorem claim1_modify_all_simple_satisfied (G : Graph)
    (M : KRoundMatching (mvccToRawMRM G).toMRMInstance) :
    ∃ M' : KRoundMatching (mvccToRawMRM G).toMRMInstance,
      M.satCount ≤ M'.satCount ∧
      ∀ i : Fin (mvccToRawMRM G).toMRMInstance.n,
        G.distinctVertices.length ≤ i.val → M'.IsSatisfied i := by
  classical
  let inst := (mvccToRawMRM G).toMRMInstance
  set n := G.distinctVertices.length
  set m := (canonEdges G).length
  let unsatSimple : KRoundMatching inst → Finset (Fin inst.n) := fun M₀ =>
    univ.filter fun i => n ≤ i.val ∧ ¬ M₀.IsSatisfied i
  suffices hInd : ∀ c : ℕ, ∀ M₀ : KRoundMatching inst, (unsatSimple M₀).card = c →
      ∃ M' : KRoundMatching inst, M₀.satCount ≤ M'.satCount ∧ (unsatSimple M').card = 0 by
    obtain ⟨M', hle, h0⟩ := hInd (unsatSimple M).card M rfl
    refine ⟨M', hle, fun i hi => ?_⟩
    by_contra hns
    have hpos : 0 < (unsatSimple M').card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hns⟩⟩
    omega
  intro c
  induction c with
  | zero => intro M₀ h0; exact ⟨M₀, le_rfl, h0⟩
  | succ c ih =>
    intro M₀ hcard
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < (unsatSimple M₀).card)
    have hs' := Finset.mem_filter.1 hs
    have hs_ge : n ≤ s.val := hs'.2.1
    have hs_unsat : ¬ M₀.IsSatisfied s := hs'.2.2
    have hs_req : inst.req s = 1 := mvccToRawMRM_req_simple G s hs_ge
    have hs_zero : M₀.assignedCount s = 0 := by
      have : ¬ 1 ≤ M₀.assignedCount s := by
        rwa [KRoundMatching.isSatisfied_iff, hs_req] at hs_unsat
      omega
    have hs_free : ∀ r j', (s, j') ∉ M₀.round r := by
      intro r j' hmem
      have : 0 < M₀.assignedCount s := by
        rw [KRoundMatching.assignedCount_eq_card]
        exact Finset.card_pos.2 ⟨r, (KRoundMatching.mem_matchedRounds_iff M₀).2 ⟨j', hmem⟩⟩
      omega
    have hs_lt : s.val < n + 2 * m := by
      have := s.isLt
      simpa only [inst, RawMRMInstance.toMRMInstance, mvccToRawMRM, List.length_append,
        List.length_replicate] using this
    let j : Fin inst.m := ⟨(s.val - n) / 2, by change (s.val - n) / 2 < m; omega⟩
    have hs_comp : inst.compat (s, j) = true := by
      rw [mvccToRawMRM_compat_iff]
      by_cases hpar : (s.val - n) % 2 = 0
      · exact Or.inr (Or.inr (Or.inl (by dsimp only [j]; omega)))
      · exact Or.inr (Or.inr (Or.inr (by dsimp only [j]; omega)))
    -- Partner simple agent `s'` sharing resource `j`.
    let s'val : ℕ := if (s.val - n) % 2 = 0 then n + 2 * j.val + 1 else n + 2 * j.val
    have hs'_lt : s'val < inst.n := by
      change s'val < (mvccToRawMRM G).agents.length
      simp only [mvccToRawMRM, List.length_append, List.length_replicate, s'val, j]
      split_ifs <;> omega
    let s' : Fin inst.n := ⟨s'val, hs'_lt⟩
    have hs'_ne : s' ≠ s := by
      intro h; have := congrArg Fin.val h
      dsimp only [s', s'val, j] at this; split_ifs at this <;> omega
    have hs'_ge : n ≤ s'.val := by dsimp only [s', s'val]; split_ifs <;> omega
    have hs'_req : inst.req s' = 1 := mvccToRawMRM_req_simple G s' hs'_ge
    have hstep_other : ∀ r₀ (i : Fin inst.n),
        (∀ a, (a, j) ∈ M₀.round r₀ → i ≠ a) → i ≠ s →
        (replaceResourceInRound G M₀ r₀ s j (hs_free r₀) hs_comp).assignedCount i =
          M₀.assignedCount i := by
      intro r₀ i hnot_a hne_s
      rw [KRoundMatching.assignedCount_eq_card, KRoundMatching.assignedCount_eq_card]
      congr 1; ext r
      simp only [KRoundMatching.mem_matchedRounds_iff, replaceResourceInRound]
      split_ifs with hr
      · subst hr
        constructor
        · rintro ⟨j', hj'⟩
          rcases Finset.mem_insert.1 hj' with h1 | h2
          · exact absurd (Prod.mk.inj h1).1 hne_s
          · exact ⟨j', (Finset.mem_filter.1 h2).1⟩
        · rintro ⟨j', hj'⟩
          refine ⟨j', Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hj', ?_⟩)⟩
          intro hjj; subst hjj; exact hnot_a i hj' rfl
      · rfl
    have hstep_s : ∀ r₀,
        (replaceResourceInRound G M₀ r₀ s j (hs_free r₀) hs_comp).IsSatisfied s := by
      intro r₀
      rw [KRoundMatching.isSatisfied_iff, hs_req, KRoundMatching.assignedCount_eq_card]
      refine Finset.card_pos.2 ⟨r₀, (KRoundMatching.mem_matchedRounds_iff _).2 ⟨j, ?_⟩⟩
      simp [replaceResourceInRound]
    -- Case A: some round `r₀` has resource `j` unmatched.
    by_cases hfreeJ : ∃ r₀ : Fin inst.k, ∀ a, (a, j) ∉ M₀.round r₀
    · obtain ⟨r₀, hr₀⟩ := hfreeJ
      let M₁ := replaceResourceInRound G M₀ r₀ s j (hs_free r₀) hs_comp
      have hsat_eq : ∀ i, i ≠ s → (M₁.IsSatisfied i ↔ M₀.IsSatisfied i) := fun i hi => by
        rw [KRoundMatching.isSatisfied_iff, KRoundMatching.isSatisfied_iff,
          hstep_other r₀ i (fun a ha => absurd ha (hr₀ a)) hi]
      have hsat_le : M₀.satCount ≤ M₁.satCount := by
        rw [KRoundMatching.satCount_eq_card, KRoundMatching.satCount_eq_card]
        refine Finset.card_le_card fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases his : i = s
        · subst his; exact hstep_s r₀
        · exact (hsat_eq i his).2 hi'
      have hunsat : unsatSimple M₁ = (unsatSimple M₀).erase s := by
        ext i
        simp only [unsatSimple, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases his : i = s
        · subst his; simp [M₁, hstep_s r₀]
        · simp [his, hsat_eq i his]
      have hcard1 : (unsatSimple M₁).card = c := by
        rw [hunsat, Finset.card_erase_of_mem hs, hcard]; omega
      obtain ⟨M', hle', h0'⟩ := ih M₁ hcard1
      exact ⟨M', hsat_le.trans hle', h0'⟩
    · -- Case B: resource `j` is matched in all 3 rounds.
      push Not at hfreeJ
      -- Subcase B1: partner simple agent `s'` is matched to `j` in at least 2 rounds.
      by_cases hs'2 : ∃ r₁ r₂ : Fin inst.k, r₁ ≠ r₂ ∧ (s', j) ∈ M₀.round r₁ ∧ (s', j) ∈ M₀.round r₂
      · obtain ⟨r₁, r₂, hne12, hm1, hm2⟩ := hs'2
        let M₁ := replaceResourceInRound G M₀ r₁ s j (hs_free r₁) hs_comp
        have hs'_sat : M₁.IsSatisfied s' := by
          rw [KRoundMatching.isSatisfied_iff, hs'_req, KRoundMatching.assignedCount_eq_card]
          refine Finset.card_pos.2 ⟨r₂, (KRoundMatching.mem_matchedRounds_iff M₁).2 ⟨j, ?_⟩⟩
          simp [M₁, replaceResourceInRound, hne12.symm, hm2]
        have hsat_eq : ∀ i, i ≠ s → i ≠ s' → (M₁.IsSatisfied i ↔ M₀.IsSatisfied i) :=
          fun i his his' => by
            have hna : ∀ a, (a, j) ∈ M₀.round r₁ → i ≠ a := fun a ha => by
              have : a = s' := (M₀.isMatching r₁).2.2 a s' j ha hm1
              subst this; exact his'
            rw [KRoundMatching.isSatisfied_iff, KRoundMatching.isSatisfied_iff,
              hstep_other r₁ i hna his]
        have hsat_le : M₀.satCount ≤ M₁.satCount := by
          rw [KRoundMatching.satCount_eq_card, KRoundMatching.satCount_eq_card]
          refine Finset.card_le_card fun i hi => ?_
          have hi' := (Finset.mem_filter.1 hi).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_cases his : i = s
          · subst his; exact hstep_s r₁
          · by_cases his' : i = s'
            · subst his'; exact hs'_sat
            · exact (hsat_eq i his his').2 hi'
        have hunsat : unsatSimple M₁ = (unsatSimple M₀).erase s := by
          ext i
          simp only [unsatSimple, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases his : i = s
          · subst his; simp [M₁, hstep_s r₁]
          · by_cases his' : i = s'
            · subst his'
              have hs'0 : M₀.IsSatisfied s' := by
                rw [KRoundMatching.isSatisfied_iff, hs'_req, KRoundMatching.assignedCount_eq_card]
                exact Finset.card_pos.2 ⟨r₁, (KRoundMatching.mem_matchedRounds_iff M₀).2 ⟨j, hm1⟩⟩
              simp [his, hs'_sat, hs'0]
            · simp [his, hsat_eq i his his']
        have hcard1 : (unsatSimple M₁).card = c := by
          rw [hunsat, Finset.card_erase_of_mem hs, hcard]; omega
        obtain ⟨M', hle', h0'⟩ := ih M₁ hcard1
        exact ⟨M', hsat_le.trans hle', h0'⟩
      · -- Subcase B2: `s'` appears at `j` in ≤ 1 round, so some round `r₀` matches a special agent.
        have hex_spec : ∃ r₀ : Fin inst.k, ∃ a : Fin inst.n, a.val < n ∧ (a, j) ∈ M₀.round r₀ := by
          by_contra hnone
          push Not at hnone
          have hall_s' : ∀ r : Fin inst.k, (s', j) ∈ M₀.round r := by
            intro r
            obtain ⟨a, ha⟩ := hfreeJ r
            have ha_ge : n ≤ a.val := not_lt.1 fun hlt => hnone r a hlt ha
            have hcomp_a := (M₀.isMatching r).1 (a, j) ha
            rcases mvccToRawMRM_simple_unique_resource G ha_ge hcomp_a with h1 | h2
            · by_cases hpar : (s.val - n) % 2 = 0
              · have : a = s := Fin.ext (by dsimp only [j] at h1; omega)
                subst this; exact absurd ha (hs_free r j)
              · have : a = s' := Fin.ext (by
                  dsimp only [s', s'val, j]
                  rw [ite_eq_right_iff.2 fun h => absurd h hpar]; exact h1)
                subst this; exact ha
            · by_cases hpar : (s.val - n) % 2 = 0
              · have : a = s' := Fin.ext (by
                  dsimp only [s', s'val, j]
                  rw [ite_eq_left_iff.2 fun h => absurd hpar h]; exact h2)
                subst this; exact ha
              · have : a = s := Fin.ext (by dsimp only [j] at h2; omega)
                subst this; exact absurd ha (hs_free r j)
          let r0 : Fin inst.k := ⟨0, by change 0 < 3; omega⟩
          let r1 : Fin inst.k := ⟨1, by change 1 < 3; omega⟩
          have hr01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
          exact hs'2 ⟨r0, r1, hr01, hall_s' r0, hall_s' r1⟩
        obtain ⟨r₀, a, ha_lt, ha_mem⟩ := hex_spec
        let M₁ := replaceResourceInRound G M₀ r₀ s j (hs_free r₀) hs_comp
        have ha_ne_s : a ≠ s := fun h => by omega
        have hsat_eq : ∀ i, i ≠ s → i ≠ a → (M₁.IsSatisfied i ↔ M₀.IsSatisfied i) :=
          fun i his hia => by
            have hna : ∀ a', (a', j) ∈ M₀.round r₀ → i ≠ a' := fun a' ha' => by
              have : a' = a := (M₀.isMatching r₀).2.2 a' a j ha' ha_mem
              subst this; exact hia
            rw [KRoundMatching.isSatisfied_iff, KRoundMatching.isSatisfied_iff,
              hstep_other r₀ i hna his]
        have hsat_le : M₀.satCount ≤ M₁.satCount := by
          rw [KRoundMatching.satCount_eq_card, KRoundMatching.satCount_eq_card]
          let S₀ := univ.filter fun i : Fin inst.n => M₀.IsSatisfied i
          let S₁ := univ.filter fun i : Fin inst.n => M₁.IsSatisfied i
          have hsub : insert s (S₀.erase a) ⊆ S₁ := by
            intro i hi
            rcases Finset.mem_insert.1 hi with rfl | hi'
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hstep_s r₀⟩
            · obtain ⟨hia, hi0⟩ := Finset.mem_erase.1 hi'
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              by_cases his : i = s
              · subst his; exact hstep_s r₀
              · exact (hsat_eq i his hia).2 (Finset.mem_filter.1 hi0).2
          have hs_not : s ∉ S₀.erase a := fun hm =>
            hs_unsat (Finset.mem_filter.1 (Finset.mem_erase.1 hm).2).2
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hs_not] at h1
          have h2 : S₀.card ≤ (S₀.erase a).card + 1 := by
            by_cases haS : a ∈ S₀
            · rw [Finset.card_erase_add_one haS]
            · rw [Finset.erase_eq_of_notMem haS]; omega
          exact h2.trans h1
        have hunsat : unsatSimple M₁ = (unsatSimple M₀).erase s := by
          ext i
          simp only [unsatSimple, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases his : i = s
          · subst his; simp [M₁, hstep_s r₀]
          · by_cases hia : i = a
            · subst hia; simp [his, not_le.2 ha_lt]
            · simp [his, hsat_eq i his hia]
        have hcard1 : (unsatSimple M₁).card = c := by
          rw [hunsat, Finset.card_erase_of_mem hs, hcard]; omega
        obtain ⟨M', hle', h0'⟩ := ih M₁ hcard1
        exact ⟨M', hsat_le.trans hle', h0'⟩

/-! ### Correctness and polynomial-time computability of `mvccToMaxSAMRM3` -/

private theorem card_incident_canonEdges_eq_three {G : Graph} (hcub : IsCubicGraph G)
    {u : ℕ} (hu : u < G.distinctVertices.length) :
    ((univ : Finset (Fin (canonEdges G).length)).filter fun j =>
      ((canonEdges G)[j.val]'j.isLt).1 = u ∨ ((canonEdges G)[j.val]'j.isLt).2 = u).card = 3 := by
  classical
  set V := G.distinctVertices
  have hvMem : V[u]'hu ∈ G.vertices := Graph.mem_distinctVertices.1 (List.getElem_mem hu)
  have hdeg : (G.induced.neighborFinset ⟨V[u]'hu, hvMem⟩).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (isCubicGraph_iff G).1 hcub ⟨V[u]'hu, hvMem⟩
  rw [← hdeg]
  refine Finset.card_bij
    (fun j hj =>
      let e := (canonEdges G)[j.val]'j.isLt
      let w := if e.1 = u then e.2 else e.1
      ⟨V.getD w 0, by
        have he := (mem_canonEdges_iff G e.1 e.2).1 (List.getElem_mem j.isLt)
        have h1 := he.1; have h2 := he.2.1
        have hw : w < V.length := by dsimp only [w]; split_ifs <;> omega
        rw [List.getD_eq_getElem _ _ hw]
        exact Graph.mem_distinctVertices.1 (List.getElem_mem hw)⟩)
    ?_ ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    set e := (canonEdges G)[j.val]'j.isLt
    have he := (mem_canonEdges_iff G e.1 e.2).1 (List.getElem_mem j.isLt)
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    dsimp only
    split_ifs with h1
    · have hget : V.getD e.1 0 = V[u]'hu := by rw [h1, List.getD_eq_getElem _ _ hu]
      exact hget ▸ he.2.2.2
    · have h2 : e.2 = u := hj'.resolve_left h1
      have hget : V.getD e.2 0 = V[u]'hu := by rw [h2, List.getD_eq_getElem _ _ hu]
      exact (hget ▸ he.2.2.2).symm
  · intro j₁ hj₁ j₂ hj₂ hsub
    have h1 := (Finset.mem_filter.1 hj₁).2; have h2 := (Finset.mem_filter.1 hj₂).2
    set e₁ := (canonEdges G)[j₁.val]'j₁.isLt; set e₂ := (canonEdges G)[j₂.val]'j₂.isLt
    have he₁ := (mem_canonEdges_iff G e₁.1 e₁.2).1 (List.getElem_mem j₁.isLt)
    have he₂ := (mem_canonEdges_iff G e₂.1 e₂.2).1 (List.getElem_mem j₂.isLt)
    have hval := congrArg Subtype.val hsub
    dsimp only at hval
    have h1a := he₁.1; have h1b := he₁.2.1; have h2a := he₂.1; have h2b := he₂.2.1
    have hw1 : (if e₁.1 = u then e₁.2 else e₁.1) < V.length := by split_ifs <;> omega
    have hw2 : (if e₂.1 = u then e₂.2 else e₂.1) < V.length := by split_ifs <;> omega
    rw [List.getD_eq_getElem _ _ hw1, List.getD_eq_getElem _ _ hw2] at hval
    have hweq := (G.nodup_distinctVertices.getElem_inj_iff).1 hval
    have heq_pair : e₁ = e₂ := by
      by_cases ha : e₁.1 = u <;> by_cases hb : e₂.1 = u <;>
        simp only [ha, hb, ↓reduceIte] at hweq
      · exact Prod.ext (ha.trans hb.symm) hweq
      · have hb' : e₂.2 = u := h2.resolve_left hb; have := he₂.2.2.1; omega
      · have ha' : e₁.2 = u := h1.resolve_left ha; have := he₁.2.2.1; omega
      · have ha' : e₁.2 = u := h1.resolve_left ha; have hb' : e₂.2 = u := h2.resolve_left hb
        exact Prod.ext hweq (ha'.trans hb'.symm)
    exact Fin.ext ((nodup_canonEdges G).getElem_inj_iff.1 heq_pair)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hw
    obtain ⟨v, hv, hvEq⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 w.2)
    have huv : u ≠ v := fun h => hw.ne (by subst h; exact hvEq)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hmem : (u, v) ∈ canonEdges G := (mem_canonEdges_iff G u v).2
        ⟨hu, hv, hlt, by
          rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv, hvEq]; exact hw⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨j, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (by simp [hjeq])⟩, ?_⟩
      apply Subtype.ext
      dsimp only
      rw [hjeq]
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem _ _ hv, hvEq]
    · have hmem : (v, u) ∈ canonEdges G := (mem_canonEdges_iff G v u).2
        ⟨hv, hu, hgt, by
          rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hu, hvEq]; exact hw.symm⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨j, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (by simp [hjeq])⟩, ?_⟩
      apply Subtype.ext
      dsimp only
      rw [hjeq]
      have hne : v ≠ u := huv.symm
      simp only [hne, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ hv, hvEq]

/-- Correctness of the reduction (`main.tex:2406-2494`):
`mvccToMaxSAMRM3 x ∈ MaxSAMRM3Lang ↔ x ∈ MVCCubic`. -/
theorem mvccToMaxSAMRM3_mem_iff (x : VertexCoverInstance) :
    mvccToMaxSAMRM3 x ∈ MaxSAMRM3Lang ↔ x ∈ MVCCubic := by
  classical
  set G := x.graph
  set V := G.distinctVertices
  set n := V.length
  set E := canonEdges G
  set m := E.length
  set h := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  have hh_eq : h = min n x.k := by
    simp only [h, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  have hdec_iff : (h = x.k) ↔ x.k ≤ n := by rw [hh_eq, min_eq_right_iff]
  unfold mvccToMaxSAMRM3
  dsimp only
  by_cases hcond : isCubicBool G = true ∧ h = x.k
  · have hcondB : (isCubicBool G && decide (h = x.k)) = true := by
      simp [hcond.1, hcond.2]
    rw [ite_eq_left_iff.2 fun hc => absurd hcondB hc]
    have hcub : IsCubicGraph G := (isCubicBool_eq_true_iff G).1 hcond.1
    have hkn : x.k ≤ n := hdec_iff.1 hcond.2
    have hhk : h = x.k := hcond.2
    change (mvccToRawMRM G, 2 * m + n - h) ∈ MaxSAMRM3Lang ↔ x ∈ MVCCubic
    rw [hhk, mem_MaxSAMRM3Lang_iff, mem_MaxSAMRMLang_iff, mem_MVCCubic_iff]
    have hwfG : (mvccToRawMRM G).IsWellFormed := mvccToRawMRM_isWellFormed G
    have h3G : (mvccToRawMRM G).numRounds = 3 := rfl
    have hcub' : IsCubicGraph x.graph := hcub
    rw [and_iff_left h3G, and_iff_right hwfG, and_iff_left hcub']
    change (∃ M : KRoundMatching (mvccToRawMRM G).toMRMInstance, 2 * m + n - x.k ≤ M.satCount) ↔
      x ∈ VertexCover
    let inst := (mvccToRawMRM G).toMRMInstance
    have hinst_n : inst.n = n + 2 * m := by
      simp only [inst, RawMRMInstance.toMRMInstance, mvccToRawMRM, List.length_append,
        List.length_replicate]
      rfl
    have hinst_m : inst.m = m := rfl
    have hinst_k : inst.k = 3 := rfl
    have hn_eq : n = G.distinctVertices.length := rfl
    have hm_eq : m = (canonEdges G).length := rfl
    constructor
    · -- Backward: `2m + n - x.k ≤ M.satCount` yields a vertex cover of `G` of size `≤ x.k`.
      rintro ⟨M, hQ⟩
      obtain ⟨M', hle, hallSimple⟩ := claim1_modify_all_simple_satisfied G M
      have hQ' : 2 * m + n - x.k ≤ M'.satCount := hQ.trans hle
      let U_unsat : Finset (Fin inst.n) := univ.filter fun i => i.val < n ∧ ¬ M'.IsSatisfied i
      have hsat_split : M'.satCount + U_unsat.card = n + 2 * m := by
        rw [KRoundMatching.satCount_eq_card]
        have hcomp : (univ.filter fun i : Fin inst.n => M'.IsSatisfied i) ∪ U_unsat = univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            U_unsat]
          by_cases hlt : i.val < n
          · by_cases hs : M'.IsSatisfied i
            · exact Or.inl hs
            · exact Or.inr ⟨hlt, hs⟩
          · exact Or.inl (hallSimple i (not_lt.1 hlt))
        have hdisj : Disjoint (univ.filter fun i : Fin inst.n => M'.IsSatisfied i) U_unsat := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2
        have hc := congrArg Finset.card hcomp
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
        exact hc.trans hinst_n
      have hU_le : U_unsat.card ≤ x.k := by omega
      -- For every resource `j`, the two simple agents consume 2 rounds, leaving ≤ 1 special round.
      have hspec_at_most_one : ∀ j : Fin inst.m,
          ((univ : Finset (Fin inst.k)).filter fun r =>
            ∃ i : Fin inst.n, i.val < n ∧ (i, j) ∈ M'.round r).card ≤ 1 := by
        intro j
        have hs1_lt : n + 2 * j.val < inst.n := by have := j.isLt; omega
        have hs2_lt : n + 2 * j.val + 1 < inst.n := by have := j.isLt; omega
        let s1 : Fin inst.n := ⟨n + 2 * j.val, hs1_lt⟩
        let s2 : Fin inst.n := ⟨n + 2 * j.val + 1, hs2_lt⟩
        have hsat1 : 1 ≤ M'.assignedCount s1 := by
          have := hallSimple s1 (by dsimp only [s1]; omega)
          rwa [KRoundMatching.isSatisfied_iff,
            mvccToRawMRM_req_simple G s1 (by dsimp only [s1]; omega)] at this
        have hsat2 : 1 ≤ M'.assignedCount s2 := by
          have := hallSimple s2 (by dsimp only [s2]; omega)
          rwa [KRoundMatching.isSatisfied_iff,
            mvccToRawMRM_req_simple G s2 (by dsimp only [s2]; omega)] at this
        have hpos1 : 0 < (M'.matchedRounds s1).card := by
          rw [← KRoundMatching.assignedCount_eq_card]; omega
        have hpos2 : 0 < (M'.matchedRounds s2).card := by
          rw [← KRoundMatching.assignedCount_eq_card]; omega
        obtain ⟨r1, hr1⟩ := Finset.card_pos.1 hpos1
        obtain ⟨r2, hr2⟩ := Finset.card_pos.1 hpos2
        obtain ⟨j1, hj1⟩ := (KRoundMatching.mem_matchedRounds_iff M').1 hr1
        obtain ⟨j2, hj2⟩ := (KRoundMatching.mem_matchedRounds_iff M').1 hr2
        have hj1_eq : j1 = j := by
          rcases mvccToRawMRM_simple_unique_resource G (by dsimp only [s1]; omega)
              ((M'.isMatching r1).1 _ hj1) with h | h <;>
            (dsimp only [s1] at h; exact Fin.ext (by omega))
        have hj2_eq : j2 = j := by
          rcases mvccToRawMRM_simple_unique_resource G (by dsimp only [s2]; omega)
              ((M'.isMatching r2).1 _ hj2) with h | h <;>
            (dsimp only [s2] at h; exact Fin.ext (by omega))
        rw [hj1_eq] at hj1
        rw [hj2_eq] at hj2
        have hr12 : r1 ≠ r2 := fun heq => by
          subst heq
          have := congrArg Fin.val ((M'.isMatching r1).2.2 s1 s2 j hj1 hj2)
          dsimp only [s1, s2] at this; omega
        let Rspec := (univ : Finset (Fin inst.k)).filter fun r =>
          ∃ i : Fin inst.n, i.val < n ∧ (i, j) ∈ M'.round r
        have hdisj : Disjoint Rspec ({r1, r2} : Finset (Fin inst.k)) := by
          rw [Finset.disjoint_left]
          intro r hr h12
          obtain ⟨i, hi_lt, hi_mem⟩ := (Finset.mem_filter.1 hr).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h12
          rcases h12 with hEq | hEq
          · rw [hEq] at hi_mem
            have := congrArg Fin.val ((M'.isMatching r1).2.2 i s1 j hi_mem hj1)
            dsimp only [s1] at this; omega
          · rw [hEq] at hi_mem
            have := congrArg Fin.val ((M'.isMatching r2).2.2 i s2 j hi_mem hj2)
            dsimp only [s2] at this; omega
        have hle3 : (Rspec ∪ {r1, r2}).card ≤ 3 := by
          calc (Rspec ∪ {r1, r2}).card ≤ (univ : Finset (Fin inst.k)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = 3 := by simp [hinst_k]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hr12] at hle3
        change Rspec.card ≤ 1
        omega
      -- A satisfied special agent `u < n` must use each of its 3 incident resources at least once.
      have hsat_uses_edge : ∀ (i : Fin inst.n) (hi : i.val < n), M'.IsSatisfied i →
          ∀ j : Fin inst.m,
            (E[j.val]'j.isLt).1 = i.val ∨ (E[j.val]'j.isLt).2 = i.val →
            ∃ r : Fin inst.k, (i, j) ∈ M'.round r := by
        intro i hi hsat j hj_inc
        by_contra hno
        push Not at hno
        let inc := (univ : Finset (Fin inst.m)).filter fun j' =>
          (E[j'.val]'j'.isLt).1 = i.val ∨ (E[j'.val]'j'.isLt).2 = i.val
        have hinc3 : inc.card = 3 := card_incident_canonEdges_eq_three hcub hi
        have hj_mem : j ∈ inc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_inc⟩
        have hle_cnt : M'.assignedCount i ≤ (inc.erase j).card := by
          rw [KRoundMatching.assignedCount_eq_card]
          have hsub : M'.matchedRounds i ⊆
              (inc.erase j).biUnion fun j' =>
                (univ : Finset (Fin inst.k)).filter fun r =>
                  ∃ i' : Fin inst.n, i'.val < n ∧ (i', j') ∈ M'.round r := by
            intro r hr
            obtain ⟨j', hj'⟩ := (KRoundMatching.mem_matchedRounds_iff M').1 hr
            have hcomp := (M'.isMatching r).1 _ hj'
            have hj'_inc : j' ∈ inc := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rcases (mvccToRawMRM_compat_iff G i j').1 hcomp with h1 | h2 | h3 | h4
              · exact Or.inl h1.symm
              · exact Or.inr h2.symm
              · omega
              · omega
            have hj'_ne : j' ≠ j := fun heq => by subst heq; exact hno r hj'
            exact Finset.mem_biUnion.2 ⟨j', Finset.mem_erase.2 ⟨hj'_ne, hj'_inc⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hj'⟩⟩
          calc (M'.matchedRounds i).card
              ≤ ((inc.erase j).biUnion fun j' =>
                  (univ : Finset (Fin inst.k)).filter fun r =>
                    ∃ i' : Fin inst.n, i'.val < n ∧ (i', j') ∈ M'.round r).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ j' ∈ inc.erase j,
                  ((univ : Finset (Fin inst.k)).filter fun r =>
                    ∃ i' : Fin inst.n, i'.val < n ∧ (i', j') ∈ M'.round r).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _j' ∈ inc.erase j, 1 := Finset.sum_le_sum fun j' _ => hspec_at_most_one j'
            _ = (inc.erase j).card := by simp
        have hreq3 : 3 ≤ M'.assignedCount i := by
          rwa [KRoundMatching.isSatisfied_iff, mvccToRawMRM_req_special G i hi] at hsat
        have herase : (inc.erase j).card = 2 := by
          rw [Finset.card_erase_of_mem hj_mem, hinc3]
        omega
      -- Extract vertex cover `S = { V[i] | i ∈ U_unsat }`.
      let S : Finset ℕ := U_unsat.image fun i => V.getD i.val 0
      rw [mem_VertexCover_iff_exists_card_le]
      refine ⟨by rw [← Graph.length_distinctVertices]; exact hkn, S, ?_, ?_,
        Finset.card_image_le.trans hU_le⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        have hilt : i.val < n := (Finset.mem_filter.1 hi).2.1
        rw [List.getD_eq_getElem _ _ hilt]
        exact Graph.mem_distinctVertices.1 (List.getElem_mem hilt)
      · intro a ha b hb hadj
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 ha)
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 hb)
        have huv : u ≠ v := fun heq => hadj.ne (by subst heq; rfl)
        have hu' : u < n := hu
        have hv' : v < n := hv
        have hu_lt : u < inst.n := by omega
        have hv_lt : v < inst.n := by omega
        let fu : Fin inst.n := ⟨u, hu_lt⟩
        let fv : Fin inst.n := ⟨v, hv_lt⟩
        have hex_edge : ∃ j : Fin inst.m,
            ((E[j.val]'j.isLt).1 = u ∧ (E[j.val]'j.isLt).2 = v) ∨
            ((E[j.val]'j.isLt).1 = v ∧ (E[j.val]'j.isLt).2 = u) := by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · have hm : (u, v) ∈ E := (mem_canonEdges_iff G u v).2 ⟨hu, hv, hlt, by
              rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]; exact hadj⟩
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
            refine ⟨⟨j, hj⟩, Or.inl ?_⟩
            change (E[j]'hj).1 = u ∧ (E[j]'hj).2 = v
            rw [hjeq]; exact ⟨rfl, rfl⟩
          · have hm : (v, u) ∈ E := (mem_canonEdges_iff G v u).2 ⟨hv, hu, hgt, by
              rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hu]; exact hadj.symm⟩
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
            refine ⟨⟨j, hj⟩, Or.inr ?_⟩
            change (E[j]'hj).1 = v ∧ (E[j]'hj).2 = u
            rw [hjeq]; exact ⟨rfl, rfl⟩
        obtain ⟨j, hj_ends⟩ := hex_edge
        by_contra hboth
        push Not at hboth
        have hu_sat : M'.IsSatisfied fu := by
          by_contra hns
          exact hboth.1 (Finset.mem_image.2 ⟨fu, Finset.mem_filter.2
            ⟨Finset.mem_univ _, hu, hns⟩, List.getD_eq_getElem _ _ hu⟩)
        have hv_sat : M'.IsSatisfied fv := by
          by_contra hns
          exact hboth.2 (Finset.mem_image.2 ⟨fv, Finset.mem_filter.2
            ⟨Finset.mem_univ _, hv, hns⟩, List.getD_eq_getElem _ _ hv⟩)
        obtain ⟨ru, hru⟩ := hsat_uses_edge fu hu hu_sat j
          (hj_ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
        obtain ⟨rv, hrv⟩ := hsat_uses_edge fv hv hv_sat j
          (hj_ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
        have hne_r : ru ≠ rv := fun heq => by
          subst heq
          exact huv (congrArg Fin.val ((M'.isMatching ru).2.2 fu fv j hru hrv))
        have h2le : 2 ≤ ((univ : Finset (Fin inst.k)).filter fun r =>
            ∃ i : Fin inst.n, i.val < n ∧ (i, j) ∈ M'.round r).card := by
          have hsub : ({ru, rv} : Finset (Fin inst.k)) ⊆
              (univ : Finset (Fin inst.k)).filter fun r =>
                ∃ i : Fin inst.n, i.val < n ∧ (i, j) ∈ M'.round r := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fu, hu, hru⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fv, hv, hrv⟩
          exact (Finset.card_pair hne_r) ▸ Finset.card_le_card hsub
        have := hspec_at_most_one j
        omega
    · -- Forward: a vertex cover `S` of `G` of size `x.k` yields a `3`-round matching.
      intro hVC
      obtain ⟨S, hSV, hcov, hcard⟩ := mem_VertexCover_iff.1 hVC
      -- For each vertex `u < n`, pick a bijection `Fin 3 ≃ inc(u)`.
      have hbij : ∀ u (hu : u < n),
          ∃ f : Fin 3 → Fin inst.m, Function.Injective f ∧
            ∀ r, (E[(f r).val]'(f r).isLt).1 = u ∨ (E[(f r).val]'(f r).isLt).2 = u := by
        intro u hu
        let inc := (univ : Finset (Fin inst.m)).filter fun j =>
          (E[j.val]'j.isLt).1 = u ∨ (E[j.val]'j.isLt).2 = u
        have h3 : Fintype.card { j : Fin inst.m // j ∈ inc } = 3 := by
          rw [Fintype.card_coe]; exact card_incident_canonEdges_eq_three hcub hu
        let e : Fin 3 ≃ { j : Fin inst.m // j ∈ inc } :=
          (Fintype.equivFinOfCardEq h3).symm
        exact ⟨fun r => (e r).1, fun _ _ h => e.injective (Subtype.ext h),
          fun r => (Finset.mem_filter.1 (e r).2).2⟩
      choose specRes hspecInj hspecInc using hbij
      -- For each edge `j`, at most one endpoint is outside `S`, giving `≤ 1` used round.
      let usedRound (j : Fin inst.m) : Option (Fin 3) :=
        if h : ∃ (u : ℕ) (hu : u < n) (r : Fin 3), V.getD u 0 ∉ S ∧ specRes u hu r = j then
          some (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
        else none
      have hspec_unique_j : ∀ j u₁ hu₁ r₁ u₂ hu₂ r₂,
          V.getD u₁ 0 ∉ S → specRes u₁ hu₁ r₁ = j →
          V.getD u₂ 0 ∉ S → specRes u₂ hu₂ r₂ = j → u₁ = u₂ ∧ r₁ = r₂ := by
        intro j u₁ hu₁ r₁ u₂ hu₂ r₂ hns₁ hj₁ hns₂ hj₂
        have hjLt : j.val < (canonEdges G).length := j.isLt
        have he := (mem_canonEdges_iff G ((canonEdges G)[j.val]'hjLt).1
          ((canonEdges G)[j.val]'hjLt).2).1 (List.getElem_mem hjLt)
        have hi₁ := hj₁ ▸ hspecInc u₁ hu₁ r₁
        have hi₂ := hj₂ ▸ hspecInc u₂ hu₂ r₂
        have hu_eq : u₁ = u₂ := by
          by_contra hne
          have hpair : (E[j.val]'hjLt).1 = u₁ ∧ (E[j.val]'hjLt).2 = u₂ ∨
              (E[j.val]'hjLt).1 = u₂ ∧ (E[j.val]'hjLt).2 = u₁ := by
            rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2
            · exact absurd (h1.symm.trans h2) hne
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact absurd (h1.symm.trans h2) hne
          have hV1 : V.getD (E[j.val]'hjLt).1 0 ∈ G.vertices := by
            change G.distinctVertices.getD ((canonEdges G)[j.val]'hjLt).1 0 ∈ G.vertices
            rw [List.getD_eq_getElem _ _ he.1]
            exact Graph.mem_distinctVertices.1 (List.getElem_mem he.1)
          have hV2 : V.getD (E[j.val]'hjLt).2 0 ∈ G.vertices := by
            change G.distinctVertices.getD ((canonEdges G)[j.val]'hjLt).2 0 ∈ G.vertices
            rw [List.getD_eq_getElem _ _ he.2.1]
            exact Graph.mem_distinctVertices.1 (List.getElem_mem he.2.1)
          rcases hcov _ hV1 _ hV2 he.2.2.2 with hc1 | hc2
          · rcases hpair with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hns₁ (h1 ▸ hc1)
            · exact hns₂ (h2 ▸ hc1)
          · rcases hpair with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact hns₂ (h2 ▸ hc2)
            · exact hns₁ (h1 ▸ hc2)
        subst hu_eq
        exact ⟨rfl, hspecInj u₁ hu₁ (hj₁.trans hj₂.symm)⟩
      have hspec_eq_used : ∀ u hu r, V.getD u 0 ∉ S →
          usedRound (specRes u hu r) = some r := by
        intro u hu r hns
        have hex : ∃ (u' : ℕ) (hu' : u' < n) (r' : Fin 3),
            V.getD u' 0 ∉ S ∧ specRes u' hu' r' = specRes u hu r := ⟨u, hu, r, hns, rfl⟩
        simp only [usedRound, hex, ↓reduceDIte, Option.some.injEq]
        set u' := Classical.choose hex
        set hu' := Classical.choose (Classical.choose_spec hex)
        set r' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        exact (hspec_unique_j (specRes u hu r) u' hu' r' u hu r hsp.1 hsp.2 hns rfl).2
      -- Two free rounds for simple agents `z_{j,1}` and `z_{j,2}` avoiding `usedRound j`.
      let simpRound1 (j : Fin inst.m) : Fin 3 :=
        if usedRound j = some ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let simpRound2 (j : Fin inst.m) : Fin 3 :=
        if usedRound j = some ⟨2, by decide⟩ then ⟨1, by decide⟩
        else if usedRound j = some ⟨0, by decide⟩ then ⟨2, by decide⟩
        else if usedRound j = some ⟨1, by decide⟩ then ⟨2, by decide⟩
        else ⟨1, by decide⟩
      have hsr_ne : ∀ j, simpRound1 j ≠ simpRound2 j := by
        intro j; dsimp only [simpRound1, simpRound2]
        cases h : usedRound j with
        | none => decide
        | some r => fin_cases r <;> decide
      have hsr1_ne : ∀ j, some (simpRound1 j) ≠ usedRound j := by
        intro j; dsimp only [simpRound1]
        cases h : usedRound j with
        | none => simp
        | some r => fin_cases r <;> decide
      have hsr2_ne : ∀ j, some (simpRound2 j) ≠ usedRound j := by
        intro j; dsimp only [simpRound2]
        cases h : usedRound j with
        | none => simp
        | some r => fin_cases r <;> decide
      let M : KRoundMatching inst :=
        { round := fun r =>
            univ.filter fun e : Fin inst.n × Fin inst.m =>
              (∃ hu : e.1.val < n, V.getD e.1.val 0 ∉ S ∧ specRes e.1.val hu r = e.2) ∨
              (e.1.val = n + 2 * e.2.val ∧ simpRound1 e.2 = r) ∨
              (e.1.val = n + 2 * e.2.val + 1 ∧ simpRound2 e.2 = r)
          isMatching := fun r => by
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              rcases (Finset.mem_filter.1 he).2 with ⟨hu, _, hres⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
              · rw [mvccToRawMRM_compat_iff]
                rcases hres ▸ hspecInc e.1.val hu r with h | h
                · exact Or.inl h.symm
                · exact Or.inr (Or.inl h.symm)
              · rw [mvccToRawMRM_compat_iff]; exact Or.inr (Or.inr (Or.inl h1))
              · rw [mvccToRawMRM_compat_iff]; exact Or.inr (Or.inr (Or.inr h2))
            · intro i j₁ j₂ h₁ h₂
              have h₁' := (Finset.mem_filter.1 h₁).2
              have h₂' := (Finset.mem_filter.1 h₂).2
              dsimp only at h₁' h₂'
              rcases h₁' with ⟨hu₁, _, hr₁⟩ | ⟨ha₁, _⟩ | ⟨ha₁, _⟩ <;>
                rcases h₂' with ⟨hu₂, _, hr₂⟩ | ⟨ha₂, _⟩ | ⟨ha₂, _⟩
              · exact hr₁.symm.trans hr₂
              all_goals omega
            · intro i₁ i₂ j h₁ h₂
              rcases (Finset.mem_filter.1 h₁).2 with ⟨hu₁, hns₁, hr₁⟩ | ⟨ha₁, hs₁⟩ | ⟨ha₁, hs₁⟩ <;>
                rcases (Finset.mem_filter.1 h₂).2 with ⟨hu₂, hns₂, hr₂⟩ | ⟨ha₂, hs₂⟩ | ⟨ha₂, hs₂⟩
              · exact Fin.ext (hspec_unique_j j i₁.val hu₁ r i₂.val hu₂ r hns₁ hr₁ hns₂ hr₂).1
              · exact absurd (hs₂.symm ▸ (hspec_eq_used i₁.val hu₁ r hns₁ ▸ hr₁.symm ▸ rfl :
                  some r = usedRound j)) (hsr1_ne j)
              · exact absurd (hs₂.symm ▸ (hspec_eq_used i₁.val hu₁ r hns₁ ▸ hr₁.symm ▸ rfl :
                  some r = usedRound j)) (hsr2_ne j)
              · exact absurd (hs₁.symm ▸ (hspec_eq_used i₂.val hu₂ r hns₂ ▸ hr₂.symm ▸ rfl :
                  some r = usedRound j)) (hsr1_ne j)
              · exact Fin.ext (ha₁.trans ha₂.symm)
              · exact absurd (hs₁.trans hs₂.symm) (hsr_ne j)
              · exact absurd (hs₁.symm ▸ (hspec_eq_used i₂.val hu₂ r hns₂ ▸ hr₂.symm ▸ rfl :
                  some r = usedRound j)) (hsr2_ne j)
              · exact absurd (hs₂.trans hs₁.symm) (hsr_ne j)
              · exact Fin.ext (ha₁.trans ha₂.symm)
          mem_permRounds := fun r e _ => mvccToRawMRM_permRounds_univ G e.1 r }
      refine ⟨M, ?_⟩
      -- Count satisfied agents: all `2m` simple agents + all `n - x.k` special agents outside `S`.
      let good : Finset (Fin inst.n) := univ.filter fun i => n ≤ i.val ∨ V.getD i.val 0 ∉ S
      have hsub : good ⊆ univ.filter fun i => M.IsSatisfied i := by
        intro i hi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hsimple_sat : n ≤ i.val → M.IsSatisfied i := fun hge => by
          rw [KRoundMatching.isSatisfied_iff, mvccToRawMRM_req_simple G i hge,
            KRoundMatching.assignedCount_eq_card]
          have hjlt : (i.val - n) / 2 < inst.m := by have := i.isLt; omega
          let j : Fin inst.m := ⟨(i.val - n) / 2, hjlt⟩
          by_cases hpar : (i.val - n) % 2 = 0
          · let r1 : Fin inst.k := simpRound1 j
            refine Finset.card_pos.2 ⟨r1, ?_⟩
            rw [KRoundMatching.mem_matchedRounds_iff]
            refine ⟨j, ?_⟩
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨by dsimp only [j]; omega, rfl⟩)
          · let r2 : Fin inst.k := simpRound2 j
            refine Finset.card_pos.2 ⟨r2, ?_⟩
            rw [KRoundMatching.mem_matchedRounds_iff]
            refine ⟨j, ?_⟩
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (Or.inr ⟨by dsimp only [j]; omega, rfl⟩)
        rcases (Finset.mem_filter.1 hi).2 with hge | hns
        · exact hsimple_sat hge
        · by_cases hlt : i.val < n
          · rw [KRoundMatching.isSatisfied_iff, mvccToRawMRM_req_special G i hlt,
              KRoundMatching.assignedCount_eq_card]
            have hall3 : M.matchedRounds i = univ := by
              ext r
              simp only [Finset.mem_univ, iff_true, KRoundMatching.mem_matchedRounds_iff]
              refine ⟨specRes i.val hlt r, ?_⟩
              simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Or.inl ⟨hlt, hns, trivial⟩
            rw [hall3, Finset.card_univ, Fintype.card_fin, hinst_k]
          · exact hsimple_sat (not_lt.1 hlt)
      let bad : Finset (Fin inst.n) := univ.filter fun i => i.val < n ∧ V.getD i.val 0 ∈ S
      have hbad_card : bad.card = x.k := by
        rw [← hcard]
        refine Finset.card_bij (fun i _ => V.getD i.val 0)
          (fun _ hi => (Finset.mem_filter.1 hi).2.2) ?_ ?_
        · intro i₁ h₁ i₂ h₂ heq
          have lt1 := (Finset.mem_filter.1 h₁).2.1; have lt2 := (Finset.mem_filter.1 h₂).2.1
          rw [List.getD_eq_getElem _ _ lt1, List.getD_eq_getElem _ _ lt2] at heq
          exact Fin.ext ((G.nodup_distinctVertices.getElem_inj_iff).1 heq)
        · intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 (hSV v hv))
          have hu' : u < n := hu
          have hult : u < inst.n := by omega
          exact ⟨⟨u, hult⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu',
            by rwa [List.getD_eq_getElem _ _ hu']⟩, List.getD_eq_getElem _ _ hu'⟩
      have hgb : good.card + bad.card = n + 2 * m := by
        have hu : good ∪ bad = univ := by
          ext i
          simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          by_cases hlt : i.val < n
          · by_cases hS : V.getD i.val 0 ∈ S
            · exact Or.inr ⟨hlt, hS⟩
            · exact Or.inl (Or.inr hS)
          · exact Or.inl (Or.inl (not_lt.1 hlt))
        have hd : Disjoint good bad := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases (Finset.mem_filter.1 h1).2 with hge | hns
          · exact absurd (Finset.mem_filter.1 h2).2.1 (not_lt.2 hge)
          · exact hns (Finset.mem_filter.1 h2).2.2
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc
        exact hc.trans hinst_n
      have hle_good : good.card ≤ M.satCount := by
        rw [KRoundMatching.satCount_eq_card]
        calc good.card ≤ (univ.filter fun i : Fin inst.n => M.IsSatisfied i).card :=
              Finset.card_le_card hsub
          _ = (univ.filter fun i : Fin inst.n => M.IsSatisfied i).card := by congr 1
      omega
  · have hcondB : (isCubicBool G && decide (h = x.k)) = false := by
      cases h1 : isCubicBool G <;>
        simp only [Bool.false_and, Bool.true_and, decide_eq_false_iff_not]
      exact fun h2 => hcond ⟨h1, h2⟩
    rw [ite_eq_right_iff.2 fun hc => absurd (hcondB.symm.trans hc) (by decide)]
    simp only [maxSA3NoInstance_not_mem, false_iff, mem_MVCCubic_iff]
    rintro ⟨hVC, hcub⟩
    have hkn : x.k ≤ n := by
      have := (mem_VertexCover_iff_exists_card_le.1 hVC).1
      rwa [← Graph.length_distinctVertices] at this
    exact hcond ⟨(isCubicBool_eq_true_iff G).2 hcub, hdec_iff.2 hkn⟩

private theorem computableInPolyTime_canonEdges :
    ComputableInPolyTime canonEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by fun_prop
  have ha : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
  have hVa := listGetDWithInput hV ha 0
  have hVb := listGetDWithInput hV hb 0
  have hpred : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ =>
        decide (p.1.2 < p.2) &&
          p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
            (p.1.1.distinctVertices.getD p.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    bool_and' (unary_lt.comp (ha.prod hb))
      (Graph.computableInPolyTime_adjBool_comp (by fun_prop) hVa hVb)
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ => (List.range p.1.distinctVertices.length).filter fun b =>
        decide (p.2 < b) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD b 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput (by fun_prop) hpred
  have hpair : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => (p.1.2, p.2))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
  have hid : ComputableInPolyTime (fun p : Graph × ℕ => p)
      (encPair encGraph encUnary) (encPair encGraph encUnary) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun b =>
          decide (p.2 < b) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD b 0)).map
          fun b => (p.2, b))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    mapWith hpair hid hfilt
  unfold canonEdges
  exact flatMapWithInput (by fun_prop) hinner

private theorem computableInPolyTime_mvccToRawMRM :
    ComputableInPolyTime mvccToRawMRM encGraph encRawMRMInstance := by
  have hE := computableInPolyTime_canonEdges
  have hm : ComputableInPolyTime (fun G : Graph => (canonEdges G).length) encGraph encUnary :=
    (length_list (encPair encUnary encUnary)).comp hE
  have hzip : ComputableInPolyTime (fun G : Graph => (canonEdges G).zipIdx)
      encGraph (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (zipIdx (encPair encUnary encUnary)).comp hE
  have hcons4 : ∀ {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
      {f₁ f₂ f₃ f₄ : α → β},
      ComputableInPolyTime f₁ encA encB → ComputableInPolyTime f₂ encA encB →
      ComputableInPolyTime f₃ encA encB → ComputableInPolyTime f₄ encA encB →
      ComputableInPolyTime (fun a => [f₁ a, f₂ a, f₃ a, f₄ a]) encA (encList encB) :=
    fun h1 h2 h3 h4 =>
      (ComputableInPolyTime.cons _).comp (h1.prod
        ((ComputableInPolyTime.cons _).comp (h2.prod
          ((ComputableInPolyTime.cons _).comp (h3.prod
            ((ComputableInPolyTime.cons _).comp (h4.prod (const []))))))))
  have hblk : ComputableInPolyTime
      (fun q : Graph × ((ℕ × ℕ) × ℕ) =>
        [(q.2.1.1, q.2.2), (q.2.1.2, q.2.2),
         (q.1.distinctVertices.length + 2 * q.2.2, q.2.2),
         (q.1.distinctVertices.length + 2 * q.2.2 + 1, q.2.2)])
      (encPair encGraph (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair encUnary encUnary)) :=
    hcons4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hedges : ComputableInPolyTime
      (fun G : Graph => (canonEdges G).zipIdx.flatMap fun p =>
        [(p.1.1, p.2), (p.1.2, p.2),
         (G.distinctVertices.length + 2 * p.2, p.2),
         (G.distinctVertices.length + 2 * p.2 + 1, p.2)])
      encGraph (encList (encPair encUnary encUnary)) :=
    flatMapWithInput hzip hblk
  have hrep1 : ComputableInPolyTime
      (fun G : Graph => List.replicate G.distinctVertices.length ([0, 1, 2], 3))
      encGraph (encList (encPair (encList encUnary) encUnary)) :=
    ComputableInPolyTime.replicate (by fun_prop) (const ([0, 1, 2], 3))
  have hrep2 : ComputableInPolyTime
      (fun G : Graph => List.replicate (2 * (canonEdges G).length) ([0, 1, 2], 1))
      encGraph (encList (encPair (encList encUnary) encUnary)) :=
    ComputableInPolyTime.replicate (unary_mul.comp ((const 2).prod hm)) (const ([0, 1, 2], 1))
  have hagents : ComputableInPolyTime
      (fun G : Graph => List.replicate G.distinctVertices.length ([0, 1, 2], 3) ++
        List.replicate (2 * (canonEdges G).length) ([0, 1, 2], 1))
      encGraph (encList (encPair (encList encUnary) encUnary)) :=
    (listAppend (encPair (encList encUnary) encUnary)).comp (hrep1.prod hrep2)
  exact encRawMRMInstance_mk_polyTime hm (const 3) hedges hagents

theorem computableInPolyTime_mvccToMaxSAMRM3 :
    ComputableInPolyTime mvccToMaxSAMRM3 encVertexCoverInstance
      (encPair encRawMRMInstance encNat) := by
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance => (canonEdges x.graph).length)
      encVertexCoverInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp
      (computableInPolyTime_canonEdges.comp (by fun_prop))
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        isCubicBool x.graph &&
          decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.k).reverse = x.k))
      encVertexCoverInstance encBool :=
    bool_and' (computableInPolyTime_isCubicBool.comp (by fun_prop))
      ((unary_to_binary.comp hmin).decide_eq' (by fun_prop))
  have hQ_u : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        2 * (canonEdges x.graph).length + x.graph.distinctVertices.length -
          Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    unary_sub.comp ((unary_add.comp ((unary_mul.comp ((const 2).prod hm)).prod hn)).prod hmin)
  have hyes : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (mvccToRawMRM x.graph,
          2 * (canonEdges x.graph).length + x.graph.distinctVertices.length -
            Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
              (encNat x.k).reverse))
      encVertexCoverInstance (encPair encRawMRMInstance encNat) :=
    (computableInPolyTime_mvccToRawMRM.comp (by fun_prop)).prod (unary_to_binary.comp hQ_u)
  have hall := ComputableInPolyTime.ite hcond hyes (const maxSA3NoInstance)
  have hfn : mvccToMaxSAMRM3 = fun x : VertexCoverInstance =>
      if (isCubicBool x.graph &&
          decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.k).reverse = x.k)) = true then
        (mvccToRawMRM x.graph,
          2 * (canonEdges x.graph).length + x.graph.distinctVertices.length -
            Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
              (encNat x.k).reverse)
      else maxSA3NoInstance := by
    funext x; rfl
  rw [hfn]; exact hall

/-- `MVCCubic` polynomial-time reduces to `3`-round `MaxSA-MRM`. -/
theorem polyTimeReducible_MVCCubic_MaxSAMRM3 :
    PolyTimeReducible encVertexCoverInstance (encPair encRawMRMInstance encNat)
      MVCCubic MaxSAMRM3Lang :=
  ⟨mvccToMaxSAMRM3, computableInPolyTime_mvccToMaxSAMRM3,
    fun x => (mvccToMaxSAMRM3_mem_iff x).symm⟩

/-- **Theorem `thm:max_sat_agents_npc` (`main.tex:1335-1337, 2341-2495`)**: `MaxSA-MRM` is NP-hard
even when the number of rounds is fixed at `k = 3`. -/
theorem MaxSAMRM3Lang_npHard : NPHard (encPair encRawMRMInstance encNat) MaxSAMRM3Lang :=
  MVCCubic_npHard.trans polyTimeReducible_MVCCubic_MaxSAMRM3

/-- `3`-round `MaxSA-MRM` is NP-complete. -/
theorem MaxSAMRM3Lang_npComplete : NPComplete (encPair encRawMRMInstance encNat) MaxSAMRM3Lang :=
  ⟨MaxSAMRM3Lang_mem_NP, MaxSAMRM3Lang_npHard⟩

/-- General `MaxSA-MRM` is NP-hard (immediate from `k = 3` via `mvccToMaxSAMRM3`). -/
theorem MaxSAMRMLang_npHard : NPHard (encPair encRawMRMInstance encNat) MaxSAMRMLang := by
  refine MVCCubic_npHard.trans ⟨mvccToMaxSAMRM3, computableInPolyTime_mvccToMaxSAMRM3, fun x => ?_⟩
  rw [← mvccToMaxSAMRM3_mem_iff x, mem_MaxSAMRM3Lang_iff]
  have h3 : (mvccToMaxSAMRM3 x).1.numRounds = 3 := by
    dsimp only [mvccToMaxSAMRM3]
    split_ifs <;> rfl
  exact ⟨fun h => h.1, fun h => ⟨h, h3⟩⟩

/-- General `MaxSA-MRM` is NP-complete. -/
theorem MaxSAMRMLang_npComplete : NPComplete (encPair encRawMRMInstance encNat) MaxSAMRMLang :=
  ⟨MaxSAMRMLang_mem_NP, MaxSAMRMLang_npHard⟩

end Papers.arxiv_2211_17199
