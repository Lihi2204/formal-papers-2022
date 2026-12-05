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
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Solvability of Multi-Round Matching (`MRM ∈ P`)

Formalizes Proposition 4.8 (`pro:mrm_solution`, `main.tex:1200-1236`) of Trabelsi, Adiga, Kraus,
Ravi, and Rosenkrantz, *"Resource Sharing Through Multi-Round Matchings"* (`arXiv:2211.17199`):
the `MRM` decision problem belongs to the multi-tape Turing-machine complexity class `P`
(`Cslib.Complexity.P`), proved via a polynomial-time many-one reduction to
`Cslib.Complexity.BipartitePerfectMatching` (`Cslib.Complexity.BipartitePerfectMatching.mem_P`).

## Main definitions

* `Papers.«arxiv-2211.17199».RawMRMInstance` and `Papers.«arxiv-2211.17199».encRawMRMInstance`:
  concrete encodable representation of an `MRM` instance.
* `Papers.«arxiv-2211.17199».RawMRMInstance.toMRMInstance`: semantic interpretation as an
  `MRMInstance`.
* `Papers.«arxiv-2211.17199».MRMLang`: the `MRM` decision language on `RawMRMInstance`.
* `Papers.«arxiv-2211.17199».mrmToBPM`: polynomial-time reduction to
  `Cslib.Complexity.BipartitePerfectMatching`.

## Main results

* `Papers.«arxiv-2211.17199».polyTimeReducible_MRM_BPM`: `MRMLang` reduces in polynomial time to
  `Cslib.Complexity.BipartitePerfectMatching`.
* `Papers.«arxiv-2211.17199».MRMLang_mem_P` (Proposition `pro:mrm_solution`):
  `MRMLang ∈ Cslib.Complexity.P encRawMRMInstance`.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset
open Cslib.Complexity
open Cslib.Algorithms.Lean.MaxFlow (IsMatching hasPerfectMatching_iff_exists_matching_card
  matchedLeft matchedRight card_matchedLeft card_matchedRight)
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encodable `MRM` instances -/

/-- Concrete encodable representation of a Multi-Round Matching (`MRM`) instance:
`numResources = m`, `numRounds = k`, compatibility edge list `edges ⊆ {0, …, n-1} × {0, …, m-1}`,
and per-agent specifications `agents[i] = (K_i, ρ_i)` with `n = agents.length`. -/
@[ext]
structure RawMRMInstance where
  /-- Number of resources `m`. -/
  numResources : ℕ
  /-- Number of matching rounds `k`. -/
  numRounds : ℕ
  /-- Compatibility graph edge list `(i, j)`. -/
  edges : List (ℕ × ℕ)
  /-- Per-agent permissible round lists `K_i` and round requirements `ρ_i`. -/
  agents : List (List ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `RawMRMInstance` with unary vertex/resource/round indices. -/
enc_structure encRawMRMInstance : RawMRMInstance where
  numResources : encUnary,
  numRounds : encUnary,
  edges : (encList (encPair encUnary encUnary)),
  agents : (encList (encPair (encList encUnary) encUnary))

attribute [local fun_prop] encRawMRMInstance_numResources_polyTime
  encRawMRMInstance_numRounds_polyTime encRawMRMInstance_edges_polyTime
  encRawMRMInstance_agents_polyTime encRawMRMInstance_mk_polyTime

namespace RawMRMInstance

/-- Number of distinct valid rounds `< k` listed in `K`. -/
@[expose] def validRoundCount (k : ℕ) (K : List ℕ) : ℕ :=
  ((List.range k).filter fun r => decide (r ∈ K)).length

/-- Executable well-formedness check: every agent `i` has `ρ_i ≤ |K_i ∩ {0, …, k - 1}|`. -/
@[expose] def isWellFormedBool (x : RawMRMInstance) : Bool :=
  x.agents.all fun a => decide (a.2 ≤ validRoundCount x.numRounds a.1)

/-- Well-formedness predicate: every agent's requirement `ρ_i` is at most the number of its
permissible rounds in `{0, …, k - 1}`. -/
def IsWellFormed (x : RawMRMInstance) : Prop :=
  ∀ i : Fin x.agents.length,
    (x.agents[i]).2 ≤ (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1).card

/-- `validRoundCount` equals the Finset cardinality of permissible rounds in `Fin k`. -/
theorem validRoundCount_eq_card (k : ℕ) (K : List ℕ) :
    validRoundCount k K = (univ.filter fun r : Fin k => r.val ∈ K).card := by
  simp only [validRoundCount]
  have hnd : ((List.range k).filter fun r => decide (r ∈ K)).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun r hr => ⟨r, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hr; exact hr.1⟩) ?_ ?_ ?_
  · intro r hr
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
    exact mem_filter.2 ⟨mem_univ _, hr.2⟩
  · intro r₁ _ r₂ _ heq
    exact congrArg Fin.val heq
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    exact ⟨r.val, by simp [List.mem_toFinset, List.mem_range, r.isLt, hr], rfl⟩

/-- `isWellFormedBool x = true ↔ x.IsWellFormed`. -/
theorem isWellFormedBool_eq_true_iff (x : RawMRMInstance) :
    x.isWellFormedBool = true ↔ x.IsWellFormed := by
  simp only [isWellFormedBool, List.all_eq_true, decide_eq_true_eq, IsWellFormed]
  constructor
  · intro h i
    rw [← validRoundCount_eq_card]
    exact h _ (List.getElem_mem i.isLt)
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [validRoundCount_eq_card]
    exact h ⟨i, hi⟩

/-- Semantic interpretation of a `RawMRMInstance` as an `MRMInstance` (capping any out-of-range
`ρ_i` at `|K_i|`; exact whenever `x.IsWellFormed`). -/
@[expose] def toMRMInstance (x : RawMRMInstance) : MRMInstance where
  n := x.agents.length
  m := x.numResources
  k := x.numRounds
  compat := fun e => decide ((e.1.val, e.2.val) ∈ x.edges)
  permRounds := fun i => univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1
  req := fun i =>
    min (x.agents[i]).2 (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1).card
  req_le_card := fun _ => Nat.min_le_right _ _

/-- On a well-formed `RawMRMInstance`, `toMRMInstance` preserves `req i` verbatim. -/
theorem toMRMInstance_req_of_isWellFormed {x : RawMRMInstance} (hx : x.IsWellFormed)
    (i : Fin x.agents.length) :
    x.toMRMInstance.req i = (x.agents[i]).2 :=
  Nat.min_eq_left (hx i)

end RawMRMInstance

/-- The decision language `MRM` (`main.tex:813-826`): well-formed `RawMRMInstance`s admitting a
`k`-round matching that satisfies all agents. -/
def MRMLang : Set RawMRMInstance :=
  { x | x.IsWellFormed ∧ ∃ M : KRoundMatching x.toMRMInstance, M.IsSatisfyingAll }

/-- Membership characterization for `MRMLang`. -/
theorem mem_MRMLang_iff {x : RawMRMInstance} :
    x ∈ MRMLang ↔ x.IsWellFormed ∧ ∃ M : KRoundMatching x.toMRMInstance, M.IsSatisfyingAll := by
  rfl

/-! ### Polynomial-time reduction `MRMLang ≤_p BipartitePerfectMatching` -/

/-- Side length `N = (n + m) * k` of the balanced bipartite graph encoding `MRM`. -/
@[expose] def mrmSideLen (x : RawMRMInstance) : ℕ :=
  (x.agents.length + x.numResources) * x.numRounds

/-- Adjacency predicate `(u, v)` of the `N × N` bipartite graph for `MRM`:
- for `u ≥ n * k` (universal dummy left node): `true`;
- for `u = i * k + r < n * k` and `v = j * k + r' < m * k` (type-1 resource):
  `r = r' ∧ r ∈ K_i ∧ (i, j) ∈ E`;
- for `u = i * k + r < n * k` and `v = m * k + i' * k + p ≥ m * k` (type-3 slot):
  `i = i' ∧ p < k - ρ_i`. -/
@[expose] def mrmBpmEntry (x : RawMRMInstance) (u v : ℕ) : Bool :=
  let n := x.agents.length
  let m := x.numResources
  let k := x.numRounds
  if decide (n * k ≤ u) then true
  else
    let i := u / k
    let r := u % k
    let ag := x.agents.getD i ([], 0)
    if decide (v < m * k) then
      let j := v / k
      let r' := v % k
      decide (r = r') && decide (r ∈ ag.1) && decide ((i, j) ∈ x.edges)
    else
      let v' := v - m * k
      let i' := v' / k
      let p := v' % k
      decide (i = i') && decide (p < k - ag.2)

/-- Polynomial-time many-one reduction from `MRMLang` to
`Cslib.Complexity.BipartitePerfectMatching`: outputs the row-major `N × N` adjacency word when
`x.isWellFormedBool = true`, and the non-square rejection word `[false, false]` otherwise. -/
@[expose] def mrmToBPM (x : RawMRMInstance) : List Bool :=
  if x.isWellFormedBool then
    let N := mrmSideLen x
    (List.range N).flatMap fun u =>
      (List.range N).map fun v => mrmBpmEntry x u v
  else [false, false]

private theorem mrmToBPM_length (x : RawMRMInstance) (hx : x.isWellFormedBool = true) :
    (mrmToBPM x).length = mrmSideLen x * mrmSideLen x := by
  simp [mrmToBPM, hx, List.length_flatMap, List.sum_replicate]

private theorem mrmToBPM_adj (x : RawMRMInstance) (hx : x.isWellFormedBool = true)
    {u v : ℕ} (hu : u < mrmSideLen x) (hv : v < mrmSideLen x) :
    BipartitePerfectMatching.adj (mrmToBPM x) (mrmSideLen x) u v = mrmBpmEntry x u v := by
  set N := mrmSideLen x
  have hlen : (mrmToBPM x).length = N * N := mrmToBPM_length x hx
  have hlt : v + N * u < (mrmToBPM x).length := by
    rw [hlen]
    have h1 : N * u + v < N * u + N := Nat.add_lt_add_left hv _
    have h2 : N * u + N = N * (u + 1) := by ring
    have h3 : N * (u + 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hu)
    omega
  rw [BipartitePerfectMatching.adj, List.getD_eq_getElem _ _ hlt]
  have hflat : ∀ (L : List ℕ) (f : ℕ → ℕ → Bool) (a b : ℕ) (hb : b < N),
      ∀ (ha : a < L.length),
      (L.flatMap fun u' => (List.range N).map fun v' => f u' v')[b + N * a]'(by
        rw [List.length_flatMap]
        have : (L.map fun u' => ((List.range N).map fun v' => f u' v').length).sum =
            L.length * N := by
          simp [List.map_const', List.sum_replicate]
        rw [this]
        have h1 : a * N + b < a * N + N := Nat.add_lt_add_left hb _
        have h2 : a * N + N = (a + 1) * N := by ring
        have h3 : (a + 1) * N ≤ L.length * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt ha)
        nlinarith) = f (L[a]'ha) b := by
    intro L f a
    induction L generalizing a with
    | nil => intro b _ ha; exact absurd ha (Nat.not_lt_zero _)
    | cons hd tl ih =>
      intro b hb ha
      cases a with
      | zero =>
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [hb])]
        simp
      | succ a =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hge : ((List.range N).map fun v' => f hd v').length ≤ b + N * (a + 1) := by
          simp only [List.length_map, List.length_range]
          have : N * (a + 1) = N * a + N := by ring
          omega
        rw [List.getElem_append_right hge]
        have hidx : b + N * (a + 1) - ((List.range N).map fun v' => f hd v').length =
            b + N * a := by
          simp only [List.length_map, List.length_range]
          have : N * (a + 1) = N * a + N := by ring
          omega
        have hstep := ih a b hb (Nat.lt_of_succ_lt_succ ha)
        simpa only [hidx] using hstep
  have hres := hflat (List.range N) (mrmBpmEntry x) u v hv (by simpa using hu)
  simp only [mrmToBPM, hx, ↓reduceIte]
  simpa [N, List.getElem_range] using hres

private theorem mul_add_div_eq {a b k : ℕ} (hb : b < k) : (a * k + b) / k = a := by
  have hk : 0 < k := Nat.zero_lt_of_lt hb
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mul_add_mod_eq {a b k : ℕ} (hb : b < k) : (a * k + b) % k = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem mul_add_lt_mul {a b n k : ℕ} (ha : a < n) (hb : b < k) : a * k + b < n * k := by
  have h1 : a * k + b < (a + 1) * k := by
    have := Nat.add_lt_add_left hb (a * k); nlinarith
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k (Nat.succ_le_of_lt ha))

/-- Correctness of the `MRMLang ≤_p BipartitePerfectMatching` reduction (`main.tex:1200-1236`). -/
theorem mrmToBPM_mem_iff (x : RawMRMInstance) :
    mrmToBPM x ∈ BipartitePerfectMatching ↔ x ∈ MRMLang := by
  classical
  by_cases hwf : x.isWellFormedBool = true
  · have hxwf : x.IsWellFormed := (x.isWellFormedBool_eq_true_iff).1 hwf
    rw [BipartitePerfectMatching.mem_iff, mem_MRMLang_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨N, hNsq, hpm⟩
      have hN : N = mrmSideLen x := by
        have hlen := mrmToBPM_length x hwf
        rw [← hNsq] at hlen
        rcases Nat.lt_trichotomy N (mrmSideLen x) with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      subst hN
      refine ⟨hxwf, ?_⟩
      obtain ⟨M, hM, hcard⟩ :=
        (hasPerfectMatching_iff_exists_matching_card
          (BipartitePerfectMatching.graph (mrmToBPM x) (mrmSideLen x))).1 hpm
      have hN_eq : mrmSideLen x =
          x.agents.length * x.numRounds + x.numResources * x.numRounds := by
        simp only [mrmSideLen, Nat.add_mul]
      have hleft_all : ∀ u : Fin (mrmSideLen x), ∃ v : Fin (mrmSideLen x), (u, v) ∈ M := by
        have hml : matchedLeft M = univ :=
          Finset.eq_univ_of_card _ (by rw [card_matchedLeft hM, hcard, Fintype.card_fin])
        intro u
        have hu : u ∈ matchedLeft M := hml ▸ mem_univ u
        simp only [matchedLeft, mem_image, Prod.exists] at hu
        obtain ⟨u', v, hv, rfl⟩ := hu
        exact ⟨v, hv⟩
      let sol : KRoundMatching x.toMRMInstance := {
        round := fun r =>
          univ.filter fun e : Fin x.toMRMInstance.n × Fin x.toMRMInstance.m =>
            ∃ (hu : e.1.val * x.numRounds + r.val < mrmSideLen x)
              (hv : e.2.val * x.numRounds + r.val < mrmSideLen x),
              (⟨e.1.val * x.numRounds + r.val, hu⟩, ⟨e.2.val * x.numRounds + r.val, hv⟩) ∈ M
        isMatching := fun r => by
          have hkpos : 0 < x.numRounds := Nat.pos_of_ne_zero fun hk0 => Fin.elim0 (hk0 ▸ r)
          refine ⟨?_, ?_, ?_⟩
          · intro ⟨i, j⟩ he
            rw [mem_filter] at he
            obtain ⟨_, hu, hv, hmem⟩ := he
            have hedge := hM.1 _ hmem
            rw [BipartitePerfectMatching.graph, mrmToBPM_adj x hwf hu hv, mrmBpmEntry] at hedge
            have hu_lt : i.val * x.numRounds + r.val < x.agents.length * x.numRounds :=
              mul_add_lt_mul i.isLt r.isLt
            have hv_lt : j.val * x.numRounds + r.val < x.numResources * x.numRounds :=
              mul_add_lt_mul j.isLt r.isLt
            have hnot : ¬ x.agents.length * x.numRounds ≤ i.val * x.numRounds + r.val :=
              not_le.2 hu_lt
            have hdiv_i : (i.val * x.numRounds + r.val) / x.numRounds = i.val :=
              mul_add_div_eq r.isLt
            have hdiv_j : (j.val * x.numRounds + r.val) / x.numRounds = j.val :=
              mul_add_div_eq r.isLt
            simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hv_lt, decide_true,
              hdiv_i, hdiv_j, Bool.and_eq_true, decide_eq_true_eq] at hedge
            exact decide_eq_true hedge.2
          · intro i j₁ j₂ h₁ h₂
            rw [mem_filter] at h₁ h₂
            obtain ⟨_, hu₁, hv₁, hm₁⟩ := h₁
            obtain ⟨_, hu₂, hv₂, hm₂⟩ := h₂
            have heq := hM.2.1 ⟨i.val * x.numRounds + r.val, hu₁⟩
              ⟨j₁.val * x.numRounds + r.val, hv₁⟩ ⟨j₂.val * x.numRounds + r.val, hv₂⟩ hm₁ hm₂
            have hval : j₁.val * x.numRounds + r.val = j₂.val * x.numRounds + r.val :=
              congrArg Fin.val heq
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
          · intro i₁ i₂ j h₁ h₂
            rw [mem_filter] at h₁ h₂
            obtain ⟨_, hu₁, hv₁, hm₁⟩ := h₁
            obtain ⟨_, hu₂, hv₂, hm₂⟩ := h₂
            have heq := hM.2.2 ⟨i₁.val * x.numRounds + r.val, hu₁⟩
              ⟨i₂.val * x.numRounds + r.val, hu₂⟩ ⟨j.val * x.numRounds + r.val, hv₁⟩ hm₁ hm₂
            have hval : i₁.val * x.numRounds + r.val = i₂.val * x.numRounds + r.val :=
              congrArg Fin.val heq
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
        mem_permRounds := fun r ⟨i, j⟩ he => by
          rw [mem_filter] at he
          obtain ⟨_, hu, hv, hmem⟩ := he
          have hedge := hM.1 _ hmem
          rw [BipartitePerfectMatching.graph, mrmToBPM_adj x hwf hu hv, mrmBpmEntry] at hedge
          have hu_lt : i.val * x.numRounds + r.val < x.agents.length * x.numRounds :=
            mul_add_lt_mul i.isLt r.isLt
          have hv_lt : j.val * x.numRounds + r.val < x.numResources * x.numRounds :=
            mul_add_lt_mul j.isLt r.isLt
          have hnot : ¬ x.agents.length * x.numRounds ≤ i.val * x.numRounds + r.val :=
            not_le.2 hu_lt
          have hdiv_i : (i.val * x.numRounds + r.val) / x.numRounds = i.val :=
            mul_add_div_eq r.isLt
          have hmod_r : (i.val * x.numRounds + r.val) % x.numRounds = r.val :=
            mul_add_mod_eq r.isLt
          simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hv_lt, decide_true,
            hdiv_i, hmod_r, Bool.and_eq_true, decide_eq_true_eq] at hedge
          have hgetD : x.agents.getD i.val ([], 0) = x.agents[i.val]'i.isLt :=
            List.getD_eq_getElem _ _ i.isLt
          rw [hgetD] at hedge
          exact mem_filter.2 ⟨mem_univ r, hedge.1.2⟩
      }
      refine ⟨sol, (KRoundMatching.isSatisfyingAll_iff sol).2 fun i => ?_⟩
      rw [KRoundMatching.isSatisfied_iff, x.toMRMInstance_req_of_isWellFormed hxwf i]
      by_cases hk0 : x.numRounds = 0
      · have hreq0 : (x.agents[i]).2 = 0 := by
          have := hxwf i
          have hcard0 :
              (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1).card = 0 := by
            have hle := Finset.card_le_univ
              (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1)
            rw [Fintype.card_fin] at hle
            omega
          omega
        omega
      · have hkpos : 0 < x.numRounds := Nat.pos_of_ne_zero hk0
        let T3 : Finset (Fin x.toMRMInstance.k) := univ.filter fun r => r ∉ sol.matchedRounds i
        have hT3_le : T3.card ≤ x.numRounds - (x.agents[i]).2 := by
          have hslot : ∀ r ∈ T3, ∃ p : Fin (x.numRounds - (x.agents[i]).2),
              ∃ (hu : i.val * x.numRounds + r.val < mrmSideLen x)
                (hv : x.numResources * x.numRounds + i.val * x.numRounds + p.val < mrmSideLen x),
                (⟨i.val * x.numRounds + r.val, hu⟩,
                  ⟨x.numResources * x.numRounds + i.val * x.numRounds + p.val, hv⟩) ∈ M := by
            intro r hr
            have hrNot : r ∉ sol.matchedRounds i := (mem_filter.1 hr).2
            have hu_lt : i.val * x.numRounds + r.val < x.agents.length * x.numRounds :=
              mul_add_lt_mul i.isLt r.isLt
            have hu : i.val * x.numRounds + r.val < mrmSideLen x := by omega
            obtain ⟨v, hvM⟩ := hleft_all ⟨i.val * x.numRounds + r.val, hu⟩
            have hedge := hM.1 _ hvM
            rw [BipartitePerfectMatching.graph, mrmToBPM_adj x hwf hu v.isLt, mrmBpmEntry] at hedge
            have hnot : ¬ x.agents.length * x.numRounds ≤ i.val * x.numRounds + r.val :=
              not_le.2 hu_lt
            have hdiv_i : (i.val * x.numRounds + r.val) / x.numRounds = i.val :=
              mul_add_div_eq r.isLt
            have hmod_r : (i.val * x.numRounds + r.val) % x.numRounds = r.val :=
              mul_add_mod_eq r.isLt
            have hgetD : x.agents.getD i.val ([], 0) = x.agents[i.val]'i.isLt :=
              List.getD_eq_getElem _ _ i.isLt
            simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hdiv_i, hmod_r,
              hgetD] at hedge
            by_cases hvm : v.val < x.numResources * x.numRounds
            · exfalso
              simp only [hvm, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hedge
              have hjlt : v.val / x.numRounds < x.numResources :=
                Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hv_eq : v.val = (v.val / x.numRounds) * x.numRounds + r.val := by
                have hdm := Nat.div_add_mod v.val x.numRounds
                rw [← hedge.1.1, mul_comm] at hdm
                exact hdm.symm
              have hmem_sol :
                  (i, (⟨v.val / x.numRounds, hjlt⟩ : Fin x.toMRMInstance.m)) ∈ sol.round r := by
                change (i, (⟨v.val / x.numRounds, hjlt⟩ : Fin x.toMRMInstance.m)) ∈ univ.filter _
                rw [mem_filter]
                refine ⟨mem_univ _, hu, hv_eq ▸ v.isLt, ?_⟩
                convert hvM using 1
                exact Prod.ext rfl (Fin.ext hv_eq.symm)
              exact hrNot ((sol.mem_matchedRounds_iff).2
                ⟨(⟨v.val / x.numRounds, hjlt⟩ : Fin x.toMRMInstance.m), hmem_sol⟩)
            · simp only [hvm, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hedge
              have hv'_eq : v.val = x.numResources * x.numRounds + i.val * x.numRounds +
                  (v.val - x.numResources * x.numRounds) % x.numRounds := by
                have hdm := Nat.div_add_mod (v.val - x.numResources * x.numRounds) x.numRounds
                rw [← hedge.1, mul_comm] at hdm
                omega
              refine ⟨⟨(v.val - x.numResources * x.numRounds) % x.numRounds, hedge.2⟩,
                hu, hv'_eq ▸ v.isLt, ?_⟩
              convert hvM using 1
              exact Prod.ext rfl (Fin.ext hv'_eq.symm)
          choose f hfu hfv hfM using fun (r : T3) => hslot r.1 r.2
          have hfinj : Function.Injective f := by
            intro r₁ r₂ hfeq
            apply Subtype.ext
            have hv_eq : (⟨x.numResources * x.numRounds + i.val * x.numRounds + (f r₁).val,
                hfv r₁⟩ : Fin (mrmSideLen x)) =
                ⟨x.numResources * x.numRounds + i.val * x.numRounds + (f r₂).val, hfv r₂⟩ :=
              Fin.ext (by simp [hfeq])
            have hu_eq := hM.2.2 _ _ _ (hfM r₁) (hv_eq ▸ hfM r₂)
            have hval : i.val * x.numRounds + r₁.1.val = i.val * x.numRounds + r₂.1.val :=
              congrArg Fin.val hu_eq
            exact Fin.ext (by omega)
          have hcle := Fintype.card_le_of_injective f hfinj
          simpa using hcle
        have hpart : (sol.matchedRounds i).card + T3.card = x.numRounds := by
          have hcomp : T3 = univ \ sol.matchedRounds i := by
            ext r; simp only [T3, mem_filter, mem_univ, true_and, mem_sdiff]
          rw [hcomp, Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          have hle := Finset.card_le_univ (sol.matchedRounds i)
          rw [Fintype.card_fin] at hle
          change (sol.matchedRounds i).card + (x.numRounds - (sol.matchedRounds i).card) =
            x.numRounds
          have hle' : (sol.matchedRounds i).card ≤ x.numRounds := hle
          omega
        rw [KRoundMatching.assignedCount_eq_card]
        have hreq_le_k : (x.agents[i]).2 ≤ x.numRounds := by
          have h1 := hxwf i
          have h2 := Finset.card_le_univ
            (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1)
          rw [Fintype.card_fin] at h2
          exact h1.trans h2
        omega
    · -- Backward direction: satisfying `k`-round matching → perfect matching in `mrmToBPM x`
      rintro ⟨_, sol0, hsat0⟩
      obtain ⟨sol, _, hcnt_eq⟩ :=
        (KRoundMatching.exists_satisfyingAll_iff_exists_bounded_eq x.toMRMInstance).1 ⟨sol0, hsat0⟩
      have hN_eq : mrmSideLen x =
          x.agents.length * x.numRounds + x.numResources * x.numRounds := by
        simp only [mrmSideLen, Nat.add_mul]
      refine ⟨mrmSideLen x, (mrmToBPM_length x hwf).symm, ?_⟩
      rw [hasPerfectMatching_iff_exists_matching_card, Fintype.card_fin]
      by_cases hk0 : x.numRounds = 0
      · have hN0 : mrmSideLen x = 0 := by simp [mrmSideLen, hk0]
        refine ⟨∅, ⟨by simp, by simp, by simp⟩, by simp [hN0]⟩
      · have hkpos : 0 < x.numRounds := Nat.pos_of_ne_zero hk0
        have hrem_card : ∀ i : Fin x.toMRMInstance.n,
            (univ \ sol.matchedRounds i).card = x.numRounds - (x.agents[i]).2 := by
          intro i
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin,
            ← KRoundMatching.assignedCount_eq_card, hcnt_eq i,
            x.toMRMInstance_req_of_isWellFormed hxwf i]
          rfl
        let e3 : ∀ i : Fin x.toMRMInstance.n,
            { r : Fin x.toMRMInstance.k // r ∉ sol.matchedRounds i } ≃
            Fin (x.numRounds - (x.agents[i]).2) := fun i =>
          Fintype.equivFinOfCardEq (by
            have h1 : Fintype.card { r : Fin x.toMRMInstance.k // r ∉ sol.matchedRounds i } =
                (univ \ sol.matchedRounds i).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                { toFun := fun r => ⟨r.1, mem_sdiff.2 ⟨mem_univ _, r.2⟩⟩
                  invFun := fun r => ⟨r.1, (mem_sdiff.1 r.2).2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [h1, hrem_card i])
        have hltN_t1 : ∀ (j : Fin x.toMRMInstance.m) (r : Fin x.toMRMInstance.k),
            j.val * x.numRounds + r.val < mrmSideLen x := fun j r => by
          have h : j.val * x.numRounds + r.val < x.numResources * x.numRounds :=
            mul_add_lt_mul j.isLt r.isLt
          omega
        have hltN_t3 : ∀ (i : Fin x.toMRMInstance.n) (p : Fin (x.numRounds - (x.agents[i]).2)),
            x.numResources * x.numRounds + i.val * x.numRounds + p.val < mrmSideLen x := by
          intro i p
          have hpk : p.val < x.numRounds := lt_of_lt_of_le p.isLt (Nat.sub_le _ _)
          have h : i.val * x.numRounds + p.val < x.agents.length * x.numRounds :=
            mul_add_lt_mul i.isLt hpk
          omega
        let f : Fin (x.agents.length * x.numRounds) → Fin (mrmSideLen x) := fun u =>
          let i : Fin x.toMRMInstance.n :=
            ⟨u.val / x.numRounds,
              Nat.div_lt_of_lt_mul (Nat.mul_comm x.agents.length x.numRounds ▸ u.isLt)⟩
          let r : Fin x.toMRMInstance.k := ⟨u.val % x.numRounds, Nat.mod_lt _ hkpos⟩
          if hmr : r ∈ sol.matchedRounds i then
            let j : Fin x.toMRMInstance.m := ((sol.mem_matchedRounds_iff).1 hmr).choose
            ⟨j.val * x.numRounds + r.val, hltN_t1 j r⟩
          else
            let p := e3 i ⟨r, hmr⟩
            ⟨x.numResources * x.numRounds + i.val * x.numRounds + p.val, hltN_t3 i p⟩
        have hf_edge : ∀ u : Fin (x.agents.length * x.numRounds),
            BipartitePerfectMatching.graph (mrmToBPM x) (mrmSideLen x)
              (⟨u.val, by have := u.isLt; omega⟩, f u) = true := by
          intro u
          have huN : u.val < mrmSideLen x := by have := u.isLt; omega
          rw [BipartitePerfectMatching.graph, mrmToBPM_adj x hwf huN (f u).isLt, mrmBpmEntry]
          have hnot : ¬ x.agents.length * x.numRounds ≤ u.val := not_le.2 u.isLt
          set i : Fin x.toMRMInstance.n :=
            ⟨u.val / x.numRounds,
              Nat.div_lt_of_lt_mul (Nat.mul_comm x.agents.length x.numRounds ▸ u.isLt)⟩
          set r : Fin x.toMRMInstance.k := ⟨u.val % x.numRounds, Nat.mod_lt _ hkpos⟩
          have hgetD : x.agents.getD (u.val / x.numRounds) ([], 0) = x.agents[i.val]'i.isLt :=
            List.getD_eq_getElem _ _ i.isLt
          simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hmr : r ∈ sol.matchedRounds i
          · set j : Fin x.toMRMInstance.m := ((sol.mem_matchedRounds_iff).1 hmr).choose
            have hij : (i, j) ∈ sol.round r := ((sol.mem_matchedRounds_iff).1 hmr).choose_spec
            have hfu : (f u).val = j.val * x.numRounds + r.val := by
              simp only [f, hmr, ↓reduceDIte, i, r, j]
            have hlt_mk : j.val * x.numRounds + r.val < x.numResources * x.numRounds :=
              mul_add_lt_mul j.isLt r.isLt
            have hdiv_j : (j.val * x.numRounds + r.val) / x.numRounds = j.val :=
              mul_add_div_eq r.isLt
            have hmod_r : (j.val * x.numRounds + r.val) % x.numRounds = r.val :=
              mul_add_mod_eq r.isLt
            have hcompat := (sol.isMatching r).1 _ hij
            have hperm := sol.mem_permRounds r _ hij
            simp only [RawMRMInstance.toMRMInstance, decide_eq_true_eq] at hcompat
            have hperm' : r.val ∈ (x.agents[i.val]'i.isLt).1 := (mem_filter.1 hperm).2
            simp only [hfu, hlt_mk, decide_true, ↓reduceIte, hdiv_j, hmod_r, hgetD,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨rfl, hperm'⟩, hcompat⟩
          · set p := e3 i ⟨r, hmr⟩
            have hfu : (f u).val =
                x.numResources * x.numRounds + i.val * x.numRounds + p.val := by
              simp only [f, hmr, ↓reduceDIte, i, r, p]
            have hge_mk : ¬ x.numResources * x.numRounds + i.val * x.numRounds + p.val <
                x.numResources * x.numRounds := by omega
            have hpk : p.val < x.numRounds := lt_of_lt_of_le p.isLt (Nat.sub_le _ _)
            have hsub : x.numResources * x.numRounds + i.val * x.numRounds + p.val -
                x.numResources * x.numRounds = i.val * x.numRounds + p.val := by omega
            have hdiv_i : (i.val * x.numRounds + p.val) / x.numRounds = i.val :=
              mul_add_div_eq hpk
            have hmod_p : (i.val * x.numRounds + p.val) % x.numRounds = p.val :=
              mul_add_mod_eq hpk
            simp only [hfu, hge_mk, decide_false, Bool.false_eq_true, ↓reduceIte, hsub, hdiv_i,
              hmod_p, hgetD, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨rfl, p.isLt⟩
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ hfeq
          have hval := congrArg Fin.val hfeq
          set i₁ : Fin x.toMRMInstance.n :=
            ⟨u₁.val / x.numRounds,
              Nat.div_lt_of_lt_mul (Nat.mul_comm x.agents.length x.numRounds ▸ u₁.isLt)⟩
          set r₁ : Fin x.toMRMInstance.k := ⟨u₁.val % x.numRounds, Nat.mod_lt _ hkpos⟩
          set i₂ : Fin x.toMRMInstance.n :=
            ⟨u₂.val / x.numRounds,
              Nat.div_lt_of_lt_mul (Nat.mul_comm x.agents.length x.numRounds ▸ u₂.isLt)⟩
          set r₂ : Fin x.toMRMInstance.k := ⟨u₂.val % x.numRounds, Nat.mod_lt _ hkpos⟩
          by_cases hm₁ : r₁ ∈ sol.matchedRounds i₁ <;> by_cases hm₂ : r₂ ∈ sol.matchedRounds i₂
          · set j₁ := ((sol.mem_matchedRounds_iff).1 hm₁).choose
            set j₂ := ((sol.mem_matchedRounds_iff).1 hm₂).choose
            have hj₁ : (i₁, j₁) ∈ sol.round r₁ := ((sol.mem_matchedRounds_iff).1 hm₁).choose_spec
            have hj₂ : (i₂, j₂) ∈ sol.round r₂ := ((sol.mem_matchedRounds_iff).1 hm₂).choose_spec
            have hval' : j₁.val * x.numRounds + r₁.val = j₂.val * x.numRounds + r₂.val := by
              simpa only [f, hm₁, hm₂, ↓reduceDIte, i₁, r₁, i₂, r₂, j₁, j₂] using hval
            have hr : r₁.val = r₂.val := by
              have h1 := congrArg (· % x.numRounds) hval'
              rwa [mul_add_mod_eq (show r₁.val < x.numRounds from r₁.isLt),
                mul_add_mod_eq (show r₂.val < x.numRounds from r₂.isLt)] at h1
            have hr' : r₁ = r₂ := Fin.ext hr
            have hj : j₁ = j₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
            have hi : i₁ = i₂ := (sol.isMatching r₁).2.2 i₁ i₂ j₁ hj₁ (hr' ▸ hj ▸ hj₂)
            apply Fin.ext
            have hdm1 := Nat.div_add_mod u₁.val x.numRounds
            have hdm2 := Nat.div_add_mod u₂.val x.numRounds
            have hi_val : u₁.val / x.numRounds = u₂.val / x.numRounds := congrArg Fin.val hi
            have hr_val : u₁.val % x.numRounds = u₂.val % x.numRounds := hr
            rw [← hdm1, ← hdm2, hi_val, hr_val]
          · set j₁ := ((sol.mem_matchedRounds_iff).1 hm₁).choose
            have hval' : j₁.val * x.numRounds + r₁.val =
                x.numResources * x.numRounds + i₂.val * x.numRounds + (e3 i₂ ⟨r₂, hm₂⟩).val := by
              simpa only [f, hm₁, hm₂, ↓reduceDIte, i₁, r₁, i₂, r₂, j₁] using hval
            have hlt : j₁.val * x.numRounds + r₁.val < x.numResources * x.numRounds :=
              mul_add_lt_mul j₁.isLt r₁.isLt
            omega
          · set j₂ := ((sol.mem_matchedRounds_iff).1 hm₂).choose
            have hval' :
                x.numResources * x.numRounds + i₁.val * x.numRounds + (e3 i₁ ⟨r₁, hm₁⟩).val =
                j₂.val * x.numRounds + r₂.val := by
              simpa only [f, hm₁, hm₂, ↓reduceDIte, i₁, r₁, i₂, r₂, j₂] using hval
            have hlt : j₂.val * x.numRounds + r₂.val < x.numResources * x.numRounds :=
              mul_add_lt_mul j₂.isLt r₂.isLt
            omega
          · set p₁ := e3 i₁ ⟨r₁, hm₁⟩
            set p₂ := e3 i₂ ⟨r₂, hm₂⟩
            have hval' :
                x.numResources * x.numRounds + i₁.val * x.numRounds + p₁.val =
                x.numResources * x.numRounds + i₂.val * x.numRounds + p₂.val := by
              simpa only [f, hm₁, hm₂, ↓reduceDIte, i₁, r₁, i₂, r₂, p₁, p₂] using hval
            have hp₁k : p₁.val < x.numRounds := lt_of_lt_of_le p₁.isLt (Nat.sub_le _ _)
            have hp₂k : p₂.val < x.numRounds := lt_of_lt_of_le p₂.isLt (Nat.sub_le _ _)
            have hsub : i₁.val * x.numRounds + p₁.val = i₂.val * x.numRounds + p₂.val := by omega
            have hp : p₁.val = p₂.val := by
              have h1 := congrArg (· % x.numRounds) hsub
              rwa [mul_add_mod_eq hp₁k, mul_add_mod_eq hp₂k] at h1
            have hi : i₁ = i₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
            have hr : r₁ = r₂ := by
              have haux : ∀ {a b : Fin x.toMRMInstance.n} (_ : a = b)
                  (ha : r₁ ∉ sol.matchedRounds a) (hb : r₂ ∉ sol.matchedRounds b),
                  (e3 a ⟨r₁, ha⟩).val = (e3 b ⟨r₂, hb⟩).val → r₁ = r₂ := by
                rintro a _ rfl ha hb h
                exact congrArg Subtype.val ((e3 a).injective (Fin.ext h))
              exact haux hi hm₁ hm₂ hp
            apply Fin.ext
            have hdm1 := Nat.div_add_mod u₁.val x.numRounds
            have hdm2 := Nat.div_add_mod u₂.val x.numRounds
            have hi_val : u₁.val / x.numRounds = u₂.val / x.numRounds := congrArg Fin.val hi
            have hr_val : u₁.val % x.numRounds = u₂.val % x.numRounds := congrArg Fin.val hr
            rw [← hdm1, ← hdm2, hi_val, hr_val]
        let usedCols : Finset (Fin (mrmSideLen x)) := univ.image f
        let remCols : Finset (Fin (mrmSideLen x)) := univ \ usedCols
        let dummyRows : Finset (Fin (mrmSideLen x)) :=
          univ.filter fun u : Fin (mrmSideLen x) => x.agents.length * x.numRounds ≤ u.val
        have hused_card : usedCols.card = x.agents.length * x.numRounds := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        have hrem_cols_card : remCols.card = x.numResources * x.numRounds := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin,
            hused_card]
          omega
        have hdummy_card : dummyRows.card = x.numResources * x.numRounds := by
          have hbij : dummyRows.card = Fintype.card (Fin (x.numResources * x.numRounds)) := by
            rw [← Finset.card_univ]
            refine (Finset.card_bij (fun (d : Fin (x.numResources * x.numRounds)) _ =>
              (⟨x.agents.length * x.numRounds + d.val,
                by have := d.isLt; omega⟩ : Fin (mrmSideLen x))) ?_ ?_ ?_).symm
            · intro d _; simp [dummyRows]
            · intro d₁ _ d₂ _ heq
              have hv : x.agents.length * x.numRounds + d₁.val =
                  x.agents.length * x.numRounds + d₂.val := congrArg Fin.val heq
              exact Fin.ext (by omega)
            · intro u hu
              simp only [dummyRows, mem_filter, mem_univ, true_and] at hu
              have huN := u.isLt
              exact ⟨⟨u.val - x.agents.length * x.numRounds, by omega⟩, mem_univ _,
                Fin.ext (by simp; omega)⟩
          simpa using hbij
        let edummy : dummyRows ≃ remCols :=
          Finset.equivOfCardEq (by rw [hdummy_card, hrem_cols_card])
        let Mreal : Finset (Fin (mrmSideLen x) × Fin (mrmSideLen x)) :=
          univ.image fun u : Fin (x.agents.length * x.numRounds) =>
            (⟨u.val, by have := u.isLt; omega⟩, f u)
        let Mdummy : Finset (Fin (mrmSideLen x) × Fin (mrmSideLen x)) :=
          dummyRows.attach.image fun u => (u.1, (edummy u).1)
        have hdisj : Disjoint Mreal Mdummy := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨u, _, rfl⟩ := mem_image.1 h1
          obtain ⟨d, _, hd⟩ := mem_image.1 h2
          have hlt := u.isLt
          have hge : x.agents.length * x.numRounds ≤ d.1.val := (mem_filter.1 d.2).2
          have heq : d.1.val = u.val :=
            congrArg (fun p : Fin (mrmSideLen x) × Fin (mrmSideLen x) => p.1.val) hd
          omega
        refine ⟨Mreal ∪ Mdummy, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro e he
          rcases mem_union.1 he with h1 | h2
          · obtain ⟨u, _, rfl⟩ := mem_image.1 h1
            exact hf_edge u
          · obtain ⟨d, _, rfl⟩ := mem_image.1 h2
            rw [BipartitePerfectMatching.graph, mrmToBPM_adj x hwf d.1.isLt (edummy d).1.isLt,
              mrmBpmEntry]
            have hge : x.agents.length * x.numRounds ≤ d.1.val := (mem_filter.1 d.2).2
            simp only [hge, decide_true, ↓reduceIte]
        · intro a b₁ b₂ h1 h2
          rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
          · obtain ⟨u₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨u₂, _, he₂⟩ := mem_image.1 h2
            have hu : u₁ = u₂ := Fin.ext
              ((congrArg Fin.val (Prod.mk.inj he₁).1).trans
                (congrArg Fin.val (Prod.mk.inj he₂).1).symm)
            rw [← (Prod.mk.inj he₁).2, ← (Prod.mk.inj he₂).2, hu]
          · obtain ⟨u₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨d₂, _, he₂⟩ := mem_image.1 h2
            have hu₁ := u₁.isLt
            have h1' : u₁.val = a.val := congrArg Fin.val (Prod.mk.inj he₁).1
            have h2' : d₂.1.val = a.val := congrArg Fin.val (Prod.mk.inj he₂).1
            have hge : x.agents.length * x.numRounds ≤ d₂.1.val := (mem_filter.1 d₂.2).2
            omega
          · obtain ⟨d₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨u₂, _, he₂⟩ := mem_image.1 h2
            have hu₂ := u₂.isLt
            have h1' : d₁.1.val = a.val := congrArg Fin.val (Prod.mk.inj he₁).1
            have h2' : u₂.val = a.val := congrArg Fin.val (Prod.mk.inj he₂).1
            have hge : x.agents.length * x.numRounds ≤ d₁.1.val := (mem_filter.1 d₁.2).2
            omega
          · obtain ⟨d₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨d₂, _, he₂⟩ := mem_image.1 h2
            have hd : d₁ = d₂ :=
              Subtype.ext ((Prod.mk.inj he₁).1.trans (Prod.mk.inj he₂).1.symm)
            rw [← (Prod.mk.inj he₁).2, ← (Prod.mk.inj he₂).2, hd]
        · intro a₁ a₂ b h1 h2
          rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
          · obtain ⟨u₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨u₂, _, he₂⟩ := mem_image.1 h2
            have hu : u₁ = u₂ := hf_inj ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm)
            exact Fin.ext ((congrArg Fin.val (Prod.mk.inj he₁).1).symm.trans
              (by rw [hu]; exact congrArg Fin.val (Prod.mk.inj he₂).1))
          · obtain ⟨u₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨d₂, _, he₂⟩ := mem_image.1 h2
            have hmem : b ∈ usedCols :=
              (Prod.mk.inj he₁).2 ▸ mem_image.2 ⟨u₁, mem_univ _, rfl⟩
            have hnot : b ∉ usedCols := (mem_sdiff.1 ((Prod.mk.inj he₂).2 ▸ (edummy d₂).2)).2
            exact absurd hmem hnot
          · obtain ⟨d₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨u₂, _, he₂⟩ := mem_image.1 h2
            have hmem : b ∈ usedCols :=
              (Prod.mk.inj he₂).2 ▸ mem_image.2 ⟨u₂, mem_univ _, rfl⟩
            have hnot : b ∉ usedCols := (mem_sdiff.1 ((Prod.mk.inj he₁).2 ▸ (edummy d₁).2)).2
            exact absurd hmem hnot
          · obtain ⟨d₁, _, he₁⟩ := mem_image.1 h1
            obtain ⟨d₂, _, he₂⟩ := mem_image.1 h2
            have heq : edummy d₁ = edummy d₂ :=
              Subtype.ext ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm)
            have hd : d₁ = d₂ := edummy.injective heq
            rw [← (Prod.mk.inj he₁).1, ← (Prod.mk.inj he₂).1, hd]
        · rw [Finset.card_union_of_disjoint hdisj]
          have hc1 : Mreal.card = x.agents.length * x.numRounds := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro u₁ _ u₂ _ heq
              have hv : u₁.val = u₂.val :=
                congrArg (Fin.val : Fin (mrmSideLen x) → ℕ) (Prod.mk.inj heq).1
              exact Fin.ext hv
          have hc2 : Mdummy.card = x.numResources * x.numRounds := by
            rw [Finset.card_image_of_injOn, Finset.card_attach, hdummy_card]
            intro d₁ _ d₂ _ heq
            exact Subtype.ext (Prod.mk.inj heq).1
          rw [hc1, hc2, hN_eq]
  · -- Not well-formed: `mrmToBPM x = [false, false]` has length 2 (not a square)
    have hnotwf : ¬ x.IsWellFormed := fun h => hwf ((x.isWellFormedBool_eq_true_iff).2 h)
    have hfalse : x.isWellFormedBool = false := Bool.eq_false_iff.2 hwf
    have hno : ¬ ∃ q : ℕ, q * q = 2 := by
      rintro ⟨q, hq⟩
      rcases q with _ | _ | _ <;> nlinarith
    rw [mem_MRMLang_iff]
    refine ⟨fun hmem => absurd ?_ hno, fun h => absurd h.1 hnotwf⟩
    obtain ⟨q, hq, _⟩ := BipartitePerfectMatching.mem_iff.1 hmem
    simp only [mrmToBPM, hfalse, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hq
    exact ⟨q, hq⟩

/-- `isWellFormedBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime RawMRMInstance.isWellFormedBool encRawMRMInstance encBool := by
  unfold RawMRMInstance.isWellFormedBool RawMRMInstance.validRoundCount
  fun_prop

private theorem computableInPolyTime_mrmSideLen :
    ComputableInPolyTime mrmSideLen encRawMRMInstance encUnary := by
  unfold mrmSideLen
  fun_prop

private theorem computableInPolyTime_mrmBpmEntry :
    ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => mrmBpmEntry p.1 p.2.1 p.2.2)
      (encPair encRawMRMInstance (encPair encUnary encUnary)) encBool := by
  let encIn := encPair encRawMRMInstance (encPair encUnary encUnary)
  have hcond1 : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => decide (p.1.agents.length * p.1.numRounds ≤ p.2.1))
      encIn encBool := by
    dsimp only [encIn]; fun_prop
  have hcond2 : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => decide (p.2.2 < p.1.numResources * p.1.numRounds))
      encIn encBool := by
    dsimp only [encIn]; fun_prop
  have hi : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.1 / p.1.numRounds)
      encIn encUnary := by
    dsimp only [encIn]; fun_prop
  have hr : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.1 % p.1.numRounds)
      encIn encUnary := by
    dsimp only [encIn]; fun_prop
  have hag : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0))
      encIn (encPair (encList encUnary) encUnary) :=
    listGetDWithInput (by dsimp only [encIn]; fun_prop) hi ([], 0)
  have ht1 : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        decide (p.2.1 % p.1.numRounds = p.2.2 % p.1.numRounds) &&
        decide (p.2.1 % p.1.numRounds ∈ (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).1) &&
        decide ((p.2.1 / p.1.numRounds, p.2.2 / p.1.numRounds) ∈ p.1.edges))
      encIn encBool := by
    have h1 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide (p.2.1 % p.1.numRounds = p.2.2 % p.1.numRounds))
        encIn encBool := by dsimp only [encIn]; fun_prop
    have h2 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide (p.2.1 % p.1.numRounds ∈ (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).1))
        encIn encBool :=
      decide_mem (hag.fst') hr
    have h3 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide ((p.2.1 / p.1.numRounds, p.2.2 / p.1.numRounds) ∈ p.1.edges))
        encIn encBool := by
      have hj : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.2 / p.1.numRounds)
          encIn encUnary := by dsimp only [encIn]; fun_prop
      exact decide_mem (by dsimp only [encIn]; fun_prop) (hi.prod hj)
    dsimp only [encIn]; fun_prop
  have ht3 : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        decide (p.2.1 / p.1.numRounds =
          (p.2.2 - p.1.numResources * p.1.numRounds) / p.1.numRounds) &&
        decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds <
          p.1.numRounds - (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).2))
      encIn encBool := by
    have hv' : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.2 - p.1.numResources * p.1.numRounds)
        encIn encUnary := by dsimp only [encIn]; fun_prop
    have h1 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide (p.2.1 / p.1.numRounds =
            (p.2.2 - p.1.numResources * p.1.numRounds) / p.1.numRounds))
        encIn encBool := by dsimp only [encIn]; fun_prop
    have h2 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds <
            p.1.numRounds - (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).2))
        encIn encBool := by
      have hrho := hag.snd'
      dsimp only [encIn]; fun_prop
    dsimp only [encIn]; fun_prop
  have hinner := ite' hcond2 ht1 ht3
  have houter := ite' hcond1 (const true) hinner
  simpa only [mrmBpmEntry] using houter

/-- The reduction `mrmToBPM` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mrmToBPM :
    ComputableInPolyTime mrmToBPM encRawMRMInstance encBits := by
  have hside := computableInPolyTime_mrmSideLen
  have hentry := computableInPolyTime_mrmBpmEntry
  have hlist : ComputableInPolyTime mrmToBPM encRawMRMInstance (encList encBool) := by
    have hrow : ComputableInPolyTime
        (fun p : RawMRMInstance × ℕ =>
          (List.range (mrmSideLen p.1)).map fun v => mrmBpmEntry p.1 p.2 v)
        (encPair encRawMRMInstance encUnary) (encList encBool) := by
      fun_prop
    unfold mrmToBPM
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `MRMLang` reduces in polynomial time to `Cslib.Complexity.BipartitePerfectMatching`. -/
theorem polyTimeReducible_MRM_BPM :
    PolyTimeReducible encRawMRMInstance encBits MRMLang BipartitePerfectMatching :=
  ⟨mrmToBPM, computableInPolyTime_mrmToBPM, fun x => (mrmToBPM_mem_iff x).symm⟩

/-- **Proposition 4.8 (`pro:mrm_solution`, `main.tex:1200-1236`)**: The Multi-Round Matching (`MRM`)
problem can be solved in polynomial time (`MRMLang ∈ Cslib.Complexity.P encRawMRMInstance`). -/
theorem MRMLang_mem_P : MRMLang ∈ P encRawMRMInstance :=
  polyTimeReducible_MRM_BPM.mem_P BipartitePerfectMatching.mem_P

end Papers.arxiv_2211_17199
