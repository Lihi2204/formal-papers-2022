module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Simple-Graph 3-Path Subdivision Gadget (Remark 2)

This module defines the simple bipartite 3-path subdivision graph from Remark 2
(`parts/introduction.tex:48-56`) and proves the 1-to-1 correspondence between its odd-red
perfect matchings and `OddRedMatching n`.

## Main definitions

* `Papers.arxiv_2211_09106.SimpleGadgetEdge`: edges `(e, s) : Edge n × Fin 3` of the
  3-path subdivision graph.
* `Papers.arxiv_2211_09106.SimpleGadgetEdge.endpoints`: bipartite endpoints in
  `(Fin n ⊕ Edge n) × (Fin n ⊕ Edge n)`.
* `Papers.arxiv_2211_09106.SimpleGadgetEdge.color`: edge color (`red` only on `(e, 0)` when
  `e.c = .red`, `blue` otherwise).
* `Papers.arxiv_2211_09106.IsSimpleGadgetPM`, `simpleGadgetRedCount`,
  `SimpleGadgetOddRedMatching`, `simpleGadgetCharVec`: perfect matchings and odd-red perfect
  matchings of the simple 3-path subdivision graph and their characteristic vectors.
* `Papers.arxiv_2211_09106.gadgetEdgeSet`, `gadgetCharVec`: the simple-graph matching and
  characteristic vector induced by `M : PerfectMatching n`.

## Main results

* `Papers.arxiv_2211_09106.SimpleGadgetEdge.endpoints_injective`: the 3-path subdivision
  graph has no parallel edges.
* `Papers.arxiv_2211_09106.exists_perfectMatching_of_isSimpleGadgetPM`: every perfect matching
  of the simple gadget arises as `gadgetEdgeSet M` for some `M : PerfectMatching n`.
* `Papers.arxiv_2211_09106.range_simpleGadgetCharVec_eq`: the characteristic vectors of odd-red
  perfect matchings of the simple gadget match `Set.range (gadgetCharVec ∘ Subtype.val)`.
-/

public section

namespace Papers.arxiv_2211_09106

open Finset

/-- Helper case split on `Fin 3`. -/
private theorem fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  fin_cases s <;> simp

/-- Edges of the simple bipartite 3-path subdivision gadget (`parts/introduction.tex:48-55`):
each colored edge `e = (u, v, c)` of `G_n` is replaced by the 3-edge path
`(u, x_e)` (`slot = 0`), `(y_e, x_e)` (`slot = 1`), `(y_e, v)` (`slot = 2`). -/
abbrev SimpleGadgetEdge (n : ℕ) : Type := Edge n × Fin 3

/-- Bipartite endpoints `(left ∈ U ⊕ Edge n, right ∈ V ⊕ Edge n)` of each edge in the simple
3-path gadget (`parts/introduction.tex:48-50`). -/
def SimpleGadgetEdge.endpoints {n : ℕ} (ge : SimpleGadgetEdge n) :
    (Fin n ⊕ Edge n) × (Fin n ⊕ Edge n) :=
  match ge.2 with
  | ⟨0, _⟩ => (.inl ge.1.u, .inr ge.1)
  | ⟨1, _⟩ => (.inr ge.1, .inr ge.1)
  | ⟨2, _⟩ => (.inr ge.1, .inl ge.1.v)

/-- The 3-path subdivision graph is a simple bipartite graph (no parallel edges). -/
theorem SimpleGadgetEdge.endpoints_injective (n : ℕ) :
    Function.Injective (SimpleGadgetEdge.endpoints (n := n)) := by
  rintro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
  fin_cases s₁ <;> fin_cases s₂
  · simp only [SimpleGadgetEdge.endpoints, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.2 rfl
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp only [SimpleGadgetEdge.endpoints, Prod.mk.injEq, Sum.inr.injEq, and_self] at h
    exact Prod.ext h rfl
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp only [SimpleGadgetEdge.endpoints, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 rfl

/-- Edge color in the simple 3-path gadget (`parts/introduction.tex:49`):
only `(u, x_e)` for a red edge `e` is red; all other edges are blue. -/
def SimpleGadgetEdge.color {n : ℕ} (ge : SimpleGadgetEdge n) : Color :=
  if ge.2 = 0 ∧ ge.1.c = .red then .red else .blue

/-- A subset of edges `S : Finset (SimpleGadgetEdge n)` is a perfect matching of the simple
3-path subdivision graph iff every left vertex `a : Fin n ⊕ Edge n` and every right vertex
`b : Fin n ⊕ Edge n` is incident to a unique edge in `S` via `SimpleGadgetEdge.endpoints`. -/
def IsSimpleGadgetPM {n : ℕ} (S : Finset (SimpleGadgetEdge n)) : Prop :=
  (∀ a : Fin n ⊕ Edge n, (S.filter fun ge ↦ ge.endpoints.1 = a).card = 1) ∧
  (∀ b : Fin n ⊕ Edge n, (S.filter fun ge ↦ ge.endpoints.2 = b).card = 1)

/-- Number of red edges in an edge subset `S` of the simple 3-path gadget, counted via
`SimpleGadgetEdge.color`. -/
def simpleGadgetRedCount {n : ℕ} (S : Finset (SimpleGadgetEdge n)) : ℕ :=
  (S.filter fun ge ↦ ge.color = .red).card

/-- An odd-red perfect matching of the simple 3-path subdivision graph. -/
abbrev SimpleGadgetOddRedMatching (n : ℕ) : Type :=
  { S : Finset (SimpleGadgetEdge n) // IsSimpleGadgetPM S ∧ Odd (simpleGadgetRedCount S) }

/-- Characteristic vector `χ^S ∈ ℝ^{SimpleGadgetEdge n}` of an edge subset `S` of the simple
3-path subdivision graph. -/
def simpleGadgetCharVec {n : ℕ} (S : Finset (SimpleGadgetEdge n)) : SimpleGadgetEdge n → ℝ :=
  fun ge ↦ if ge ∈ S then 1 else 0

/-- Characteristic vector of the simple-graph perfect matching corresponding to `M`
(`parts/introduction.tex:50-54`): `(e, 0)` and `(e, 2)` take `χ^M_e`, and `(e, 1)` takes
`1 - χ^M_e`. -/
def gadgetCharVec {n : ℕ} (M : PerfectMatching n) : SimpleGadgetEdge n → ℝ :=
  fun ge ↦
    match ge.2 with
    | ⟨0, _⟩ => M.charVec ge.1
    | ⟨1, _⟩ => 1 - M.charVec ge.1
    | ⟨2, _⟩ => M.charVec ge.1

/-- Evaluation of `gadgetCharVec M` at slot `0`. -/
@[simp] theorem gadgetCharVec_zero {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    gadgetCharVec M (e, 0) = M.charVec e := by rfl

/-- Evaluation of `gadgetCharVec M` at slot `1`. -/
@[simp] theorem gadgetCharVec_one {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    gadgetCharVec M (e, 1) = 1 - M.charVec e := by rfl

/-- Evaluation of `gadgetCharVec M` at slot `2`. -/
@[simp] theorem gadgetCharVec_two {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    gadgetCharVec M (e, 2) = M.charVec e := by rfl

/-- Evaluation formula for `gadgetCharVec M`. -/
theorem gadgetCharVec_apply {n : ℕ} (M : PerfectMatching n) (ge : SimpleGadgetEdge n) :
    gadgetCharVec M ge =
      match ge.2 with
      | ⟨0, _⟩ => M.charVec ge.1
      | ⟨1, _⟩ => 1 - M.charVec ge.1
      | ⟨2, _⟩ => M.charVec ge.1 := by rfl

/-- Edge set in the simple 3-path subdivision graph corresponding to `M : PerfectMatching n`
(`parts/introduction.tex:50-54`). -/
def gadgetEdgeSet {n : ℕ} (M : PerfectMatching n) : Finset (SimpleGadgetEdge n) :=
  Finset.univ.filter fun ge ↦
    if ge.2 = 1 then ¬ M.memEdge ge.1 else M.memEdge ge.1

/-- Membership of `(e, 0)` in `gadgetEdgeSet M`. -/
private theorem mem_gadgetEdgeSet_zero {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    (e, 0) ∈ gadgetEdgeSet M ↔ M.memEdge e := by
  simp [gadgetEdgeSet]

/-- Membership of `(e, 1)` in `gadgetEdgeSet M`. -/
private theorem mem_gadgetEdgeSet_one {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    (e, 1) ∈ gadgetEdgeSet M ↔ ¬ M.memEdge e := by
  simp [gadgetEdgeSet]

/-- Membership of `(e, 2)` in `gadgetEdgeSet M`. -/
private theorem mem_gadgetEdgeSet_two {n : ℕ} (M : PerfectMatching n) (e : Edge n) :
    (e, 2) ∈ gadgetEdgeSet M ↔ M.memEdge e := by
  simp [gadgetEdgeSet]

/-- The characteristic vector of `gadgetEdgeSet M` equals `gadgetCharVec M`. -/
theorem simpleGadgetCharVec_gadgetEdgeSet {n : ℕ} (M : PerfectMatching n) :
    simpleGadgetCharVec (gadgetEdgeSet M) = gadgetCharVec M := by
  ext ⟨e, s⟩
  rcases fin3_cases s with rfl | rfl | rfl
  · simp [simpleGadgetCharVec, gadgetCharVec, mem_gadgetEdgeSet_zero,
      PerfectMatching.charVec_eq_ite]
  · simp only [simpleGadgetCharVec, gadgetCharVec, mem_gadgetEdgeSet_one,
      PerfectMatching.charVec_eq_ite]
    split_ifs <;> norm_num
  · simp [simpleGadgetCharVec, gadgetCharVec, mem_gadgetEdgeSet_two,
      PerfectMatching.charVec_eq_ite]

/-- For every `M : PerfectMatching n`, `gadgetEdgeSet M` is a perfect matching of the simple
3-path subdivision graph. -/
theorem isSimpleGadgetPM_gadgetEdgeSet {n : ℕ} (M : PerfectMatching n) :
    IsSimpleGadgetPM (gadgetEdgeSet M) := by
  constructor
  · rintro (u | e)
    · have hEq : ((gadgetEdgeSet M).filter fun ge ↦ ge.endpoints.1 = .inl u) =
          {(M.edge u, 0)} := by
        ext ⟨e', s⟩
        rcases fin3_cases s with rfl | rfl | rfl <;> rw [Finset.mem_filter]
        · simp only [mem_gadgetEdgeSet_zero, SimpleGadgetEdge.endpoints,
            Sum.inl.injEq, Finset.mem_singleton, Prod.mk.injEq, and_true]
          constructor
          · rintro ⟨hm, rfl⟩
            exact (M.memEdge_iff_eq_edge e').mp hm
          · rintro rfl
            exact ⟨M.memEdge_edge u, M.edge_u u⟩
        · simp [SimpleGadgetEdge.endpoints]
        · simp [SimpleGadgetEdge.endpoints]
      rw [hEq, Finset.card_singleton]
    · have hEq : ((gadgetEdgeSet M).filter fun ge ↦ ge.endpoints.1 = .inr e) =
          {if M.memEdge e then (e, 2) else (e, 1)} := by
        ext ⟨e', s⟩
        rcases fin3_cases s with rfl | rfl | rfl <;> rw [Finset.mem_filter]
        · split_ifs <;> simp [SimpleGadgetEdge.endpoints]
        · by_cases hmem : M.memEdge e
          · simp only [mem_gadgetEdgeSet_one, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hnot, rfl⟩; exact absurd hmem hnot
            · rintro ⟨_, h12⟩; exact absurd h12 (by decide)
          · simp only [mem_gadgetEdgeSet_one, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
        · by_cases hmem : M.memEdge e
          · simp only [mem_gadgetEdgeSet_two, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
          · simp only [mem_gadgetEdgeSet_two, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hm, rfl⟩; exact absurd hm hmem
            · rintro ⟨_, h21⟩; exact absurd h21 (by decide)
      rw [hEq, Finset.card_singleton]
  · rintro (v | e)
    · have hEq : ((gadgetEdgeSet M).filter fun ge ↦ ge.endpoints.2 = .inl v) =
          {(M.edge (M.perm.symm v), 2)} := by
        ext ⟨e', s⟩
        rcases fin3_cases s with rfl | rfl | rfl <;> rw [Finset.mem_filter]
        · simp [SimpleGadgetEdge.endpoints]
        · simp [SimpleGadgetEdge.endpoints]
        · simp only [mem_gadgetEdgeSet_two, SimpleGadgetEdge.endpoints,
            Sum.inl.injEq, Finset.mem_singleton, Prod.mk.injEq, and_true]
          constructor
          · rintro ⟨hm, hv⟩
            have hm' := (M.memEdge_iff e').mp hm
            have heq := (M.memEdge_iff_eq_edge e').mp hm
            have hu : e'.u = M.perm.symm v := by
              rw [← hv, ← hm'.1, Equiv.symm_apply_apply]
            simpa [hu] using heq
          · rintro rfl
            exact ⟨M.memEdge_edge _, by simp⟩
      rw [hEq, Finset.card_singleton]
    · have hEq : ((gadgetEdgeSet M).filter fun ge ↦ ge.endpoints.2 = .inr e) =
          {if M.memEdge e then (e, 0) else (e, 1)} := by
        ext ⟨e', s⟩
        rcases fin3_cases s with rfl | rfl | rfl <;> rw [Finset.mem_filter]
        · by_cases hmem : M.memEdge e
          · simp only [mem_gadgetEdgeSet_zero, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
          · simp only [mem_gadgetEdgeSet_zero, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hm, rfl⟩; exact absurd hm hmem
            · rintro ⟨_, h01⟩; exact absurd h01 (by decide)
        · by_cases hmem : M.memEdge e
          · simp only [mem_gadgetEdgeSet_one, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hnot, rfl⟩; exact absurd hmem hnot
            · rintro ⟨_, h10⟩; exact absurd h10 (by decide)
          · simp only [mem_gadgetEdgeSet_one, SimpleGadgetEdge.endpoints,
              Sum.inr.injEq, hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
        · split_ifs <;> simp [SimpleGadgetEdge.endpoints]
      rw [hEq, Finset.card_singleton]

/-- The number of red edges in `gadgetEdgeSet M` equals `M.redCount`. -/
theorem simpleGadgetRedCount_gadgetEdgeSet {n : ℕ} (M : PerfectMatching n) :
    simpleGadgetRedCount (gadgetEdgeSet M) = M.redCount := by
  rw [simpleGadgetRedCount, PerfectMatching.redCount_eq_card]
  refine Finset.card_bij (fun ge _ ↦ ge.1.u) ?_ ?_ ?_
  · rintro ⟨e, s⟩ hge
    rw [Finset.mem_filter] at hge
    simp only [SimpleGadgetEdge.color] at hge
    have hs0 : s = 0 := by
      by_contra hne
      have hc := hge.2
      simp [hne] at hc
    subst hs0
    have hc : e.c = .red := by
      by_contra hne
      have hcol := hge.2
      simp [hne] at hcol
    have hm := (M.memEdge_iff e).mp ((mem_gadgetEdgeSet_zero M e).mp hge.1)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hm.2, hc]⟩
  · rintro ⟨e₁, s₁⟩ h₁ ⟨e₂, s₂⟩ h₂ hu
    rw [Finset.mem_filter] at h₁ h₂
    simp only [SimpleGadgetEdge.color] at h₁ h₂
    have hs₁ : s₁ = 0 := by
      by_contra hne; have hcol := h₁.2; simp [hne] at hcol
    have hs₂ : s₂ = 0 := by
      by_contra hne; have hcol := h₂.2; simp [hne] at hcol
    subst hs₁; subst hs₂
    have hm₁ := (M.memEdge_iff_eq_edge e₁).mp ((mem_gadgetEdgeSet_zero M e₁).mp h₁.1)
    have hm₂ := (M.memEdge_iff_eq_edge e₂).mp ((mem_gadgetEdgeSet_zero M e₂).mp h₂.1)
    dsimp only at hu
    have heq : e₁ = e₂ := by rw [hm₁, hm₂, hu]
    rw [heq]
  · intro u hu
    have hc : M.color u = .red := (Finset.mem_filter.mp hu).2
    refine ⟨(M.edge u, 0), Finset.mem_filter.mpr ⟨(mem_gadgetEdgeSet_zero M _).mpr
      (M.memEdge_edge u), ?_⟩, M.edge_u u⟩
    simp [SimpleGadgetEdge.color, hc]

/-- In any perfect matching `S` of the simple 3-path gadget, `(e, 1) ∈ S ↔ (e, 2) ∉ S`. -/
private theorem gadget_slot1_iff_not_slot2 {n : ℕ} {S : Finset (SimpleGadgetEdge n)}
    (hS : IsSimpleGadgetPM S) (e : Edge n) :
    (e, 1) ∈ S ↔ (e, 2) ∉ S := by
  let F := S.filter fun ge ↦ ge.endpoints.1 = .inr e
  have hcard : F.card = 1 := hS.1 (.inr e)
  have hsub : ∀ ge ∈ F, ge = (e, 1) ∨ ge = (e, 2) := by
    rintro ⟨e', s⟩ hge
    have hmem := (Finset.mem_filter.mp hge).2
    rcases fin3_cases s with rfl | rfl | rfl
    · simp [SimpleGadgetEdge.endpoints] at hmem
    · simp only [SimpleGadgetEdge.endpoints, Sum.inr.injEq] at hmem
      left; exact Prod.ext hmem rfl
    · simp only [SimpleGadgetEdge.endpoints, Sum.inr.injEq] at hmem
      right; exact Prod.ext hmem rfl
  constructor
  · intro h1 h2
    have h1F : (e, 1) ∈ F := Finset.mem_filter.mpr ⟨h1, rfl⟩
    have h2F : (e, 2) ∈ F := Finset.mem_filter.mpr ⟨h2, rfl⟩
    have hne : (e, (1 : Fin 3)) ≠ (e, 2) :=
      fun h ↦ absurd (congrArg Prod.snd h) (by decide : (1 : Fin 3) ≠ 2)
    have hle : ({(e, 1), (e, 2)} : Finset (SimpleGadgetEdge n)).card ≤ F.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h1F, Finset.singleton_subset_iff.mpr h2F⟩)
    rw [Finset.card_pair hne, hcard] at hle
    omega
  · intro hnot2
    by_contra hnot1
    have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ge hge
      rcases hsub ge hge with rfl | rfl
      · exact hnot1 (Finset.mem_filter.mp hge).1
      · exact hnot2 (Finset.mem_filter.mp hge).1
    rw [hF_empty, Finset.card_empty] at hcard
    omega

/-- In any perfect matching `S` of the simple 3-path gadget, `(e, 0) ∈ S ↔ (e, 1) ∉ S`. -/
private theorem gadget_slot0_iff_not_slot1 {n : ℕ} {S : Finset (SimpleGadgetEdge n)}
    (hS : IsSimpleGadgetPM S) (e : Edge n) :
    (e, 0) ∈ S ↔ (e, 1) ∉ S := by
  let F := S.filter fun ge ↦ ge.endpoints.2 = .inr e
  have hcard : F.card = 1 := hS.2 (.inr e)
  have hsub : ∀ ge ∈ F, ge = (e, 0) ∨ ge = (e, 1) := by
    rintro ⟨e', s⟩ hge
    have hmem := (Finset.mem_filter.mp hge).2
    rcases fin3_cases s with rfl | rfl | rfl
    · simp only [SimpleGadgetEdge.endpoints, Sum.inr.injEq] at hmem
      left; exact Prod.ext hmem rfl
    · simp only [SimpleGadgetEdge.endpoints, Sum.inr.injEq] at hmem
      right; exact Prod.ext hmem rfl
    · simp [SimpleGadgetEdge.endpoints] at hmem
  constructor
  · intro h0 h1
    have h0F : (e, 0) ∈ F := Finset.mem_filter.mpr ⟨h0, rfl⟩
    have h1F : (e, 1) ∈ F := Finset.mem_filter.mpr ⟨h1, rfl⟩
    have hne : (e, (0 : Fin 3)) ≠ (e, 1) :=
      fun h ↦ absurd (congrArg Prod.snd h) (by decide : (0 : Fin 3) ≠ 1)
    have hle : ({(e, 0), (e, 1)} : Finset (SimpleGadgetEdge n)).card ≤ F.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0F, Finset.singleton_subset_iff.mpr h1F⟩)
    rw [Finset.card_pair hne, hcard] at hle
    omega
  · intro hnot1
    by_contra hnot0
    have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ge hge
      rcases hsub ge hge with rfl | rfl
      · exact hnot0 (Finset.mem_filter.mp hge).1
      · exact hnot1 (Finset.mem_filter.mp hge).1
    rw [hF_empty, Finset.card_empty] at hcard
    omega

/-- In any perfect matching `S` of the simple 3-path gadget, `(e, 0) ∈ S ↔ (e, 2) ∈ S`. -/
private theorem gadget_slot0_iff_slot2 {n : ℕ} {S : Finset (SimpleGadgetEdge n)}
    (hS : IsSimpleGadgetPM S) (e : Edge n) :
    (e, 0) ∈ S ↔ (e, 2) ∈ S := by
  rw [gadget_slot0_iff_not_slot1 hS e, gadget_slot1_iff_not_slot2 hS e, not_not]

/-- Every perfect matching `S` of the simple 3-path subdivision graph arises as `gadgetEdgeSet M`
for a perfect matching `M : PerfectMatching n` (`parts/introduction.tex:50-55`). -/
theorem exists_perfectMatching_of_isSimpleGadgetPM {n : ℕ} {S : Finset (SimpleGadgetEdge n)}
    (hS : IsSimpleGadgetPM S) :
    ∃ M : PerfectMatching n, S = gadgetEdgeSet M := by
  have hex : ∀ u : Fin n, ∃ e : Edge n, e.u = u ∧ (e, 0) ∈ S := by
    intro u
    rcases Finset.card_eq_one.mp (hS.1 (.inl u)) with ⟨ge, hge⟩
    have hmem : ge ∈ S.filter fun ge' ↦ ge'.endpoints.1 = .inl u := by
      rw [hge]; exact Finset.mem_singleton_self ge
    rcases Finset.mem_filter.mp hmem with ⟨hgeS, hge_end⟩
    rcases ge with ⟨e, s⟩
    rcases fin3_cases s with rfl | rfl | rfl
    · simp only [SimpleGadgetEdge.endpoints, Sum.inl.injEq] at hge_end
      exact ⟨e, hge_end, hgeS⟩
    · simp [SimpleGadgetEdge.endpoints] at hge_end
    · simp [SimpleGadgetEdge.endpoints] at hge_end
  choose eOf he_u he_mem using hex
  have huniq_u : ∀ e : Edge n, (e, 0) ∈ S → e = eOf e.u := by
    intro e heS
    rcases Finset.card_eq_one.mp (hS.1 (.inl e.u)) with ⟨ge, hge⟩
    have h1 : (e, 0) ∈ S.filter fun ge' ↦ ge'.endpoints.1 = .inl e.u :=
      Finset.mem_filter.mpr ⟨heS, rfl⟩
    have h2 : (eOf e.u, 0) ∈ S.filter fun ge' ↦ ge'.endpoints.1 = .inl e.u :=
      Finset.mem_filter.mpr ⟨he_mem e.u, by simp [SimpleGadgetEdge.endpoints, he_u e.u]⟩
    rw [hge, Finset.mem_singleton] at h1 h2
    exact congrArg Prod.fst (h1.trans h2.symm)
  let f : Fin n → Fin n := fun u ↦ (eOf u).v
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hfv
    let v : Fin n := f u₁
    have h2_1 : (eOf u₁, 2) ∈ S := (gadget_slot0_iff_slot2 hS _).mp (he_mem u₁)
    have h2_2 : (eOf u₂, 2) ∈ S := (gadget_slot0_iff_slot2 hS _).mp (he_mem u₂)
    rcases Finset.card_eq_one.mp (hS.2 (.inl v)) with ⟨ge, hge⟩
    have hmem1 : (eOf u₁, 2) ∈ S.filter fun ge' ↦ ge'.endpoints.2 = .inl v :=
      Finset.mem_filter.mpr ⟨h2_1, rfl⟩
    have hmem2 : (eOf u₂, 2) ∈ S.filter fun ge' ↦ ge'.endpoints.2 = .inl v :=
      Finset.mem_filter.mpr ⟨h2_2, by simp [SimpleGadgetEdge.endpoints, v, ← hfv, f]⟩
    rw [hge, Finset.mem_singleton] at hmem1 hmem2
    have heq : eOf u₁ = eOf u₂ := congrArg Prod.fst (hmem1.trans hmem2.symm)
    have hu_eq := congrArg Edge.u heq
    rw [he_u u₁, he_u u₂] at hu_eq
    exact hu_eq
  let perm : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let M : PerfectMatching n := ⟨perm, fun u ↦ (eOf u).c⟩
  have hmem0_iff : ∀ e : Edge n, (e, 0) ∈ S ↔ M.memEdge e := by
    intro e
    rw [M.memEdge_iff]
    constructor
    · intro heS
      have heq := huniq_u e heS
      refine ⟨?_, ?_⟩
      · change f e.u = e.v
        dsimp only [f]
        rw [← heq]
      · change (eOf e.u).c = e.c
        rw [← heq]
    · rintro ⟨hv, hc⟩
      have heq : e = eOf e.u := Edge.ext (he_u e.u).symm hv.symm hc.symm
      rw [heq]
      exact he_mem e.u
  refine ⟨M, ?_⟩
  ext ⟨e, s⟩
  rcases fin3_cases s with rfl | rfl | rfl
  · rw [mem_gadgetEdgeSet_zero]
    exact hmem0_iff e
  · rw [mem_gadgetEdgeSet_one, ← hmem0_iff e, gadget_slot0_iff_not_slot1 hS e, not_not]
  · rw [mem_gadgetEdgeSet_two, ← hmem0_iff e, gadget_slot0_iff_slot2 hS e]

/-- The set of characteristic vectors of all odd-red perfect matchings of the simple 3-path
subdivision graph equals `Set.range (fun M : OddRedMatching n ↦ gadgetCharVec M.1)`
(`parts/introduction.tex:50-55`). -/
theorem range_simpleGadgetCharVec_eq (n : ℕ) :
    (Set.range fun S : SimpleGadgetOddRedMatching n ↦ simpleGadgetCharVec S.1) =
      Set.range fun M : OddRedMatching n ↦ gadgetCharVec M.1 := by
  ext y
  constructor
  · rintro ⟨⟨S, hPM, hOdd⟩, rfl⟩
    rcases exists_perfectMatching_of_isSimpleGadgetPM hPM with ⟨M, rfl⟩
    have hM_odd : M.IsOddRed := by
      rw [PerfectMatching.isOddRed_iff, ← simpleGadgetRedCount_gadgetEdgeSet M]
      exact hOdd
    exact ⟨⟨M, hM_odd⟩, (simpleGadgetCharVec_gadgetEdgeSet M).symm⟩
  · rintro ⟨⟨M, hOdd⟩, rfl⟩
    have hS_odd : Odd (simpleGadgetRedCount (gadgetEdgeSet M)) := by
      rw [simpleGadgetRedCount_gadgetEdgeSet]
      exact (PerfectMatching.isOddRed_iff M).mp hOdd
    exact ⟨⟨gadgetEdgeSet M, isSimpleGadgetPM_gadgetEdgeSet M, hS_odd⟩,
      simpleGadgetCharVec_gadgetEdgeSet M⟩

end Papers.arxiv_2211_09106
