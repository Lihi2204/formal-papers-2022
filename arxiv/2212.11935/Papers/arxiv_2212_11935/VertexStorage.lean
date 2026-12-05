module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alif Ahmed, Farzana Ahmed Siddique, Kevin
   Skadron, "GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
   and Analysis", arXiv:2212.11935, https://arxiv.org/abs/2212.11935. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11935.OpenAddrTable
public import Papers.arxiv_2212_11935.Thresholds
import Mathlib.Tactic.Linarith

/-!
# GraphTango Per-Vertex Three-Tier Storage and Compaction

This module formalizes the single-vertex three-tier storage format (`Type1`, `Type2`, `Type3`),
swap-with-last compaction, index hash-table synchronization, and per-vertex insertion/deletion
operations from Sections 3 and 4 and Table 1 of Alif Ahmed, Farzana Ahmed Siddique, and Kevin
Skadron, *GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates and
Analysis* (`arXiv:2212.11935`, `main.tex:265-362`).

## Main definitions

* `Papers.arxiv_2212_11935.HybridConfig`: validated GraphTango threshold configuration
  (`1 ≤ th0`, `strictNextPow2 th0 ≤ th1`).
* `Papers.arxiv_2212_11935.EdgeEntry` and `swapRemoveAt`: edge `{dst, prop}` tuple and
  constant-time swap-with-last compaction (`main.tex:268, 357, 361`).
* `Papers.arxiv_2212_11935.buildIndexTable`: fresh tombstone-free `OpenAddrTable` mapping each
  destination vertex in an adjacency list to its contiguous array index (`main.tex:289`).
* `Papers.arxiv_2212_11935.VertexStorage`, `VertexStorage.HashSync`, `VertexStorage.WF`,
  `VertexStorage.lookupEdge`, `VertexStorage.insertEdge`, `VertexStorage.deleteEdge`: three-tier
  per-vertex representation, invariant, lookup, insertion, and deletion with compaction.

## Main results

* `swapRemoveAt_spec`: swap-with-last compaction preserves contiguity and destination uniqueness
  while removing only the target destination (`main.tex:357, 361`).
* `buildIndexTable_spec`: fresh Type3 index tables are well-formed, tombstone-free, preserve
  `m - deg` empty slots, and match adjacency-list indices exactly (`main.tex:289`).
* `VertexStorage.WF.vertexType_eq`, `VertexStorage.WF.type3_half_load`: strict degree-to-type
  classification and Type3 half-load invariant (`α ≤ 0.5`, `main.tex:272-289, 401`).
* `VertexStorage.wf_insertEdge`, `VertexStorage.lookupEdge_insertEdge`,
  `VertexStorage.wf_deleteEdge`, `VertexStorage.lookupEdge_deleteEdge`: invariant preservation
  and functional correctness across all Table 1 type switches and compaction updates.
-/

public section

namespace Papers.arxiv_2212_11935

/-- Validated threshold configuration for GraphTango (`main.tex:272-289, 318-338`):
`1 ≤ th0` and `strictNextPow2 th0 ≤ th1`. -/
@[ext]
structure HybridConfig where
  /-- Low-degree inline threshold `TH₀`. -/
  th0 : ℕ
  /-- Medium-to-high-degree threshold `TH₁`. -/
  th1 : ℕ
  /-- At least one inline edge fits in `edgeMeta`. -/
  th0_pos : 1 ≤ th0
  /-- Initial Type2 power-of-two capacity fits within `TH₁`. -/
  nextPow2_le_th1 : strictNextPow2 th0 ≤ th1

/-- From `HybridConfig`, `th0 < th1`. -/
theorem HybridConfig.th0_lt_th1 (cfg : HybridConfig) : cfg.th0 < cfg.th1 :=
  lt_of_lt_of_le (lt_strictNextPow2 cfg.th0) cfg.nextPow2_le_th1

/-- Default 64-byte unweighted configuration (`TH₀ = 7`, `TH₁ = 32`, `main.tex:275, 499`). -/
def paperUnweightedConfig : HybridConfig where
  th0 := 7
  th1 := 32
  th0_pos := by decide
  nextPow2_le_th1 := by rw [strictNextPow2_seven]; decide

/-- Default 64-byte weighted configuration (`TH₀ = 3`, `TH₁ = 16`, `main.tex:499`). -/
def paperWeightedConfig : HybridConfig where
  th0 := 3
  th1 := 16
  th0_pos := by decide
  nextPow2_le_th1 := by rw [strictNextPow2_three]; decide

/-- An edge entry `{dst, prop}` stored in a vertex's neighborhood (`main.tex:268`). -/
@[ext]
structure EdgeEntry (V P : Type*) where
  /-- Destination vertex identifier (`e.dst`). -/
  dst : V
  /-- Edge property such as weight (`e.prop`). -/
  prop : P
  deriving DecidableEq, Repr

private theorem nodup_dst_inj {V P : Type*} {l : List (EdgeEntry V P)}
    (hnodup : (l.map EdgeEntry.dst).Nodup) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (heq : l[a].dst = l[b].dst) : a = b := by
  have h := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨a, by simpa using ha⟩) (a₂ := ⟨b, by simpa using hb⟩) (by simpa using heq)
  exact congrArg Fin.val h

/-! ### Section 1: Swap-with-last compaction (`main.tex:357, 361`) -/

/-- Constant-time swap-with-last compaction (`main.tex:357`): removes the entry at `idx` by moving
the last entry into slot `idx` (when `idx + 1 < l.length`) and dropping the last position, keeping
all remaining valid entries in contiguous memory (`main.tex:361`). -/
def swapRemoveAt {α : Type*} (l : List α) (idx : ℕ) : List α :=
  if h : idx + 1 < l.length then
    (l.set idx (l[l.length - 1]'(by omega))).dropLast
  else if idx < l.length then
    l.dropLast
  else
    l

/-- Length after `swapRemoveAt` at a valid index decreases by exactly `1`. -/
theorem swapRemoveAt_length {α : Type*} {l : List α} {idx : ℕ} (hidx : idx < l.length) :
    (swapRemoveAt l idx).length = l.length - 1 := by
  dsimp only [swapRemoveAt]
  by_cases h1 : idx + 1 < l.length
  · simp [h1]
  · simp [h1, hidx]

/-- Exact element indexing after `swapRemoveAt` (`main.tex:357`): for every valid index
`j < l.length - 1`, slot `j` holds the former last element if `j = idx` and the former slot `j`
otherwise. -/
theorem swapRemoveAt_getElem {α : Type*} {l : List α} {idx : ℕ} (hidx : idx < l.length)
    {j : ℕ} (hj : j < (swapRemoveAt l idx).length) :
    (swapRemoveAt l idx)[j] =
      if j = idx then l[l.length - 1]'(by omega) else l[j]'(by
        have := swapRemoveAt_length hidx; omega) := by
  have hlen : (swapRemoveAt l idx).length = l.length - 1 := swapRemoveAt_length hidx
  have hj_lt : j < l.length - 1 := hlen ▸ hj
  dsimp only [swapRemoveAt]
  by_cases h1 : idx + 1 < l.length
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_dropLast, List.getElem_set]
    by_cases heq : idx = j
    · subst heq; simp
    · have hne : j ≠ idx := Ne.symm heq
      simp [heq, hne]
  · have hne : j ≠ idx := by omega
    simp only [h1, ↓reduceDIte, hidx, ↓reduceIte, hne]
    rw [List.getElem_dropLast]

/-- **Compaction specification (`main.tex:357, 361`)**:
`swapRemoveAt` preserves destination uniqueness and removes exactly the entry at `idx` without
disturbing any other destination or introducing gaps. -/
theorem swapRemoveAt_spec {V P : Type*} {l : List (EdgeEntry V P)}
    (hnodup : (l.map EdgeEntry.dst).Nodup) {idx : ℕ} (hidx : idx < l.length) :
    (swapRemoveAt l idx).length = l.length - 1 ∧
    ((swapRemoveAt l idx).map EdgeEntry.dst).Nodup ∧
    ∀ e : EdgeEntry V P, e ∈ swapRemoveAt l idx ↔ e ∈ l ∧ e.dst ≠ l[idx].dst := by
  have hlen := swapRemoveAt_length hidx
  have hnodup' : ((swapRemoveAt l idx).map EdgeEntry.dst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at heq
    rw [swapRemoveAt_getElem hidx ha, swapRemoveAt_getElem hidx hb] at heq
    apply Fin.ext
    dsimp only
    by_cases ha_eq : a = idx <;> by_cases hb_eq : b = idx
    · rw [ha_eq, hb_eq]
    · simp only [ha_eq, hb_eq, ↓reduceIte] at heq
      have := nodup_dst_inj hnodup (by omega) (by omega) heq
      omega
    · simp only [ha_eq, hb_eq, ↓reduceIte] at heq
      have := nodup_dst_inj hnodup (by omega) (by omega) heq
      omega
    · simp only [ha_eq, hb_eq, ↓reduceIte] at heq
      exact nodup_dst_inj hnodup (by omega) (by omega) heq
  refine ⟨hlen, hnodup', fun e => ?_⟩
  rw [List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [swapRemoveAt_getElem hidx hj]
    split_ifs with hj_eq
    · refine ⟨⟨l.length - 1, by omega, rfl⟩, fun hdst => ?_⟩
      have := nodup_dst_inj hnodup (by omega) hidx hdst
      omega
    · refine ⟨⟨j, by omega, rfl⟩, fun hdst => ?_⟩
      have := nodup_dst_inj hnodup (by omega) hidx hdst
      exact hj_eq this
  · rintro ⟨⟨j, hj, rfl⟩, hne⟩
    have hj_ne : j ≠ idx := fun h => hne (by subst h; rfl)
    by_cases hlast : j = l.length - 1
    · refine ⟨idx, by omega, ?_⟩
      rw [swapRemoveAt_getElem hidx (by omega)]
      simp [hlast]
    · refine ⟨j, by omega, ?_⟩
      rw [swapRemoveAt_getElem hidx (by omega)]
      simp [hj_ne]

/-! ### Section 2: Type3 index-table construction (`main.tex:289`) -/

/-- Build a fresh `OpenAddrTable` mapping each `edges[i].dst` to its contiguous array index `i`
(`main.tex:289, 320-321, 335`). -/
def buildIndexTable {V P : Type*} [DecidableEq V] {m : ℕ}
    (π : V → Equiv.Perm (Fin m)) (edges : List (EdgeEntry V P)) : OpenAddrTable V ℕ m :=
  ((List.finRange edges.length).map fun i => (edges[i].dst, i.val)).foldl
    (fun acc kv => OpenAddrTable.insert π acc kv.1 kv.2)
    (OpenAddrTable.empty V ℕ m)

private theorem foldl_build_spec {V : Type*} [DecidableEq V] {m : ℕ}
    (π : V → Equiv.Perm (Fin m)) :
    ∀ (l : List (V × ℕ)) (acc : OpenAddrTable V ℕ m),
      acc.WF π → acc.NoTombstones → l.length + 1 ≤ acc.emptyCount →
      (l.map Prod.fst).Nodup → (∀ kv ∈ l, OpenAddrTable.lookup π acc kv.1 = none) →
      let res := l.foldl (fun a kv => OpenAddrTable.insert π a kv.1 kv.2) acc
      res.WF π ∧ res.NoTombstones ∧ acc.emptyCount - l.length ≤ res.emptyCount ∧
        (∀ d : V, OpenAddrTable.lookup π res d =
          match l.find? (fun kv => decide (kv.1 = d)) with
          | some kv => some kv.2
          | none => OpenAddrTable.lookup π acc d)
  | [], acc, hwf, hnt, _, _, _ => ⟨hwf, hnt, by simp, fun _ => rfl⟩
  | kv :: rest, acc, hwf, hnt, hcap, hnodup, hdisj => by
    have htwo : 2 ≤ acc.emptyCount := by simp only [List.length_cons] at hcap; omega
    have hwf1 := OpenAddrTable.wf_insert hwf kv.1 kv.2 (Or.inr htwo)
    have hnt1 := OpenAddrTable.noTombstones_insert π acc kv.1 kv.2 hnt
    have hec1 := OpenAddrTable.emptyCount_le_insert_add_one π acc kv.1 kv.2
    have hcap1 : rest.length + 1 ≤ (OpenAddrTable.insert π acc kv.1 kv.2).emptyCount := by
      simp only [List.length_cons] at hcap; omega
    have hnodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hnotmem : kv.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnodup).1
    have hdisj1 : ∀ p ∈ rest,
        OpenAddrTable.lookup π (OpenAddrTable.insert π acc kv.1 kv.2) p.1 = none := by
      intro p hp
      have hne : p.1 ≠ kv.1 := fun h => hnotmem (h ▸ List.mem_map_of_mem hp)
      rw [OpenAddrTable.lookup_insert hwf kv.1 kv.2 (Or.inr htwo) p.1,
        ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact hdisj p (List.mem_cons_of_mem kv hp)
    obtain ⟨hwfR, hntR, hecR, hlookR⟩ :=
      foldl_build_spec π rest (OpenAddrTable.insert π acc kv.1 kv.2) hwf1 hnt1 hcap1 hnodup' hdisj1
    refine ⟨hwfR, hntR, ?_, fun d => ?_⟩
    · dsimp only [List.foldl_cons]
      simp only [List.length_cons]
      omega
    · dsimp only [List.foldl_cons]
      rw [hlookR d]
      by_cases hd : kv.1 = d
      · subst hd
        have hfind_rest : rest.find? (fun p => decide (p.1 = kv.1)) = none := by
          rw [List.find?_eq_none]
          intro p hp hdec
          exact hnotmem ((of_decide_eq_true hdec) ▸ List.mem_map_of_mem hp)
        rw [hfind_rest, List.find?_cons_of_pos (p := fun p : V × ℕ => decide (p.1 = kv.1))
          (decide_eq_true rfl)]
        rw [OpenAddrTable.lookup_insert hwf kv.1 kv.2 (Or.inr htwo) kv.1]
        simp
      · rw [List.find?_cons_of_neg (by simp [hd])]
        cases rest.find? (fun p => decide (p.1 = d)) with
        | some _ => rfl
        | none =>
          rw [OpenAddrTable.lookup_insert hwf kv.1 kv.2 (Or.inr htwo) d]
          simp [Ne.symm hd]

/-- Exact specification of `buildIndexTable`: when `edges` has distinct destinations and
`edges.length + 1 ≤ m`, the built `OpenAddrTable` is well-formed, tombstone-free, retains at least
`m - edges.length` empty slots, and maps every destination to its exact adjacency-list index. -/
theorem buildIndexTable_spec {V P : Type*} [DecidableEq V] {m : ℕ}
    (π : V → Equiv.Perm (Fin m)) {edges : List (EdgeEntry V P)}
    (hnodup : (edges.map EdgeEntry.dst).Nodup) (hcap : edges.length + 1 ≤ m) :
    let ht := buildIndexTable π edges
    ht.WF π ∧ ht.NoTombstones ∧ m - edges.length ≤ ht.emptyCount ∧
    (∀ d : V, ∀ i : ℕ, OpenAddrTable.lookup π ht d = some i ↔
      ∃ h : i < edges.length, edges[i].dst = d) ∧
    (∀ d : V, OpenAddrTable.lookup π ht d = none ↔ ∀ e ∈ edges, e.dst ≠ d) := by
  intro ht
  have hm : 0 < m := by omega
  set pairs : List (V × ℕ) := (List.finRange edges.length).map fun i => (edges[i].dst, i.val)
  have hlen : pairs.length = edges.length := by simp [pairs]
  have hmap_fst : pairs.map Prod.fst = edges.map EdgeEntry.dst := by
    apply List.ext_getElem
    · simp [pairs]
    · intro i hi1 hi2
      simp [pairs]
  have hnodup_p : (pairs.map Prod.fst).Nodup := hmap_fst ▸ hnodup
  obtain ⟨hwf, hnt, hec, hlook⟩ := foldl_build_spec π pairs (OpenAddrTable.empty V ℕ m)
    (OpenAddrTable.wf_empty hm π) (OpenAddrTable.noTombstones_empty V ℕ m)
    (by rw [OpenAddrTable.emptyCount_empty, hlen]; exact hcap) hnodup_p
    (fun kv _ => OpenAddrTable.lookup_empty hm π kv.1)
  have hht_eq : ht = pairs.foldl (fun acc kv => OpenAddrTable.insert π acc kv.1 kv.2)
      (OpenAddrTable.empty V ℕ m) := rfl
  have hec' : m - edges.length ≤ ht.emptyCount := by
    rw [hht_eq]
    simpa only [OpenAddrTable.emptyCount_empty, hlen] using hec
  have hsome : ∀ d i, OpenAddrTable.lookup π ht d = some i ↔
      ∃ h : i < edges.length, edges[i].dst = d := by
    intro d i
    rw [hht_eq, hlook d, OpenAddrTable.lookup_empty hm π d]
    cases hf : pairs.find? (fun kv => decide (kv.1 = d)) with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨hi, hdst⟩
        have hmem : (d, i) ∈ pairs := by
          simp only [pairs, List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨i, hi⟩, by simp [hdst]⟩
        have hbad := (List.find?_eq_none.mp hf) (d, i) hmem
        simp at hbad
    | some kv =>
      have hmem := List.mem_of_find?_eq_some hf
      have hdec := List.find?_some (p := fun kv : V × ℕ => decide (kv.1 = d)) hf
      have hk1 : kv.1 = d := of_decide_eq_true hdec
      simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨j, hj⟩ := hmem
      have hj_dst : edges[j.val].dst = d := by
        have := congrArg Prod.fst hj
        dsimp only at this
        exact this.trans hk1
      have hj_val : j.val = kv.2 := congrArg Prod.snd hj
      constructor
      · intro h
        have hi_eq : kv.2 = i := Option.some.inj h
        exact ⟨hi_eq ▸ hj_val ▸ j.isLt, by simpa only [← hi_eq, ← hj_val] using hj_dst⟩
      · rintro ⟨hi, hdst⟩
        have hij : i = j.val := nodup_dst_inj hnodup hi j.isLt (hdst.trans hj_dst.symm)
        rw [hij, hj_val]
  refine ⟨hwf, hnt, hec', hsome, fun d => ?_⟩
  constructor
  · intro hnone e he hdst
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have := (hsome d i).mpr ⟨hi, hdst⟩
    rw [hnone] at this
    cases this
  · intro hall
    cases hl : OpenAddrTable.lookup π ht d with
    | none => rfl
    | some i =>
      obtain ⟨hi, hdst⟩ := (hsome d i).mp hl
      exact absurd hdst (hall edges[i] (List.getElem_mem hi))

/-! ### Section 3: Three-tier per-vertex storage (`main.tex:272-290, 318-361`) -/

/-- Three-tier concrete per-vertex storage in GraphTango (`main.tex:272-290`):
* `type1`: inline edges stored directly in `edgeMeta`;
* `type2`: contiguous dynamic adjacency list of capacity `cap`;
* `type3`: contiguous dynamic adjacency list of capacity `cap` paired with a `2 * cap`-slot
  open-addressing hash table mapping each destination to its adjacency-list index. -/
inductive VertexStorage (V P : Type*) where
  /-- Low-degree inline storage (`deg ≤ TH₀`). -/
  | type1 (edges : List (EdgeEntry V P))
  /-- Medium-degree contiguous adjacency list (`TH₀ < deg ≤ TH₁`). -/
  | type2 (edges : List (EdgeEntry V P)) (cap : ℕ)
  /-- High-degree adjacency list + `2 * cap`-slot open-addressing hash table (`deg > TH₁`). -/
  | type3 (edges : List (EdgeEntry V P)) (cap : ℕ) (ht : OpenAddrTable V ℕ (2 * cap))

namespace VertexStorage

/-- The contiguous edge list of a vertex (used directly for analytics traversal without ever
touching the hash table, `main.tex:289, 360-361`). -/
def edges {V P : Type*} : VertexStorage V P → List (EdgeEntry V P)
  | .type1 es => es
  | .type2 es _ => es
  | .type3 es _ _ => es

/-- Current out-degree of a vertex. -/
def deg {V P : Type*} (v : VertexStorage V P) : ℕ :=
  v.edges.length

/-- Current `VertexType` tag (`type1`, `type2`, or `type3`). -/
def vertexType {V P : Type*} : VertexStorage V P → VertexType
  | .type1 _ => .type1
  | .type2 _ _ => .type2
  | .type3 _ _ _ => .type3

/-- Empty `type1` vertex storage. -/
def empty (V P : Type*) : VertexStorage V P :=
  .type1 []

/-- The out-degree of a vertex equals the length of its contiguous edge list. -/
theorem deg_eq_length {V P : Type*} (v : VertexStorage V P) : v.deg = v.edges.length := by
  rfl

/-- An empty vertex has an empty edge list. -/
@[simp]
theorem empty_edges (V P : Type*) : (empty V P).edges = [] := by
  rfl

/-- Find the index of destination `dst` via linear scan of `edges` (`Type1` and `Type2`,
`main.tex:275, 279, 348`). -/
def linearFindIdx {V P : Type*} [DecidableEq V] (edges : List (EdgeEntry V P)) (dst : V) :
    Option ℕ :=
  edges.findIdx? fun e => decide (e.dst = dst)

/-- Look up the array index of `dst` in `v`: linear scan for `type1`/`type2`, open-addressing
hash-table lookup for `type3` (`main.tex:289, 348, 357`). -/
def findEdgeIdx {V P : Type*} [DecidableEq V]
    (π : ∀ m, V → Equiv.Perm (Fin m)) (v : VertexStorage V P) (dst : V) : Option ℕ :=
  match v with
  | .type1 es => linearFindIdx es dst
  | .type2 es _ => linearFindIdx es dst
  | .type3 _ cap ht => OpenAddrTable.lookup (π (2 * cap)) ht dst

/-- Look up the edge property of `dst` in `v` (`main.tex:289, 348`). -/
def lookupEdge {V P : Type*} [DecidableEq V]
    (π : ∀ m, V → Equiv.Perm (Fin m)) (v : VertexStorage V P) (dst : V) : Option P :=
  match findEdgeIdx π v dst with
  | none => none
  | some i => (v.edges[i]?).map EdgeEntry.prop

/-- Exact Type3 adjacency-list ↔ hash-table synchronization invariant (`main.tex:289`):
`ht` is well-formed, retains `≥ 2` empty slots for insertion termination, and maps each destination
to its exact contiguous adjacency-list index. -/
structure HashSync {V P : Type*} [DecidableEq V] {cap : ℕ}
    (π : V → Equiv.Perm (Fin (2 * cap))) (es : List (EdgeEntry V P))
    (ht : OpenAddrTable V ℕ (2 * cap)) : Prop where
  /-- The open-addressing table satisfies the probe-chain invariant. -/
  ht_wf : ht.WF π
  /-- At least two `.empty` slots remain (maintained via tombstone-clearing rehash). -/
  ht_room : 2 ≤ ht.emptyCount
  /-- Exact index lookup for present destinations. -/
  lookup_some : ∀ d i, OpenAddrTable.lookup π ht d = some i ↔
    ∃ h : i < es.length, es[i].dst = d
  /-- Exact `none` lookup for absent destinations. -/
  lookup_none : ∀ d, OpenAddrTable.lookup π ht d = none ↔ ∀ e ∈ es, e.dst ≠ d

/-- Complete representation invariant for a GraphTango vertex (`main.tex:272-290, 401`):
* distinct destinations (no duplicate edges),
* strict degree-to-type classification (`Type1`: `deg ≤ TH₀`, `Type2`: `TH₀ < deg ≤ TH₁`,
  `Type3`: `deg > TH₁`),
* capacity bounds (`deg ≤ cap`, giving Type3 hash-table load factor `deg / (2 * cap) ≤ 1 / 2`),
* exact `HashSync` on `Type3`. -/
def WF {V P : Type*} [DecidableEq V] (cfg : HybridConfig)
    (π : ∀ m, V → Equiv.Perm (Fin m)) : VertexStorage V P → Prop
  | .type1 es => (es.map EdgeEntry.dst).Nodup ∧ es.length ≤ cfg.th0
  | .type2 es cap =>
    (es.map EdgeEntry.dst).Nodup ∧ cfg.th0 < es.length ∧ es.length ≤ cfg.th1 ∧ es.length ≤ cap
  | .type3 es cap ht =>
    (es.map EdgeEntry.dst).Nodup ∧ cfg.th1 < es.length ∧ es.length ≤ cap ∧
      HashSync (π (2 * cap)) es ht

/-- Under `WF`, destinations in `v.edges` are pairwise distinct. -/
theorem WF.nodup_dst {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π) :
    (v.edges.map EdgeEntry.dst).Nodup := by
  cases v with
  | type1 _ => exact hwf.1
  | type2 _ _ => exact hwf.1
  | type3 _ _ _ => exact hwf.1

/-- Under `WF`, `v.vertexType` matches `vertexTypeOf cfg.th0 cfg.th1 v.deg` (`main.tex:272-289`).
-/
theorem WF.vertexType_eq {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π) :
    v.vertexType = vertexTypeOf cfg.th0 cfg.th1 v.deg := by
  have hlt := cfg.th0_lt_th1
  cases v with
  | type1 es =>
    exact ((vertexTypeOf_eq_type1_iff cfg.th0 cfg.th1 es.length).mpr hwf.2).symm
  | type2 es cap =>
    exact ((vertexTypeOf_eq_type2_iff cfg.th0 cfg.th1 es.length).mpr ⟨hwf.2.1, hwf.2.2.1⟩).symm
  | type3 es cap ht =>
    exact ((vertexTypeOf_eq_type3_iff (le_of_lt hlt)).mpr hwf.2.1).symm

/-- Under `WF`, every `Type3` vertex maintains hash-table load factor `α = deg / (2 * cap) ≤ 1 / 2`
(`main.tex:401`). -/
theorem WF.type3_half_load {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {es : List (EdgeEntry V P)} {cap : ℕ}
    {ht : OpenAddrTable V ℕ (2 * cap)} (hwf : WF cfg π (.type3 es cap ht)) :
    2 * es.length ≤ 2 * cap := by
  have := hwf.2.2.1
  omega

/-- The empty `type1` vertex satisfies `WF`. -/
theorem wf_empty {V P : Type*} [DecidableEq V] (cfg : HybridConfig)
    (π : ∀ m, V → Equiv.Perm (Fin m)) :
    (empty V P).WF cfg π :=
  ⟨List.nodup_nil, Nat.zero_le cfg.th0⟩

private theorem linearFindIdx_spec {V P : Type*} [DecidableEq V] {es : List (EdgeEntry V P)}
    (hnodup : (es.map EdgeEntry.dst).Nodup) (dst : V) :
    (∀ i, linearFindIdx es dst = some i ↔ ∃ h : i < es.length, es[i].dst = dst) ∧
    (linearFindIdx es dst = none ↔ ∀ e ∈ es, e.dst ≠ dst) := by
  have hsome : ∀ i, linearFindIdx es dst = some i ↔ ∃ h : i < es.length, es[i].dst = dst := by
    intro i
    dsimp only [linearFindIdx]
    rw [List.findIdx?_eq_some_iff_getElem]
    constructor
    · rintro ⟨hi, hdec, _⟩
      exact ⟨hi, of_decide_eq_true hdec⟩
    · rintro ⟨hi, hdst⟩
      refine ⟨hi, decide_eq_true hdst, fun j hj hdec => ?_⟩
      have hjdst := of_decide_eq_true hdec
      have heq := nodup_dst_inj hnodup (lt_trans hj hi) hi (hjdst.trans hdst.symm)
      omega
  refine ⟨hsome, ?_⟩
  constructor
  · intro hnone e he hdst
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have := (hsome i).mpr ⟨hi, hdst⟩
    rw [hnone] at this
    cases this
  · intro hall
    cases hf : linearFindIdx es dst with
    | none => rfl
    | some i =>
      obtain ⟨hi, hdst⟩ := (hsome i).mp hf
      exact absurd hdst (hall es[i] (List.getElem_mem hi))

/-- Under `WF`, `findEdgeIdx` (using linear search for `Type1`/`Type2` and hash lookup for `Type3`)
locates the exact adjacency-list index of `dst` (`main.tex:289, 348, 357`). -/
theorem findEdgeIdx_spec {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π) (dst : V) :
    (∀ i, v.findEdgeIdx π dst = some i ↔ ∃ h : i < v.edges.length, v.edges[i].dst = dst) ∧
    (v.findEdgeIdx π dst = none ↔ ∀ e ∈ v.edges, e.dst ≠ dst) := by
  cases v with
  | type1 es => exact linearFindIdx_spec hwf.1 dst
  | type2 es cap => exact linearFindIdx_spec hwf.1 dst
  | type3 es cap ht => exact ⟨hwf.2.2.2.lookup_some dst, hwf.2.2.2.lookup_none dst⟩

/-- Under `WF`, `lookupEdge π v dst = some p` iff `⟨dst, p⟩ ∈ v.edges` (`main.tex:289, 348`). -/
theorem lookupEdge_eq_some_iff {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π)
    (dst : V) (p : P) :
    v.lookupEdge π dst = some p ↔ ⟨dst, p⟩ ∈ v.edges := by
  have hnodup := hwf.nodup_dst
  obtain ⟨hsome, hnone⟩ := findEdgeIdx_spec hwf dst
  dsimp only [lookupEdge]
  cases hf : v.findEdgeIdx π dst with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hmem
    exact (hnone.mp hf) ⟨dst, p⟩ hmem rfl
  | some i =>
    dsimp only
    obtain ⟨hi, hdst⟩ := (hsome i).mp hf
    rw [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq]
    constructor
    · intro hp
      have heq : v.edges[i] = ⟨dst, p⟩ := EdgeEntry.ext hdst hp
      rw [← heq]
      exact List.getElem_mem hi
    · intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hij : j = i := nodup_dst_inj hnodup hj hi (by rw [hjeq, hdst])
      subst hij
      exact congrArg EdgeEntry.prop hjeq

/-- Under `WF`, `lookupEdge π v dst = none` iff no edge in `v.edges` has destination `dst`. -/
theorem lookupEdge_eq_none_iff {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π) (dst : V) :
    v.lookupEdge π dst = none ↔ ∀ e ∈ v.edges, e.dst ≠ dst := by
  constructor
  · intro h e he hdst
    have hsome := (lookupEdge_eq_some_iff hwf dst e.prop).mpr (by
      have : (⟨dst, e.prop⟩ : EdgeEntry V P) = e := EdgeEntry.ext hdst.symm rfl
      rwa [this])
    rw [h] at hsome; cases hsome
  · intro hall
    cases hl : v.lookupEdge π dst with
    | none => rfl
    | some p =>
      have hmem := (lookupEdge_eq_some_iff hwf dst p).mp hl
      exact absurd rfl (hall ⟨dst, p⟩ hmem)

/-- Insert or update `(dst, prop)` in vertex storage `v`, performing GraphTango's Table 1(a)
type switches (`Type1 → Type2`, `Type2 → Type2`, `Type2 → Type3`, `Type3 → Type3`), capacity
doubling, and tombstone-clearing rehashes (`main.tex:318-321, 344-350`). -/
def insertEdge {V P : Type*} [DecidableEq V] (cfg : HybridConfig)
    (π : ∀ m, V → Equiv.Perm (Fin m)) (v : VertexStorage V P) (dst : V) (prop : P) :
    VertexStorage V P :=
  match v with
  | .type1 es =>
    match linearFindIdx es dst with
    | some i => .type1 (es.set i ⟨dst, prop⟩)
    | none =>
      let es' := es ++ [⟨dst, prop⟩]
      if es'.length ≤ cfg.th0 then
        .type1 es'
      else
        .type2 es' (strictNextPow2 cfg.th0)
  | .type2 es cap =>
    match linearFindIdx es dst with
    | some i => .type2 (es.set i ⟨dst, prop⟩) cap
    | none =>
      let es' := es ++ [⟨dst, prop⟩]
      let cap' := if es.length = cap then 2 * cap else cap
      if es'.length ≤ cfg.th1 then
        .type2 es' cap'
      else
        let cap3 := max cap' es'.length
        .type3 es' cap3 (buildIndexTable (π (2 * cap3)) es')
  | .type3 es cap ht =>
    match OpenAddrTable.lookup (π (2 * cap)) ht dst with
    | some i => .type3 (es.set i ⟨dst, prop⟩) cap ht
    | none =>
      let es' := es ++ [⟨dst, prop⟩]
      if es.length = cap then
        let cap' := 2 * cap
        .type3 es' cap' (buildIndexTable (π (2 * cap')) es')
      else if ht.emptyCount ≤ 2 then
        .type3 es' cap (buildIndexTable (π (2 * cap)) es')
      else
        .type3 es' cap (OpenAddrTable.insert (π (2 * cap)) ht dst es.length)

/-- Delete `dst` from vertex storage `v` using swap-with-last compaction (`swapRemoveAt`), updating
the moved entry's Type3 hash-table index, and performing Table 1(b) capacity halving and type
demotions (`Type3 → Type3`, `Type3 → Type2`, `Type2 → Type2`, `Type2 → Type1`,
`main.tex:335-338, 353-358`). -/
def deleteEdge {V P : Type*} [DecidableEq V] (cfg : HybridConfig)
    (π : ∀ m, V → Equiv.Perm (Fin m)) (v : VertexStorage V P) (dst : V) :
    VertexStorage V P :=
  match v with
  | .type1 es =>
    match linearFindIdx es dst with
    | none => .type1 es
    | some i => .type1 (swapRemoveAt es i)
  | .type2 es cap =>
    match linearFindIdx es dst with
    | none => .type2 es cap
    | some i =>
      let es' := swapRemoveAt es i
      if es'.length ≤ cfg.th0 then
        .type1 es'
      else if strictNextPow2 cfg.th0 < cap ∧ 4 * es'.length ≤ cap then
        .type2 es' (cap / 2)
      else
        .type2 es' cap
  | .type3 es cap ht =>
    match OpenAddrTable.lookup (π (2 * cap)) ht dst with
    | none => .type3 es cap ht
    | some i =>
      if hi : i < es.length then
        let es' := swapRemoveAt es i
        if es'.length ≤ cfg.th1 then
          let cap' := max cfg.th1 (cap / 2)
          .type2 es' cap'
        else if 2 * cfg.th1 < cap ∧ 4 * es'.length ≤ cap then
          let cap' := cap / 2
          .type3 es' cap' (buildIndexTable (π (2 * cap')) es')
        else
          let ht1 := OpenAddrTable.delete (π (2 * cap)) ht dst
          let ht2 :=
            if hlt : i + 1 < es.length then
              let movedDst := (es[es.length - 1]'(by omega)).dst
              OpenAddrTable.insert (π (2 * cap)) ht1 movedDst i
            else
              ht1
          .type3 es' cap ht2
      else
        .type3 es cap ht

private theorem nodup_set_same_dst {V P : Type*} {es : List (EdgeEntry V P)}
    {i : ℕ} (hi : i < es.length) (p : P) :
    ((es.set i ⟨es[i].dst, p⟩).map EdgeEntry.dst) = es.map EdgeEntry.dst := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_set] at hj1
    simp only [List.getElem_map, List.getElem_set]
    split_ifs with hij
    · subst hij; rfl
    · rfl

private theorem mem_set_same_dst_iff {V P : Type*} {es : List (EdgeEntry V P)}
    (hnodup : (es.map EdgeEntry.dst).Nodup) {i : ℕ} (hi : i < es.length) (p : P)
    (e : EdgeEntry V P) :
    e ∈ es.set i ⟨es[i].dst, p⟩ ↔
      (e.dst = es[i].dst ∧ e.prop = p) ∨ (e.dst ≠ es[i].dst ∧ e ∈ es) := by
  rw [List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    simp only [List.getElem_set]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      refine Or.inr ⟨fun hdst => ?_, ⟨j, hj, rfl⟩⟩
      exact hij (nodup_dst_inj hnodup hj hi hdst).symm
  · rintro (⟨hdst, hprop⟩ | ⟨hne, j, hj, rfl⟩)
    · refine ⟨i, by simpa using hi, ?_⟩
      simp only [List.getElem_set_self]
      exact EdgeEntry.ext hdst.symm hprop.symm
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      refine ⟨j, by simpa using hj, ?_⟩
      simp [hij]

private theorem nodup_append_singleton {V P : Type*} {es : List (EdgeEntry V P)}
    (hnodup : (es.map EdgeEntry.dst).Nodup) {dst : V} (habs : ∀ e ∈ es, e.dst ≠ dst) (p : P) :
    ((es ++ [EdgeEntry.mk dst p]).map EdgeEntry.dst).Nodup := by
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨hnodup, List.nodup_singleton dst, fun x hx y hy => ?_⟩
  simp only [List.mem_map] at hx
  simp only [List.mem_singleton] at hy
  obtain ⟨e, he, rfl⟩ := hx
  subst hy
  exact habs e he

private theorem hashSync_of_build {V P : Type*} [DecidableEq V] {cap : ℕ}
    (π : V → Equiv.Perm (Fin (2 * cap))) {es : List (EdgeEntry V P)}
    (hnodup : (es.map EdgeEntry.dst).Nodup) (hle : es.length ≤ cap) (hcap2 : 2 ≤ cap) :
    HashSync π es (buildIndexTable π es) := by
  obtain ⟨hwf, _, hec, hsome, hnone⟩ := buildIndexTable_spec π hnodup (by omega)
  exact ⟨hwf, by omega, hsome, hnone⟩

/-- **Insertion invariant preservation (`main.tex:318-321, 344-350`)**:
inserting or updating any edge preserves all GraphTango invariants across all three tiers. -/
theorem wf_insertEdge {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π)
    (dst : V) (prop : P) :
    (v.insertEdge cfg π dst prop).WF cfg π := by
  have hth0_pos := cfg.th0_pos
  have hnext := cfg.nextPow2_le_th1
  have hth0_lt_next := lt_strictNextPow2 cfg.th0
  cases v with
  | type1 es =>
    have hle0 : es.length ≤ cfg.th0 := hwf.2
    dsimp only [insertEdge]
    cases hf : linearFindIdx es dst with
    | some i =>
      obtain ⟨hi, hdst⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
      dsimp only [WF]
      have heq : (⟨dst, prop⟩ : EdgeEntry V P) = ⟨es[i].dst, prop⟩ := by rw [hdst]
      rw [heq]
      exact ⟨by rw [nodup_set_same_dst hi prop]; exact hwf.1, by simp [hle0]⟩
    | none =>
      have habs := (linearFindIdx_spec hwf.1 dst).2.mp hf
      have hnod := nodup_append_singleton hwf.1 habs prop
      dsimp only
      split_ifs with hle
      · exact ⟨hnod, hle⟩
      · have hlen : (es ++ [EdgeEntry.mk dst prop]).length = es.length + 1 := by simp
        exact ⟨hnod, by omega, by omega, by omega⟩
  | type2 es cap =>
    have hgt0 : cfg.th0 < es.length := hwf.2.1
    have hle1 : es.length ≤ cfg.th1 := hwf.2.2.1
    have hlecap : es.length ≤ cap := hwf.2.2.2
    dsimp only [insertEdge]
    cases hf : linearFindIdx es dst with
    | some i =>
      obtain ⟨hi, hdst⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
      dsimp only [WF]
      have heq : (⟨dst, prop⟩ : EdgeEntry V P) = ⟨es[i].dst, prop⟩ := by rw [hdst]
      rw [heq]
      exact ⟨by rw [nodup_set_same_dst hi prop]; exact hwf.1,
        by simp [hgt0], by simp [hle1], by simp [hlecap]⟩
    | none =>
      have habs := (linearFindIdx_spec hwf.1 dst).2.mp hf
      have hnod := nodup_append_singleton hwf.1 habs prop
      dsimp only
      have hlen : (es ++ [EdgeEntry.mk dst prop]).length = es.length + 1 := by simp
      have hcap'_ge : (es ++ [EdgeEntry.mk dst prop]).length ≤
          (if es.length = cap then 2 * cap else cap) := by
        split_ifs <;> omega
      by_cases hle : (es ++ [EdgeEntry.mk dst prop]).length ≤ cfg.th1
      · simp only [hle, ↓reduceIte]
        exact ⟨hnod, by omega, hle, hcap'_ge⟩
      · simp only [hle, ↓reduceIte]
        set cap3 := max (if es.length = cap then 2 * cap else cap)
            (es ++ [EdgeEntry.mk dst prop]).length
        have hcap3_ge : (es ++ [EdgeEntry.mk dst prop]).length ≤ cap3 := le_max_right _ _
        have hcap3_2 : 2 ≤ cap3 := by omega
        exact ⟨hnod, by omega, hcap3_ge,
          hashSync_of_build (π (2 * cap3)) hnod hcap3_ge hcap3_2⟩
  | type3 es cap ht =>
    have hgt1 : cfg.th1 < es.length := hwf.2.1
    have hlecap : es.length ≤ cap := hwf.2.2.1
    have hsync := hwf.2.2.2
    have hcap2 : 2 ≤ cap := by omega
    dsimp only [insertEdge]
    cases hf : OpenAddrTable.lookup (π (2 * cap)) ht dst with
    | some i =>
      obtain ⟨hi, hdst⟩ := (hsync.lookup_some dst i).mp hf
      dsimp only [WF]
      have heq : (⟨dst, prop⟩ : EdgeEntry V P) = ⟨es[i].dst, prop⟩ := by rw [hdst]
      rw [heq]
      refine ⟨by rw [nodup_set_same_dst hi prop]; exact hwf.1,
        by simp [hgt1], by simp [hlecap], ?_⟩
      refine ⟨hsync.ht_wf, hsync.ht_room, fun d j => ?_, fun d => ?_⟩
      · rw [hsync.lookup_some d j]
        constructor
        · rintro ⟨hj, hjdst⟩
          refine ⟨by simpa using hj, ?_⟩
          rw [List.getElem_set]
          split_ifs with hij
          · subst hij; exact hjdst
          · exact hjdst
        · rintro ⟨hj, hjdst⟩
          simp only [List.length_set] at hj
          refine ⟨hj, ?_⟩
          rw [List.getElem_set] at hjdst
          split_ifs at hjdst with hij
          · subst hij; exact hjdst
          · exact hjdst
      · rw [hsync.lookup_none d]
        constructor
        · intro hall e he
          rcases (mem_set_same_dst_iff hwf.1 hi prop e).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [h1]; exact hall es[i] (List.getElem_mem hi)
          · exact hall e h2
        · intro hall e he
          by_cases hde : e.dst = es[i].dst
          · exact hde ▸ hall ⟨es[i].dst, prop⟩
              ((mem_set_same_dst_iff hwf.1 hi prop ⟨es[i].dst, prop⟩).mpr (Or.inl ⟨rfl, rfl⟩))
          · exact hall e ((mem_set_same_dst_iff hwf.1 hi prop e).mpr (Or.inr ⟨hde, he⟩))
    | none =>
      have habs := (hsync.lookup_none dst).mp hf
      have hnod := nodup_append_singleton hwf.1 habs prop
      dsimp only
      have hlen : (es ++ [EdgeEntry.mk dst prop]).length = es.length + 1 := by simp
      split_ifs with hfull hlow
      · exact ⟨hnod, by omega, by omega,
          hashSync_of_build (π (2 * (2 * cap))) hnod (by omega) (by omega)⟩
      · exact ⟨hnod, by omega, by omega,
          hashSync_of_build (π (2 * cap)) hnod (by omega) hcap2⟩
      · have hroom : (∃ s v₀, ht.slots s = .occupied dst v₀) ∨ 2 ≤ ht.emptyCount :=
          Or.inr hsync.ht_room
        have hwf_ins := OpenAddrTable.wf_insert hsync.ht_wf dst es.length hroom
        have hec_ins := OpenAddrTable.emptyCount_le_insert_add_one (π (2 * cap)) ht dst es.length
        refine ⟨hnod, by omega, by omega, ⟨hwf_ins, by omega, fun d j => ?_, fun d => ?_⟩⟩
        · rw [OpenAddrTable.lookup_insert hsync.ht_wf dst es.length hroom d]
          by_cases hd : d = dst
          · subst hd
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              exact ⟨by omega, by simp⟩
            · rintro ⟨hj, hjdst⟩
              by_cases hjlt : j < es.length
              · rw [List.getElem_append_left hjlt] at hjdst
                exact absurd hjdst (habs es[j] (List.getElem_mem hjlt))
              · omega
          · simp only [hd, ↓reduceIte, hsync.lookup_some d j]
            constructor
            · rintro ⟨hj, hjdst⟩
              exact ⟨by omega, by rw [List.getElem_append_left hj]; exact hjdst⟩
            · rintro ⟨hj, hjdst⟩
              by_cases hjlt : j < es.length
              · rw [List.getElem_append_left hjlt] at hjdst
                exact ⟨hjlt, hjdst⟩
              · have hjeq : j = es.length := by omega
                subst hjeq
                simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_singleton] at hjdst
                exact absurd hjdst.symm hd
        · rw [OpenAddrTable.lookup_insert hsync.ht_wf dst es.length hroom d]
          by_cases hd : d = dst
          · subst hd
            simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall, Classical.not_not]
            exact ⟨⟨d, prop⟩, by simp, rfl⟩
          · simp only [hd, ↓reduceIte, hsync.lookup_none d]
            constructor
            · intro hall e he
              rcases List.mem_append.mp he with h1 | h2
              · exact hall e h1
              · simp only [List.mem_singleton] at h2
                subst h2; exact Ne.symm hd
            · intro hall e he
              exact hall e (List.mem_append_left _ he)

/-- **Insertion lookup semantics (`main.tex:344-350`)**:
after inserting `(dst, prop)`, looking up `dst` yields `some prop` and every other destination
`dst' ≠ dst` keeps its previous binding. -/
theorem lookupEdge_insertEdge {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π)
    (dst : V) (prop : P) (dst' : V) :
    (v.insertEdge cfg π dst prop).lookupEdge π dst' =
      if dst' = dst then some prop else v.lookupEdge π dst' := by
  have hwf' := wf_insertEdge hwf dst prop
  have hmem_iff : ∀ e : EdgeEntry V P, e ∈ (v.insertEdge cfg π dst prop).edges ↔
      (e.dst = dst ∧ e.prop = prop) ∨ (e.dst ≠ dst ∧ e ∈ v.edges) := by
    intro e
    cases v with
    | type1 es =>
      dsimp only [insertEdge]
      cases hf : linearFindIdx es dst with
      | some i =>
        obtain ⟨hi, hdst⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
        have heq : (⟨dst, prop⟩ : EdgeEntry V P) = ⟨es[i].dst, prop⟩ := by rw [hdst]
        dsimp only [edges]
        rw [heq, mem_set_same_dst_iff hwf.1 hi prop e, hdst]
      | none =>
        have habs := (linearFindIdx_spec hwf.1 dst).2.mp hf
        dsimp only
        have hedges : (if (es ++ [EdgeEntry.mk dst prop]).length ≤ cfg.th0 then
            type1 (es ++ [EdgeEntry.mk dst prop])
          else type2 (es ++ [EdgeEntry.mk dst prop]) (strictNextPow2 cfg.th0)).edges =
            es ++ [EdgeEntry.mk dst prop] := by split_ifs <;> rfl
        rw [hedges, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h1 | rfl)
          · exact Or.inr ⟨habs e h1, h1⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr (EdgeEntry.ext h1 h2)
          · exact Or.inl h2
    | type2 es cap =>
      dsimp only [insertEdge]
      cases hf : linearFindIdx es dst with
      | some i =>
        obtain ⟨hi, hdst⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
        have heq : (⟨dst, prop⟩ : EdgeEntry V P) = ⟨es[i].dst, prop⟩ := by rw [hdst]
        dsimp only [edges]
        rw [heq, mem_set_same_dst_iff hwf.1 hi prop e, hdst]
      | none =>
        have habs := (linearFindIdx_spec hwf.1 dst).2.mp hf
        dsimp only
        have hedges : (if (es ++ [EdgeEntry.mk dst prop]).length ≤ cfg.th1 then
            type2 (es ++ [EdgeEntry.mk dst prop]) (if es.length = cap then 2 * cap else cap)
          else
            type3 (es ++ [EdgeEntry.mk dst prop])
              (max (if es.length = cap then 2 * cap else cap)
                (es ++ [EdgeEntry.mk dst prop]).length)
              (buildIndexTable
                (π (2 * max (if es.length = cap then 2 * cap else cap)
                  (es ++ [EdgeEntry.mk dst prop]).length))
                (es ++ [EdgeEntry.mk dst prop]))).edges = es ++ [EdgeEntry.mk dst prop] := by
          split_ifs <;> rfl
        rw [hedges, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h1 | rfl)
          · exact Or.inr ⟨habs e h1, h1⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr (EdgeEntry.ext h1 h2)
          · exact Or.inl h2
    | type3 es cap ht =>
      dsimp only [insertEdge]
      cases hf : OpenAddrTable.lookup (π (2 * cap)) ht dst with
      | some i =>
        obtain ⟨hi, hdst⟩ := (hwf.2.2.2.lookup_some dst i).mp hf
        have heq : (⟨dst, prop⟩ : EdgeEntry V P) = ⟨es[i].dst, prop⟩ := by rw [hdst]
        dsimp only [edges]
        rw [heq, mem_set_same_dst_iff hwf.1 hi prop e, hdst]
      | none =>
        have habs := (hwf.2.2.2.lookup_none dst).mp hf
        dsimp only
        have hedges : (if es.length = cap then
            type3 (es ++ [EdgeEntry.mk dst prop]) (2 * cap)
              (buildIndexTable (π (2 * (2 * cap))) (es ++ [EdgeEntry.mk dst prop]))
          else if ht.emptyCount ≤ 2 then
            type3 (es ++ [EdgeEntry.mk dst prop]) cap
              (buildIndexTable (π (2 * cap)) (es ++ [EdgeEntry.mk dst prop]))
          else
            type3 (es ++ [EdgeEntry.mk dst prop]) cap
              (OpenAddrTable.insert (π (2 * cap)) ht dst es.length)).edges =
            es ++ [EdgeEntry.mk dst prop] := by
          split_ifs <;> rfl
        rw [hedges, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h1 | rfl)
          · exact Or.inr ⟨habs e h1, h1⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr (EdgeEntry.ext h1 h2)
          · exact Or.inl h2
  split_ifs with hdd'
  · subst hdd'
    exact (lookupEdge_eq_some_iff hwf' dst' prop).mpr
      ((hmem_iff ⟨dst', prop⟩).mpr (Or.inl ⟨rfl, rfl⟩))
  · cases hl : v.lookupEdge π dst' with
    | none =>
      have hall := (lookupEdge_eq_none_iff hwf dst').mp hl
      refine (lookupEdge_eq_none_iff hwf' dst').mpr fun e he hdst' => ?_
      rcases (hmem_iff e).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hdd' (hdst'.symm.trans h1)
      · exact hall e h2 hdst'
    | some p =>
      have hmem := (lookupEdge_eq_some_iff hwf dst' p).mp hl
      exact (lookupEdge_eq_some_iff hwf' dst' p).mpr
        ((hmem_iff ⟨dst', p⟩).mpr (Or.inr ⟨hdd', hmem⟩))

/-- **Deletion invariant preservation (`main.tex:335-338, 353-358`)**:
deleting any edge via swap-with-last compaction preserves all GraphTango invariants across all
three tiers, including exact Type3 hash-table re-indexing of the compacted last element. -/
theorem wf_deleteEdge {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π) (dst : V) :
    (v.deleteEdge cfg π dst).WF cfg π := by
  have hth0_pos := cfg.th0_pos
  have hnext := cfg.nextPow2_le_th1
  have hth0_lt_next := lt_strictNextPow2 cfg.th0
  cases v with
  | type1 es =>
    have hle0 : es.length ≤ cfg.th0 := hwf.2
    dsimp only [deleteEdge]
    cases hf : linearFindIdx es dst with
    | none => exact hwf
    | some i =>
      obtain ⟨hi, _⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
      obtain ⟨hlen, hnod', _⟩ := swapRemoveAt_spec hwf.1 hi
      exact ⟨hnod', by omega⟩
  | type2 es cap =>
    have hgt0 : cfg.th0 < es.length := hwf.2.1
    have hle1 : es.length ≤ cfg.th1 := hwf.2.2.1
    have hlecap : es.length ≤ cap := hwf.2.2.2
    dsimp only [deleteEdge]
    cases hf : linearFindIdx es dst with
    | none => exact hwf
    | some i =>
      obtain ⟨hi, _⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
      obtain ⟨hlen, hnod', _⟩ := swapRemoveAt_spec hwf.1 hi
      dsimp only
      split_ifs with hle hhalf
      · exact ⟨hnod', hle⟩
      · exact ⟨hnod', by omega, by omega, by omega⟩
      · exact ⟨hnod', by omega, by omega, by omega⟩
  | type3 es cap ht =>
    have hgt1 : cfg.th1 < es.length := hwf.2.1
    have hlecap : es.length ≤ cap := hwf.2.2.1
    have hsync := hwf.2.2.2
    dsimp only [deleteEdge]
    cases hf : OpenAddrTable.lookup (π (2 * cap)) ht dst with
    | none => exact hwf
    | some i =>
      obtain ⟨hi, hdst⟩ := (hsync.lookup_some dst i).mp hf
      simp only [hi, ↓reduceDIte]
      obtain ⟨hlen, hnod', hmem'⟩ := swapRemoveAt_spec hwf.1 hi
      split_ifs with hle hhalf hlt
      · exact ⟨hnod', by omega, hle, le_trans hle (le_max_left _ _)⟩
      · exact ⟨hnod', by omega, by omega,
          hashSync_of_build (π (2 * (cap / 2))) hnod' (by omega) (by omega)⟩
      · set ht1 := OpenAddrTable.delete (π (2 * cap)) ht dst
        have hwf1 : ht1.WF (π (2 * cap)) := OpenAddrTable.wf_delete hsync.ht_wf dst
        have hec1 : ht.emptyCount ≤ ht1.emptyCount :=
          OpenAddrTable.emptyCount_le_delete hsync.ht_wf dst
        have hroom_ht : 2 ≤ ht.emptyCount := hsync.ht_room
        set movedDst := (es[es.length - 1]'(by omega)).dst
        have hne_moved : movedDst ≠ dst := by
          intro heq
          have := nodup_dst_inj hwf.1 (by omega) hi (heq.trans hdst.symm)
          omega
        have hlook_moved : OpenAddrTable.lookup (π (2 * cap)) ht1 movedDst =
            some (es.length - 1) := by
          rw [OpenAddrTable.lookup_delete hsync.ht_wf dst movedDst,
            ite_eq_right_iff.mpr (fun h => absurd h hne_moved)]
          exact (hsync.lookup_some movedDst (es.length - 1)).mpr ⟨by omega, rfl⟩
        have hpres_moved : ∃ s v₀, ht1.slots s = .occupied movedDst v₀ := by
          obtain ⟨s, hs⟩ := (OpenAddrTable.lookup_eq_some_iff hwf1 movedDst (es.length - 1)).mp
            hlook_moved
          exact ⟨s, es.length - 1, hs⟩
        have hwf2 := OpenAddrTable.wf_insert hwf1 movedDst i (Or.inl hpres_moved)
        have hec2 : ht1.emptyCount ≤
            (OpenAddrTable.insert (π (2 * cap)) ht1 movedDst i).emptyCount := by
          obtain ⟨s_occ, v_occ, hs_occ⟩ := hpres_moved
          exact OpenAddrTable.emptyCount_le_insert_of_occupied hwf1 hs_occ i
        refine ⟨hnod', by omega, by omega, ⟨hwf2, by omega, fun d j => ?_, fun d => ?_⟩⟩
        · rw [OpenAddrTable.lookup_insert hwf1 movedDst i (Or.inl hpres_moved) d]
          by_cases hdm : d = movedDst
          · subst hdm
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, ?_⟩
              rw [swapRemoveAt_getElem hi (by omega)]; simp; rfl
            · rintro ⟨hj, hjdst⟩
              rw [swapRemoveAt_getElem hi hj] at hjdst
              split_ifs at hjdst with hji
              · exact hji.symm
              · have := nodup_dst_inj hwf.1 (by omega) (by omega) hjdst
                omega
          · simp only [hdm, ↓reduceIte]
            rw [OpenAddrTable.lookup_delete hsync.ht_wf dst d]
            by_cases hdd : d = dst
            · subst hdd
              simp only [↓reduceIte, reduceCtorEq, false_iff, not_exists]
              intro hj hjdst
              have hmem_e := (hmem' (swapRemoveAt es i)[j]).mp (List.getElem_mem hj)
              exact hmem_e.2 (hjdst.trans hdst.symm)
            · simp only [hdd, ↓reduceIte, hsync.lookup_some d j]
              constructor
              · rintro ⟨hj, hjdst⟩
                have hj_ne_i : j ≠ i := fun h => hdd (by subst h; exact hjdst.symm.trans hdst)
                have hj_ne_last : j ≠ es.length - 1 :=
                  fun h => hdm (by subst h; exact hjdst.symm)
                refine ⟨by omega, ?_⟩
                rw [swapRemoveAt_getElem hi (by omega)]
                simp [hj_ne_i, hjdst]
              · rintro ⟨hj, hjdst⟩
                rw [swapRemoveAt_getElem hi hj] at hjdst
                split_ifs at hjdst with hji
                · exact absurd hjdst.symm hdm
                · exact ⟨by omega, hjdst⟩
        · rw [OpenAddrTable.lookup_insert hwf1 movedDst i (Or.inl hpres_moved) d]
          by_cases hdm : d = movedDst
          · subst hdm
            simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall, Classical.not_not]
            refine ⟨(swapRemoveAt es i)[i]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [swapRemoveAt_getElem hi (by omega)]; simp; rfl
          · simp only [hdm, ↓reduceIte]
            rw [OpenAddrTable.lookup_delete hsync.ht_wf dst d]
            by_cases hdd : d = dst
            · subst hdd
              simp only [↓reduceIte, true_iff]
              intro e he hdeq
              exact ((hmem' e).mp he).2 (hdeq.trans hdst.symm)
            · simp only [hdd, ↓reduceIte, hsync.lookup_none d]
              constructor
              · intro hall e he
                exact hall e ((hmem' e).mp he).1
              · intro hall e he hdeq
                have hne_i : e.dst ≠ es[i].dst := by rw [hdeq, hdst]; exact hdd
                exact hall e ((hmem' e).mpr ⟨he, hne_i⟩) hdeq
      · set ht1 := OpenAddrTable.delete (π (2 * cap)) ht dst
        have hwf1 : ht1.WF (π (2 * cap)) := OpenAddrTable.wf_delete hsync.ht_wf dst
        have hec1 : ht.emptyCount ≤ ht1.emptyCount :=
          OpenAddrTable.emptyCount_le_delete hsync.ht_wf dst
        have hroom_ht : 2 ≤ ht.emptyCount := hsync.ht_room
        refine ⟨hnod', by omega, by omega, ⟨hwf1, by omega, fun d j => ?_, fun d => ?_⟩⟩
        · rw [OpenAddrTable.lookup_delete hsync.ht_wf dst d]
          by_cases hdd : d = dst
          · subst hdd
            simp only [↓reduceIte, reduceCtorEq, false_iff, not_exists]
            intro hj hjdst
            have hmem_e := (hmem' (swapRemoveAt es i)[j]).mp (List.getElem_mem hj)
            exact hmem_e.2 (hjdst.trans hdst.symm)
          · simp only [hdd, ↓reduceIte, hsync.lookup_some d j]
            constructor
            · rintro ⟨hj, hjdst⟩
              have hj_ne : j ≠ i := fun h => hdd (by subst h; exact hjdst.symm.trans hdst)
              refine ⟨by omega, ?_⟩
              rw [swapRemoveAt_getElem hi (by omega)]
              simp [hj_ne, hjdst]
            · rintro ⟨hj, hjdst⟩
              rw [swapRemoveAt_getElem hi hj] at hjdst
              have hj_ne : j ≠ i := by omega
              simp only [hj_ne, ↓reduceIte] at hjdst
              exact ⟨by omega, hjdst⟩
        · rw [OpenAddrTable.lookup_delete hsync.ht_wf dst d]
          by_cases hdd : d = dst
          · subst hdd
            simp only [↓reduceIte, true_iff]
            intro e he hdeq
            exact ((hmem' e).mp he).2 (hdeq.trans hdst.symm)
          · simp only [hdd, ↓reduceIte, hsync.lookup_none d]
            constructor
            · intro hall e he
              exact hall e ((hmem' e).mp he).1
            · intro hall e he hdeq
              have hne_i : e.dst ≠ es[i].dst := by rw [hdeq, hdst]; exact hdd
              exact hall e ((hmem' e).mpr ⟨he, hne_i⟩) hdeq

/-- **Deletion lookup semantics (`main.tex:353-358`)**:
after deleting `dst`, looking up `dst` returns `none` and every other destination `dst' ≠ dst`
keeps its previous binding. -/
theorem lookupEdge_deleteEdge {V P : Type*} [DecidableEq V] {cfg : HybridConfig}
    {π : ∀ m, V → Equiv.Perm (Fin m)} {v : VertexStorage V P} (hwf : v.WF cfg π)
    (dst dst' : V) :
    (v.deleteEdge cfg π dst).lookupEdge π dst' =
      if dst' = dst then none else v.lookupEdge π dst' := by
  have hwf' := wf_deleteEdge hwf dst
  have hmem_iff : ∀ e : EdgeEntry V P, e ∈ (v.deleteEdge cfg π dst).edges ↔
      e ∈ v.edges ∧ e.dst ≠ dst := by
    intro e
    cases v with
    | type1 es =>
      dsimp only [deleteEdge]
      cases hf : linearFindIdx es dst with
      | none =>
        have habs := (linearFindIdx_spec hwf.1 dst).2.mp hf
        exact ⟨fun h => ⟨h, habs e h⟩, And.left⟩
      | some i =>
        obtain ⟨hi, hdst⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
        dsimp only [edges]
        rw [(swapRemoveAt_spec hwf.1 hi).2.2 e, hdst]
    | type2 es cap =>
      dsimp only [deleteEdge]
      cases hf : linearFindIdx es dst with
      | none =>
        have habs := (linearFindIdx_spec hwf.1 dst).2.mp hf
        exact ⟨fun h => ⟨h, habs e h⟩, And.left⟩
      | some i =>
        obtain ⟨hi, hdst⟩ := (linearFindIdx_spec hwf.1 dst).1 i |>.mp hf
        dsimp only
        have hedges : (if (swapRemoveAt es i).length ≤ cfg.th0 then type1 (swapRemoveAt es i)
            else if strictNextPow2 cfg.th0 < cap ∧ 4 * (swapRemoveAt es i).length ≤ cap then
              type2 (swapRemoveAt es i) (cap / 2)
            else type2 (swapRemoveAt es i) cap).edges = swapRemoveAt es i := by
          split_ifs <;> rfl
        rw [hedges, (swapRemoveAt_spec hwf.1 hi).2.2 e, hdst]
        rfl
    | type3 es cap ht =>
      dsimp only [deleteEdge]
      cases hf : OpenAddrTable.lookup (π (2 * cap)) ht dst with
      | none =>
        have habs := (hwf.2.2.2.lookup_none dst).mp hf
        exact ⟨fun h => ⟨h, habs e h⟩, And.left⟩
      | some i =>
        obtain ⟨hi, hdst⟩ := (hwf.2.2.2.lookup_some dst i).mp hf
        simp only [hi, ↓reduceDIte]
        have hedges : (if (swapRemoveAt es i).length ≤ cfg.th1 then
            type2 (swapRemoveAt es i) (max cfg.th1 (cap / 2))
          else if 2 * cfg.th1 < cap ∧ 4 * (swapRemoveAt es i).length ≤ cap then
            type3 (swapRemoveAt es i) (cap / 2)
              (buildIndexTable (π (2 * (cap / 2))) (swapRemoveAt es i))
          else
            type3 (swapRemoveAt es i) cap
              (if hlt : i + 1 < es.length then
                OpenAddrTable.insert (π (2 * cap))
                  (OpenAddrTable.delete (π (2 * cap)) ht dst)
                  (es[es.length - 1]'(by omega)).dst i
              else
                OpenAddrTable.delete (π (2 * cap)) ht dst)).edges = swapRemoveAt es i := by
          split_ifs <;> rfl
        rw [hedges, (swapRemoveAt_spec hwf.1 hi).2.2 e, hdst]
        rfl
  split_ifs with hdd'
  · subst hdd'
    refine (lookupEdge_eq_none_iff hwf' dst').mpr fun e he hdst' => ?_
    exact ((hmem_iff e).mp he).2 hdst'
  · cases hl : v.lookupEdge π dst' with
    | none =>
      have hall := (lookupEdge_eq_none_iff hwf dst').mp hl
      refine (lookupEdge_eq_none_iff hwf' dst').mpr fun e he hdst' => ?_
      exact hall e ((hmem_iff e).mp he).1 hdst'
    | some p =>
      have hmem := (lookupEdge_eq_some_iff hwf dst' p).mp hl
      exact (lookupEdge_eq_some_iff hwf' dst' p).mpr ((hmem_iff ⟨dst', p⟩).mpr ⟨hmem, hdd'⟩)

end VertexStorage

end Papers.arxiv_2212_11935
