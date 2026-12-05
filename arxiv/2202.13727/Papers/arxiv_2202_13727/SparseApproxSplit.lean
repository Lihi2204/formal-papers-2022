module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.SparseApproxCore
import Mathlib.Tactic.Linarith

/-!
# Subgraph Extraction Masks and Theorem 3 Single-IOC Splitting

This module provides linear-time `TimeM ℕ` subgraph-mask builders and structural edge-partition
proofs for Theorems 2 and 3 of `arXiv:2202.13727`:

## Main definitions

* `buildSuffixMask`, `buildCompWithCrossMask`, and `keepECompWithCross`: linear-time vertex and
  edge masks for extracting `(G', H_tail)` at the merge boundary `k₀ - 1`.
* `findOppositeParityPair`: `O(n + m)`-time local tree-DFS finding two neighbors `u₁, u₂ ∈ H_k`
  of the IOC root `r₀` with opposite depth parity (so `E(H_k) ∪ {s(r₀, u₁), s(r₀, u₂)}` contains
  an odd cycle).
* `keepEU0`, `keepEGrem`, `keepEU0Bool`, `buildU0Mask`, and `buildGremMask`: linear-time masks
  for Theorem 3's single-IOC split `E(H') = E(G_rem) ⊔ E(U₀)`.

## Main results

* `buildSuffixMask_spec`, `buildCompWithCrossMask_spec`, and `extractCompWithCross_props`.
* `findOppositeParityPair_spec`, `buildU0Mask_spec`, `buildGremMask_spec`, and
  `extractThm3Split_props`.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

private theorem vec_get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x)[i] = x := by
  change (v.set i.val x)[i.val] = x
  simp

private theorem vec_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : j ≠ i)
    (x : α) :
    (v.set i x)[j] = v[j] := by
  change (v.set i.val x)[j.val] = v[j.val]
  have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
  simp [hne]

private theorem fin2_beq_ne {x y : Fin 2} (h : x ≠ y) : (x == 1) ≠ (y == 1) := by
  revert x y; decide

private theorem bool_eq_of_ne_both {a b c : Bool} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  revert a b c; decide

section ExtractionMasks

private theorem finFoldM_setTrue_spec {n : ℕ} (P : Fin n → Bool) (cP : ℕ)
    (step : Vector Bool n → Fin n → TimeM ℕ (Vector Bool n))
    (hret : ∀ b u, (step b u).ret = if P u = true then b.set u true else b)
    (htime : ∀ b u, (step b u).time ≤ cP) :
    (∀ v : Fin n,
      (do let m0 ← vinit n false; finFoldM n m0 step).ret[v] = true ↔ P v = true) ∧
    (do let m0 ← vinit n false; finFoldM n m0 step).time ≤ (cP + 2) * n + 2 := by
  have hfold : ∀ (L : List (Fin n)) (b : Vector Bool n), L.Nodup →
      (∀ v ∈ L, (listFoldM L b step).ret[v] = if P v = true then true else b[v]) ∧
      (∀ v : Fin n, v ∉ L → (listFoldM L b step).ret[v] = b[v]) := by
    intro L
    induction L with
    | nil => intro b _; exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    | cons u us ih =>
      intro b hnd
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
      have hcons : (listFoldM (u :: us) b step).ret = (listFoldM us (step b u).ret step).ret := by
        simp
      rw [hcons, hret]
      obtain ⟨ih1, ih2⟩ := ih _ hus_nd
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · rw [ih2 v hu_not]
          cases hPu : P v <;> simp
        · rw [ih1 v hv']
          have hne : v ≠ u := fun h => hu_not (h ▸ hv')
          cases hPu : P u <;> cases hPv : P v <;> simp [vec_get_set_ne b hne]
      · have hne : v ≠ u := fun h => hv (h ▸ List.mem_cons_self)
        have hnot : v ∉ us := fun h => hv (List.mem_cons_of_mem u h)
        rw [ih2 v hnot]
        cases hPu : P u <;> simp [vec_get_set_ne b hne]
  obtain ⟨h1, _⟩ := hfold (List.finRange n) (vinit n false).ret (List.nodup_finRange n)
  have ht : (do let m0 ← vinit n false; finFoldM n m0 step).time ≤ (cP + 2) * n + 2 := by
    rw [TimeM.time_bind]
    have t0 : (vinit n false).time = n + 1 := rfl
    have t1 := finFoldM_time_le n (vinit n false).ret step cP htime
    have hmul : n * (cP + 1) + (n + 1) + 1 = (cP + 2) * n + 2 := by ring
    omega
  refine ⟨fun v => ?_, ht⟩
  simp only [TimeM.ret_bind, finFoldM_ret_eq]
  rw [h1 v (List.mem_finRange v)]
  have h0 : (vinit n false).ret[v] = false := by simp
  rw [h0]
  cases P v <;> simp

/-- Builds the Boolean vertex mask for the suffix `suffixVerts H k₀` (`k₀ ≤ compId[v]`). -/
def buildSuffixMask {n : ℕ} (compId : Vector ℕ n) (k₀ : ℕ) : TimeM ℕ (Vector Bool n) := do
  let m0 ← vinit n false
  finFoldM n m0 fun acc v => do
    let cv ← vget compId v
    if k₀ ≤ cv then vset acc v true else pure acc

/-- Specification of `buildSuffixMask`. -/
theorem buildSuffixMask_spec {n : ℕ} (compId : Vector ℕ n) (k₀ : ℕ) :
    (∀ v : Fin n, (buildSuffixMask compId k₀).ret[v] = true ↔ k₀ ≤ compId[v]) ∧
    (buildSuffixMask compId k₀).time ≤ 4 * n + 2 := by
  have h := finFoldM_setTrue_spec (fun v => decide (k₀ ≤ compId[v])) 2
    (fun acc v => do let cv ← vget compId v; if k₀ ≤ cv then vset acc v true else pure acc)
    (fun b u => by
      simp only [vget_bind, decide_eq_true_eq]
      split_ifs <;> rfl)
    (fun b u => by simp only [vget_bind]; split_ifs <;> simp)
  exact ⟨fun v => by simpa [buildSuffixMask] using h.1 v, by simpa [buildSuffixMask] using h.2⟩

private def markCrossNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ)
    (acc : Vector Bool n) (w : Fin n) : TimeM ℕ (Vector Bool n) := do
  let cw ← vget compId w
  if k < cw then vset acc w true else pure acc

private def markCompOuter {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (acc : Vector Bool n) (u : Fin n) : TimeM ℕ (Vector Bool n) := do
  let acc1 ← vset acc u true
  let nbrs ← vget adj u
  listFoldM nbrs acc1 (markCrossNbr compId k)

/-- Builds the Boolean vertex mask for `G' = H_k ∪ {w ∈ H_{> k} | ∃ u ∈ H_k, G.Adj u w}` in
`O(n + m)` ticks. -/
def buildCompWithCrossMask {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (k : ℕ) (verts : List (Fin n)) : TimeM ℕ (Vector Bool n) := do
  let m0 ← vinit n false
  listFoldM verts m0 (markCompOuter adj compId k)

/-- Edge mask selecting edges incident to component `k`. -/
def keepECompWithCross {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u v : Fin n) : TimeM ℕ Bool := do
  let cu ← vget compId u
  let cv ← vget compId v
  pure ((cu == k) || (cv == k))

/-- Symmetry and constant-time bound for `keepECompWithCross`. -/
theorem keepECompWithCross_spec {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u v : Fin n) :
    (keepECompWithCross compId k u v).ret = ((compId[u] == k) || (compId[v] == k)) ∧
    (keepECompWithCross compId k u v).time ≤ 2 := by
  exact ⟨rfl, by simp [keepECompWithCross]⟩

/-- Specification of `buildCompWithCrossMask`. -/
theorem buildCompWithCrossMask_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (verts : List (Fin n)) (hnd : verts.Nodup) :
    (∀ v : Fin n, (buildCompWithCrossMask A.adj compId k verts).ret[v] = true ↔
      v ∈ verts ∨ (k < compId[v] ∧ ∃ u ∈ verts, G.Adj u v)) ∧
    (buildCompWithCrossMask A.adj compId k verts).time ≤ 3 * adjListSize A.adj + 5 * n + 3 := by
  have hinner : ∀ (L : List (Fin n)) (b : Vector Bool n),
      (∀ v : Fin n, (listFoldM L b (markCrossNbr compId k)).ret[v] = true ↔
        b[v] = true ∨ (v ∈ L ∧ k < compId[v])) ∧
      (listFoldM L b (markCrossNbr compId k)).time ≤ 3 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro b; exact ⟨fun v => by simp, by simp⟩
    | cons w ws ih =>
      intro b
      have hst_r : (markCrossNbr compId k b w).ret =
          if k < compId[w] then b.set w true else b := by
        simp only [markCrossNbr, vget_bind]; split_ifs <;> rfl
      have hst_t : (markCrossNbr compId k b w).time ≤ 2 := by
        simp only [markCrossNbr, vget_bind]; split_ifs <;> simp
      have hc_r : (listFoldM (w :: ws) b (markCrossNbr compId k)).ret =
          (listFoldM ws (markCrossNbr compId k b w).ret (markCrossNbr compId k)).ret := by
        simp
      have hc_t : (listFoldM (w :: ws) b (markCrossNbr compId k)).time =
          1 + (markCrossNbr compId k b w).time +
            (listFoldM ws (markCrossNbr compId k b w).ret (markCrossNbr compId k)).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ihm, iht⟩ := ih (markCrossNbr compId k b w).ret
      refine ⟨fun v => ?_, by rw [hc_t, List.length_cons]; omega⟩
      rw [hc_r, ihm v, hst_r, List.mem_cons]
      by_cases hvw : v = w
      · subst hvw
        by_cases hkw : k < compId[v]
        · simp only [hkw, ↓reduceIte, vec_get_set_eq, true_or, true_iff]
          exact Or.inr ⟨trivial, trivial⟩
        · simp only [hkw, ↓reduceIte, and_false, or_false]
      · by_cases hkw : k < compId[w]
        · simp only [hkw, ↓reduceIte, vec_get_set_ne b hvw, hvw, false_or]
        · simp only [hkw, ↓reduceIte, hvw, false_or]
  have houter : ∀ (L : List (Fin n)) (b : Vector Bool n), L.Nodup →
      (∀ v : Fin n, (listFoldM L b (markCompOuter A.adj compId k)).ret[v] = true ↔
        b[v] = true ∨ v ∈ L ∨ (k < compId[v] ∧ ∃ u ∈ L, G.Adj u v)) ∧
      (listFoldM L b (markCompOuter A.adj compId k)).time ≤
        3 * (∑ u ∈ L.toFinset, (A.adj[u]).length) + 4 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro b _; exact ⟨fun v => by simp, by simp⟩
    | cons u us ih =>
      intro b hL
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hL
      have hu_not_f : u ∉ us.toFinset := by simpa using hu_not
      have hst_r : (markCompOuter A.adj compId k b u).ret =
          (listFoldM A.adj[u] (b.set u true) (markCrossNbr compId k)).ret := by
        simp [markCompOuter]
      have hst_t : (markCompOuter A.adj compId k b u).time ≤ 3 * (A.adj[u]).length + 3 := by
        unfold markCompOuter
        rw [TimeM.time_bind, TimeM.time_bind]
        have t1 : (vset b u true).time = 1 := rfl
        have t2 : (vget A.adj u).time = 1 := rfl
        have t3 := (hinner A.adj[u] (b.set u true)).2
        change (vset b u true).time + ((vget A.adj u).time +
          (listFoldM A.adj[u] (b.set u true) (markCrossNbr compId k)).time) ≤ _
        omega
      have hc_r : (listFoldM (u :: us) b (markCompOuter A.adj compId k)).ret =
          (listFoldM us (markCompOuter A.adj compId k b u).ret
            (markCompOuter A.adj compId k)).ret := by simp
      have hc_t : (listFoldM (u :: us) b (markCompOuter A.adj compId k)).time =
          1 + (markCompOuter A.adj compId k b u).time +
            (listFoldM us (markCompOuter A.adj compId k b u).ret
              (markCompOuter A.adj compId k)).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ihm, iht⟩ := ih (markCompOuter A.adj compId k b u).ret hus_nd
      refine ⟨fun v => ?_, by
        rw [hc_t, List.toFinset_cons, Finset.sum_insert hu_not_f, List.length_cons]; omega⟩
      rw [hc_r, ihm v, hst_r, (hinner A.adj[u] (b.set u true)).1 v, A.mem_iff]
      by_cases hvu : v = u
      · subst hvu
        simp
      · simp only [vec_get_set_ne b hvu, List.mem_cons, hvu, false_or]
        constructor
        · rintro ((hb | ⟨huv, hkv⟩) | hmem | ⟨hkv, x, hx, hxv⟩)
          · exact Or.inl hb
          · exact Or.inr (Or.inr ⟨hkv, u, Or.inl rfl, huv⟩)
          · exact Or.inr (Or.inl hmem)
          · exact Or.inr (Or.inr ⟨hkv, x, Or.inr hx, hxv⟩)
        · rintro (hb | hmem | ⟨hkv, x, rfl | hx, hxv⟩)
          · exact Or.inl (Or.inl hb)
          · exact Or.inr (Or.inl hmem)
          · exact Or.inl (Or.inr ⟨hxv, hkv⟩)
          · exact Or.inr (Or.inr ⟨hkv, x, hx, hxv⟩)
  obtain ⟨hm, ht⟩ := houter verts (vinit n false).ret hnd
  have hsum_le : (∑ u ∈ verts.toFinset, (A.adj[u]).length) ≤ adjListSize A.adj :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hlen_le : verts.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hnd]
    simpa using Finset.card_le_univ verts.toFinset
  have htime : (buildCompWithCrossMask A.adj compId k verts).time ≤
      3 * adjListSize A.adj + 5 * n + 3 := by
    unfold buildCompWithCrossMask
    rw [TimeM.time_bind]
    have t0 : (vinit n false).time = n + 1 := rfl
    change (vinit n false).time +
      (listFoldM verts (vinit n false).ret (markCompOuter A.adj compId k)).time ≤ _
    omega
  refine ⟨fun v => ?_, htime⟩
  have h0 : (vinit n false).ret[v] = false := by simp
  simpa [buildCompWithCrossMask, h0] using hm v

/-- Structural properties of the `(G', H_tail)` edge-disjoint decomposition at merge boundary
`k = k₀ - 1`: connectedness of `G'`, exact edge partition of `G[H_{≥ k}]`, and non-bipartiteness
of `G'` when `H_k` is an IOC tree. -/
theorem extractCompWithCross_props {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    {k : ℕ} (hk : k + 1 < comps.length)
    (E₁ E₂ : ExtractedGraph n)
    (hinj₁ : Function.Injective (fun i : Fin E₁.k => E₁.toOrig[i]))
    (hsurj₁ : ∀ v : Fin n, (∃ i : Fin E₁.k, E₁.toOrig[i] = v) ↔
      v ∈ (comps[k]'(Nat.lt_of_succ_lt hk)).verts ∨
        (k < compId[v] ∧ ∃ u ∈ (comps[k]'(Nat.lt_of_succ_lt hk)).verts, G.Adj u v))
    (hsurj₂ : ∀ v : Fin n, (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ k + 1 ≤ compId[v]) :
    let H := tbdFinsets comps
    let kE₁ : Fin n → Fin n → Bool := fun u v => (compId[u] == k) || (compId[v] == k)
    let hsym₁ : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u := fun u v _ => Bool.or_comm _ _
    let G₁ := maskedSimpleGraph G kE₁ hsym₁ E₁
    G₁.Connected ∧
    (∀ v : Fin n, (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ v ∈ suffixVerts H (k + 1)) ∧
    Disjoint (liftedExtractedEdges G kE₁ hsym₁ E₁)
      (liftedExtractedEdges G (fun _ _ => true) (fun _ _ _ => rfl) E₂) ∧
    inducedEdges G (suffixVerts H k) =
      liftedExtractedEdges G kE₁ hsym₁ E₁ ∪
        liftedExtractedEdges G (fun _ _ => true) (fun _ _ _ => rfl) E₂ ∧
    (IsIOCTree G H k (by rw [tbdFinsets_length]; exact Nat.lt_of_succ_lt hk) →
      ¬ G₁.IsBipartite) := by
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hk_lt : k < comps.length := Nat.lt_of_succ_lt hk
  have hk_H : k < H.length := by omega
  have hHk_eq : H[k]'hk_H = (comps[k]'hk_lt).verts.toFinset := tbdFinsets_getElem comps k hk_H
  have hcid_eq : ∀ (j : ℕ) (hj : j < H.length) (v : Fin n), compId[v] = j ↔ v ∈ H[j]'hj := by
    intro j hj v
    obtain ⟨S, hS, hvS⟩ := htbd.cover v
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hS
    have hm_c : m < comps.length := by omega
    have hvm : v ∈ (comps[m]'hm_c).verts := by
      rw [tbdFinsets_getElem] at hvS; exact List.mem_toFinset.mp hvS
    have hcm : compId[v] = m := hcid m hm_c v hvm
    rw [hcm]
    constructor
    · rintro rfl; exact hvS
    · intro hvj
      by_contra hne
      exact Finset.disjoint_left.mp (htbd.disjoint_getElem hm hj hne) hvS hvj
  have hcid_ge : ∀ (j : ℕ) (v : Fin n), j ≤ compId[v] ↔ v ∈ suffixVerts H j := by
    intro j v
    obtain ⟨S, hS, hvS⟩ := htbd.cover v
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hS
    have hcm : compId[v] = m := (hcid_eq m hm v).mpr hvS
    rw [hcm, mem_suffixVerts]
    constructor
    · intro hjm; exact ⟨m, hjm, hm, hvS⟩
    · rintro ⟨m', hjm', hm', hvm'⟩
      have heq : m = m' := by
        by_contra hne
        exact Finset.disjoint_left.mp (htbd.disjoint_getElem hm hm' hne) hvS hvm'
      omega
  have hcid_gt : ∀ v : Fin n, k < compId[v] ↔ v ∈ suffixVerts H (k + 1) := fun v => by
    have : k < compId[v] ↔ k + 1 ≤ compId[v] := Nat.succ_le_iff.symm
    rw [this, hcid_ge (k + 1) v]
  have hsurj₂' : ∀ v : Fin n, (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ v ∈ suffixVerts H (k + 1) :=
    fun v => (hsurj₂ v).trans (hcid_ge (k + 1) v)
  have hHk_conn : (G.induce (H[k]'hk_H : Set (Fin n))).Connected := by
    rcases htbd.init_ioc_or_cb k (by omega) with hioc | hcb
    · exact (isIOCTree_iff.mp hioc).2.1.1
    · exact (isCBGraph_iff.mp hcb).1
  let kE₁ : Fin n → Fin n → Bool := fun u v => (compId[u] == k) || (compId[v] == k)
  let hsym₁ : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u := fun u v _ => Bool.or_comm _ _
  let G₁ := maskedSimpleGraph G kE₁ hsym₁ E₁
  have hG₁_conn : G₁.Connected := by
    obtain ⟨u₀, hu₀⟩ := htbd.nonempty_parts (H[k]'hk_H) (List.getElem_mem hk_H)
    have hu₀_v : u₀ ∈ (comps[k]'hk_lt).verts := by rwa [hHk_eq, List.mem_toFinset] at hu₀
    obtain ⟨i₀, hi₀⟩ := (hsurj₁ u₀).mpr (Or.inl hu₀_v)
    have : Nonempty (Fin E₁.k) := ⟨i₀⟩
    have hreach_in_Hk : ∀ (x y : Fin n) (hx : x ∈ H[k]'hk_H) (hy : y ∈ H[k]'hk_H),
        ∀ (ix iy : Fin E₁.k), E₁.toOrig[ix] = x → E₁.toOrig[iy] = y → G₁.Reachable ix iy := by
      intro x y hx hy
      obtain ⟨p⟩ := hHk_conn ⟨x, hx⟩ ⟨y, hy⟩
      have hwalk : ∀ {a b : (H[k]'hk_H : Set (Fin n))}
          (q : (G.induce (H[k]'hk_H : Set (Fin n))).Walk a b)
          (ia ib : Fin E₁.k), E₁.toOrig[ia] = a.1 → E₁.toOrig[ib] = b.1 → G₁.Reachable ia ib := by
        intro a b q
        induction q with
        | nil =>
          intro ia ib ha hb
          have : ia = ib := hinj₁ (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ ha₁₂ rest ih =>
          intro ia ic ha hc
          have hmem_v : ∀ z : Fin n, z ∈ H[k]'hk_H → z ∈ (comps[k]'hk_lt).verts :=
            fun z hz => List.mem_toFinset.mp (hHk_eq ▸ hz)
          have ha₂_v : a₂.1 ∈ (comps[k]'hk_lt).verts := hmem_v a₂.1 (Finset.mem_coe.mp a₂.2)
          obtain ⟨ib, hb⟩ := (hsurj₁ a₂.1).mpr (Or.inl ha₂_v)
          have hadj₁ : G₁.Adj ia ib := by
            rw [maskedSimpleGraph_adj, ha, hb]
            refine ⟨ha₁₂, ?_⟩
            have hc1 : compId[a₁.1] = k := (hcid_eq k hk_H a₁.1).mpr (Finset.mem_coe.mp a₁.2)
            simp only [kE₁, Bool.or_eq_true, beq_iff_eq]
            exact Or.inl hc1
          exact hadj₁.reachable.trans (ih ib ic hb hc)
      exact hwalk p
    have hreach_i₀ : ∀ i : Fin E₁.k, G₁.Reachable i₀ i := by
      intro i
      rcases (hsurj₁ E₁.toOrig[i]).mp ⟨i, rfl⟩ with hv | ⟨_, u, hu_v, huv⟩
      · exact hreach_in_Hk u₀ E₁.toOrig[i] hu₀
          (by rw [hHk_eq, List.mem_toFinset]; exact hv) i₀ i hi₀ rfl
      · obtain ⟨iu, hiu⟩ := (hsurj₁ u).mpr (Or.inl hu_v)
        have h1 : G₁.Reachable i₀ iu := hreach_in_Hk u₀ u hu₀
          (by rw [hHk_eq, List.mem_toFinset]; exact hu_v) i₀ iu hi₀ hiu
        have hadj : G₁.Adj iu i := by
          rw [maskedSimpleGraph_adj, hiu]
          refine ⟨huv, ?_⟩
          have hcu : compId[u] = k := hcid k hk_lt u hu_v
          simp only [kE₁, Bool.or_eq_true, beq_iff_eq]
          exact Or.inl hcu
        exact h1.trans hadj.reachable
    exact ⟨fun a b => (hreach_i₀ a).symm.trans (hreach_i₀ b)⟩
  have hdisj_E : Disjoint (liftedExtractedEdges G kE₁ hsym₁ E₁)
      (liftedExtractedEdges G (fun _ _ => true) (fun _ _ _ => rfl) E₂) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    refine Sym2.ind (fun a b hab1 hab2 => ?_) e h1 h2
    obtain ⟨_, hkE, _, _⟩ := mem_liftedExtractedEdges_mk.mp hab1
    obtain ⟨_, _, ha₂, hb₂⟩ := mem_liftedExtractedEdges_mk.mp hab2
    have ha_s : k + 1 ≤ compId[a] := (hsurj₂ a).mp ha₂
    have hb_s : k + 1 ≤ compId[b] := (hsurj₂ b).mp hb₂
    simp only [kE₁, Bool.or_eq_true, beq_iff_eq] at hkE
    omega
  have hpart_E : inducedEdges G (suffixVerts H k) =
      liftedExtractedEdges G kE₁ hsym₁ E₁ ∪
        liftedExtractedEdges G (fun _ _ => true) (fun _ _ _ => rfl) E₂ := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [Finset.mem_union, mem_inducedEdges_mk, mem_liftedExtractedEdges_mk]
    have hsuf_union : suffixVerts H k = H[k]'hk_H ∪ suffixVerts H (k + 1) := by
      rw [suffixVerts_eq_union hk_H, strictSuffixVerts_eq]
    constructor
    · rintro ⟨hab, ha, hb⟩
      rw [hsuf_union, Finset.mem_union] at ha hb
      rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
      · left
        have hca : compId[a] = k := (hcid_eq k hk_H a).mpr ha1
        have ha_v : a ∈ (comps[k]'hk_lt).verts := by rwa [hHk_eq, List.mem_toFinset] at ha1
        have hb_v : b ∈ (comps[k]'hk_lt).verts := by rwa [hHk_eq, List.mem_toFinset] at hb1
        exact ⟨hab, by simp only [kE₁, Bool.or_eq_true, beq_iff_eq]; exact Or.inl hca,
          (hsurj₁ a).mpr (Or.inl ha_v), (hsurj₁ b).mpr (Or.inl hb_v)⟩
      · left
        have hca : compId[a] = k := (hcid_eq k hk_H a).mpr ha1
        have ha_v : a ∈ (comps[k]'hk_lt).verts := by rwa [hHk_eq, List.mem_toFinset] at ha1
        have hcb : k < compId[b] := (hcid_gt b).mpr hb2
        exact ⟨hab, by simp only [kE₁, Bool.or_eq_true, beq_iff_eq]; exact Or.inl hca,
          (hsurj₁ a).mpr (Or.inl ha_v), (hsurj₁ b).mpr (Or.inr ⟨hcb, a, ha_v, hab⟩)⟩
      · left
        have hcb : compId[b] = k := (hcid_eq k hk_H b).mpr hb1
        have hb_v : b ∈ (comps[k]'hk_lt).verts := by rwa [hHk_eq, List.mem_toFinset] at hb1
        have hca : k < compId[a] := (hcid_gt a).mpr ha2
        exact ⟨hab, by simp only [kE₁, Bool.or_eq_true, beq_iff_eq]; exact Or.inr hcb,
          (hsurj₁ a).mpr (Or.inr ⟨hca, b, hb_v, hab.symm⟩), (hsurj₁ b).mpr (Or.inl hb_v)⟩
      · right
        exact ⟨hab, trivial, (hsurj₂' a).mpr ha2, (hsurj₂' b).mpr hb2⟩
    · rintro (⟨hab, _, ha₁, hb₁⟩ | ⟨hab, _, ha₂, hb₂⟩)
      · have hmem_suf : ∀ v, (∃ i : Fin E₁.k, E₁.toOrig[i] = v) → v ∈ suffixVerts H k := by
          intro v hv
          rw [hsuf_union, Finset.mem_union]
          rcases (hsurj₁ v).mp hv with h1 | ⟨h2, _, _⟩
          · exact Or.inl (by rw [hHk_eq, List.mem_toFinset]; exact h1)
          · exact Or.inr ((hcid_gt v).mp h2)
        exact ⟨hab, hmem_suf a ha₁, hmem_suf b hb₁⟩
      · exact ⟨hab, by rw [hsuf_union]; exact Finset.mem_union_right _ ((hsurj₂' a).mp ha₂),
          by rw [hsuf_union]; exact Finset.mem_union_right _ ((hsurj₂' b).mp hb₂)⟩
  have hnot_bip : IsIOCTree G H k hk_H → ¬ G₁.IsBipartite := by
    intro hioc hbip
    obtain ⟨_, hTk, r, hr_str, hodd⟩ := isIOCTree_iff.mp hioc
    have hr_gt : k < compId[r] := (hcid_gt r).mpr (by simpa [strictSuffixVerts_eq] using hr_str)
    obtain ⟨u₀, C, hC_cyc, _⟩ := hasOddCycle_iff.mp hodd
    obtain ⟨col⟩ := hbip
    have hnot_bip_r : ¬ (G.induce (insert r (H[k]'hk_H : Set (Fin n)))).IsBipartite :=
      hasOddCycle_iff_not_isBipartite.mp hodd
    have hr_adj_Hk : ∃ u ∈ (comps[k]'hk_lt).verts, G.Adj u r := by
      obtain ⟨_, _, u₁, _, hu₁, _, _, _, _, _, _, hru₁, _, _⟩ :=
        oddCycle_in_insert_tree_two_edges hTk hC_cyc
      exact ⟨u₁, by rwa [hHk_eq, List.mem_toFinset] at hu₁, hru₁.symm⟩
    have hr_in_E₁ : ∃ ir : Fin E₁.k, E₁.toOrig[ir] = r :=
      (hsurj₁ r).mpr (Or.inr ⟨hr_gt, hr_adj_Hk⟩)
    have hmem_v : ∀ z : Fin n, z ∈ H[k]'hk_H → z ∈ (comps[k]'hk_lt).verts :=
      fun z hz => List.mem_toFinset.mp (hHk_eq ▸ hz)
    have hmem_E₁ : ∀ x : (insert r (H[k]'hk_H : Set (Fin n)) : Set (Fin n)),
        ∃ ix : Fin E₁.k, E₁.toOrig[ix] = x.1 := by
      intro x
      rcases Set.mem_insert_iff.mp x.2 with hxr | hxH
      · rw [hxr]; exact hr_in_E₁
      · exact (hsurj₁ x.1).mpr (Or.inl (hmem_v x.1 (Finset.mem_coe.mp hxH)))
    apply hnot_bip_r
    refine ⟨⟨fun x => col (hmem_E₁ x).choose, fun {x y} hxy => ?_⟩⟩
    apply col.valid
    rw [maskedSimpleGraph_adj, (hmem_E₁ x).choose_spec, (hmem_E₁ y).choose_spec]
    refine ⟨hxy, ?_⟩
    simp only [kE₁, Bool.or_eq_true, beq_iff_eq]
    rcases Set.mem_insert_iff.mp x.2 with hxr | hxH
    · rcases Set.mem_insert_iff.mp y.2 with hyr | hyH
      · exact absurd (hxr.trans hyr.symm) (G.ne_of_adj hxy)
      · exact Or.inr ((hcid_eq k hk_H y.1).mpr (Finset.mem_coe.mp hyH))
    · exact Or.inl ((hcid_eq k hk_H x.1).mpr (Finset.mem_coe.mp hxH))
  exact ⟨hG₁_conn, hsurj₂', hdisj_E, hpart_E, hnot_bip⟩

end ExtractionMasks

section Thm3Split

private def scanOppNbr {n : ℕ} (compId : Vector ℕ n) (dep : Vector ℕ n) (k : ℕ)
    (acc : Option (Fin n) × Option (Fin n)) (w : Fin n) :
    TimeM ℕ (Option (Fin n) × Option (Fin n)) := do
  let cw ← vget compId w
  if cw == k then
    let dw ← vget dep w
    if dw % 2 == 0 then pure (some w, acc.2)
    else pure (acc.1, some w)
  else pure acc

private def pairToOpt {α : Type*} : Option α × Option α → Option (α × α)
  | (some a, some b) => some (a, b)
  | _ => none

/-- Runs a local tree-DFS on IOC tree component `k` and scans `adj[r₀]` to find two neighbors
`u₁, u₂ ∈ H_k` of `r₀` with opposite tree-depth parity (so `E(H_k) ∪ {s(r₀, u₁), s(r₀, u₂)}`
contains an odd cycle), in `O(n + m)` ticks. -/
def findOppositeParityPair {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (k : ℕ) (verts : List (Fin n)) (r₀ : Fin n) : TimeM ℕ (Option (Fin n × Fin n)) := do
  match verts with
  | [] => pure none
  | u₀ :: _ =>
    let vis0 ← vinit n false
    let dep0 ← vinit n 0
    let par0 ← vinit n u₀
    let vis1 ← vset vis0 u₀ true
    let dfs ← treeDFSLoop adj compId k verts.length ⟨vis1, dep0, par0⟩ [u₀]
    let nbrs ← vget adj r₀
    let pair ← listFoldM nbrs (none, none) (scanOppNbr compId dfs.dep k)
    pure (pairToOpt pair)

private def oppInitState {n : ℕ} (u₀ : Fin n) : TreeDFSState n :=
  ⟨(vinit n false).ret.set u₀.val true u₀.isLt, (vinit n 0).ret, (vinit n u₀).ret⟩

private theorem findOppositeParityPair_unfold {n : ℕ} (adj : Vector (List (Fin n)) n)
    (compId : Vector ℕ n) (k : ℕ) (u₀ : Fin n) (rest : List (Fin n)) (r₀ : Fin n) :
    (findOppositeParityPair adj compId k (u₀ :: rest) r₀).ret =
      pairToOpt (listFoldM adj[r₀] (none, none)
        (scanOppNbr compId (treeDFSLoop adj compId k (u₀ :: rest).length
          (oppInitState u₀) [u₀]).ret.dep k)).ret ∧
    (findOppositeParityPair adj compId k (u₀ :: rest) r₀).time =
      (n + 1) + ((n + 1) + ((n + 1) + (1 +
        ((treeDFSLoop adj compId k (u₀ :: rest).length (oppInitState u₀) [u₀]).time +
          (1 + (listFoldM adj[r₀] (none, none)
            (scanOppNbr compId (treeDFSLoop adj compId k (u₀ :: rest).length
              (oppInitState u₀) [u₀]).ret.dep k)).time))))) := by
  exact ⟨rfl, by simp [findOppositeParityPair, oppInitState]⟩

private theorem combine_opp_time {n d1 d2 d3 m : ℕ}
    (h1 : d1 ≤ 6 * m + 4 * n + 1) (h2 : d2 ≤ 4 * d3 + 1) (h3 : d3 ≤ m) :
    (n + 1) + ((n + 1) + ((n + 1) + (1 + (d1 + (1 + d2))))) ≤ 10 * m + 7 * n + 10 := by
  omega

private theorem treeDFSPot_le_adjList {n : ℕ} (adj : Vector (List (Fin n)) n)
    (S : Finset (Fin n)) (vis : Vector Bool n) (stk : List (Fin n)) :
    treeDFSPot adj S vis stk ≤ 6 * adjListSize adj + 4 * n := by
  calc treeDFSPot adj S vis stk
      ≤ ∑ v ∈ S, (6 * (adj[v]).length + 4) := treeDFSPot_le _ _ _ _
    _ = 6 * (∑ v ∈ S, (adj[v]).length) + 4 * S.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ 6 * adjListSize adj + 4 * n := by
        have h1 : (∑ v ∈ S, (adj[v]).length) ≤ adjListSize adj :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have h2 : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega

private theorem deg_le_adjListSize {n : ℕ} (adj : Vector (List (Fin n)) n) (v : Fin n) :
    (adj[v]).length ≤ adjListSize adj :=
  Finset.single_le_sum (f := fun u : Fin n => (adj[u]).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

/-- Specification of `findOppositeParityPair`: for an IOC tree `S = H_k` with root `r₀ ∉ S`,
returns `some (u₁, u₂)` with `u₁, u₂ ∈ S`, `u₁ ≠ u₂`, `G.Adj u₁ r₀`, `G.Adj u₂ r₀`, and a proper
2-coloring `colS` of `G[S]` giving opposite colors to `u₁` and `u₂`, in `O(n + m)` ticks. -/
theorem findOppositeParityPair_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (verts : List (Fin n))
    (hnd : verts.Nodup) (hne : verts ≠ [])
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ verts.toFinset)
    (htree : (G.induce (verts.toFinset : Set (Fin n))).IsTree)
    (r₀ : Fin n) (hr_not : r₀ ∉ verts.toFinset)
    (hodd : HasOddCycle (G.induce ((insert r₀ verts.toFinset : Finset (Fin n)) : Set (Fin n)))) :
    (∃ u₁ u₂ : Fin n,
      (findOppositeParityPair A.adj compId k verts r₀).ret = some (u₁, u₂) ∧
      u₁ ∈ verts.toFinset ∧ u₂ ∈ verts.toFinset ∧ u₁ ≠ u₂ ∧
      G.Adj u₁ r₀ ∧ G.Adj u₂ r₀ ∧
      ∃ colS : Fin n → Bool,
        (∀ x ∈ verts.toFinset, ∀ y ∈ verts.toFinset, G.Adj x y → colS x ≠ colS y) ∧
        colS u₁ ≠ colS u₂) ∧
    (findOppositeParityPair A.adj compId k verts r₀).time ≤
      10 * adjListSize A.adj + 7 * n + 10 := by
  cases verts with
  | nil => exact absurd rfl hne
  | cons u₀ rest =>
    set S : Finset (Fin n) := (u₀ :: rest).toFinset
    have hu₀S : u₀ ∈ S := List.mem_toFinset.mpr List.mem_cons_self
    have hcardS : S.card = (u₀ :: rest).length := List.toFinset_card_of_nodup hnd
    let st0 : TreeDFSState n := oppInitState u₀
    have hst0_vis : ∀ w : Fin n, st0.vis[w] = true ↔ w = u₀ := fun w => by
      dsimp only [st0, oppInitState]
      by_cases hw : w = u₀
      · subst hw; simp
      · simp [vec_get_set_ne _ hw, hw]
    have hrem0 : (treeRemSet S st0.vis [u₀]).card = S.card := by
      have heq : treeRemSet S st0.vis [u₀] = S := by
        ext w
        simp only [mem_treeRemSet, List.mem_singleton, and_iff_left_iff_imp]
        intro _
        by_cases hw : w = u₀
        · exact Or.inr hw
        · left
          cases h : st0.vis[w] with
          | false => rfl
          | true => exact absurd ((hst0_vis w).mp h) hw
      rw [heq]
    have hpar0 : TreeParInv G S u₀ st0 := by
      rw [treeParInv_iff]
      intro w _ hvw
      have hwu : w = u₀ := (hst0_vis w).mp hvw
      subst hwu
      exact Or.inl ⟨rfl, by simp [st0, oppInitState], by simp [st0, oppInitState]⟩
    have hfront0 : ∀ x ∈ S, st0.vis[x] = true → x ∉ [u₀] →
        ∀ y ∈ S, G.Adj x y → st0.vis[y] = true := fun x _ hxv hxnot =>
      absurd ((hst0_vis x).mp hxv) (by simpa using hxnot)
    obtain ⟨_, hmon, hpar_dfs, hclosed, ht_dfs⟩ :=
      treeDFSLoop_spec A compId k S u₀ hcid (u₀ :: rest).length st0 [u₀]
        (by rw [hrem0, hcardS]) ((hst0_vis u₀).mpr rfl) (List.nodup_singleton u₀)
        (fun w hw => by
          rcases List.mem_singleton.mp hw with rfl
          exact ⟨hu₀S, (hst0_vis w).mpr rfl⟩)
        hpar0 hfront0
    set dfs := (treeDFSLoop A.adj compId k (u₀ :: rest).length st0 [u₀]).ret
    have hall_vis : ∀ w ∈ S, dfs.vis[w] = true :=
      all_vis_of_connected htree.1 hclosed hu₀S (hmon u₀ ((hst0_vis u₀).mpr rfl)).1
    have htree_dep : ∀ w ∈ S,
        (w = u₀ ∧ dfs.dep[w] = 0 ∧ dfs.par[w] = u₀) ∨
        (w ≠ u₀ ∧ dfs.par[w] ∈ S ∧ G.Adj dfs.par[w] w ∧ dfs.dep[w] = dfs.dep[dfs.par[w]] + 1) := by
      intro w hwS
      rcases (treeParInv_iff.mp hpar_dfs) w hwS (hall_vis w hwS) with h | ⟨h1, h2, _, h4, h5⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h4, h5⟩
    have hcol_prop : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
        (dfs.dep[x] % 2 == 1) ≠ (dfs.dep[y] % 2 == 1) :=
      fun x hx y hy hxy => dep_adj_parity_ne htree.2 hu₀S htree_dep hx hy hxy
    have hscan : ∀ (L : List (Fin n)) (acc : Option (Fin n) × Option (Fin n)),
        let r := (listFoldM L acc (scanOppNbr compId dfs.dep k)).ret
        (∀ a, r.1 = some a → acc.1 = some a ∨ (a ∈ L ∧ a ∈ S ∧ dfs.dep[a] % 2 = 0)) ∧
        (∀ b, r.2 = some b → acc.2 = some b ∨ (b ∈ L ∧ b ∈ S ∧ dfs.dep[b] % 2 = 1)) ∧
        ((∃ w ∈ L, w ∈ S ∧ dfs.dep[w] % 2 = 0) → r.1.isSome = true) ∧
        ((∃ w ∈ L, w ∈ S ∧ dfs.dep[w] % 2 = 1) → r.2.isSome = true) ∧
        (acc.1.isSome = true → r.1.isSome = true) ∧
        (acc.2.isSome = true → r.2.isSome = true) ∧
        (listFoldM L acc (scanOppNbr compId dfs.dep k)).time ≤ 4 * L.length + 1 := by
      intro L
      induction L with
      | nil =>
        intro acc
        exact ⟨fun _ h => Or.inl h, fun _ h => Or.inl h, (fun ⟨_, h, _⟩ => by cases h),
          (fun ⟨_, h, _⟩ => by cases h), id, id, by simp ⟩
      | cons w ws ih =>
        intro acc
        have hst_r : (scanOppNbr compId dfs.dep k acc w).ret =
            if compId[w] == k then
              if dfs.dep[w] % 2 == 0 then (some w, acc.2) else (acc.1, some w)
            else acc := by
          unfold scanOppNbr
          simp only [vget_bind]
          cases h1 : (compId[w] == k) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
          | true =>
            simp only [↓reduceIte]
            cases h2 : (dfs.dep[w] % 2 == 0) <;> simp only [↓reduceIte, Bool.false_eq_true,
              TimeM.ret_pure]
        have hst_t : (scanOppNbr compId dfs.dep k acc w).time ≤ 3 := by
          unfold scanOppNbr
          simp only [vget_bind]
          cases h1 : (compId[w] == k) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]; omega
          | true =>
            simp only [↓reduceIte]
            cases h2 : (dfs.dep[w] % 2 == 0) <;>
              (simp only [↓reduceIte, Bool.false_eq_true, TimeM.time_pure]; omega)
        have hc_r : (listFoldM (w :: ws) acc (scanOppNbr compId dfs.dep k)).ret =
            (listFoldM ws (scanOppNbr compId dfs.dep k acc w).ret
              (scanOppNbr compId dfs.dep k)).ret := by simp
        have hc_t : (listFoldM (w :: ws) acc (scanOppNbr compId dfs.dep k)).time =
            1 + (scanOppNbr compId dfs.dep k acc w).time +
              (listFoldM ws (scanOppNbr compId dfs.dep k acc w).ret
                (scanOppNbr compId dfs.dep k)).time := by
          simp only [listFoldM_cons_time]; omega
        obtain ⟨i1, i2, i3, i4, i5, i6, it⟩ := ih (scanOppNbr compId dfs.dep k acc w).ret
        dsimp only
        rw [hc_r, hc_t, List.length_cons]
        refine ⟨fun a ha => ?_, fun b hb => ?_, fun hex => ?_, fun hex => ?_,
          fun ha => ?_, fun hb => ?_, by omega⟩
        · rcases i1 a ha with hprev | ⟨hmem, hS, hp⟩
          · rw [hst_r] at hprev
            by_cases hcw : compId[w] = k
            · have hbe : (compId[w] == k) = true := beq_iff_eq.mpr hcw
              simp only [hbe, ↓reduceIte] at hprev
              by_cases hp0 : dfs.dep[w] % 2 = 0
              · have hbp : (dfs.dep[w] % 2 == 0) = true := beq_iff_eq.mpr hp0
                simp only [hbp, ↓reduceIte, Option.some.injEq] at hprev
                subst hprev
                exact Or.inr ⟨List.mem_cons_self, (hcid w).mp hcw, hp0⟩
              · have hbp : (dfs.dep[w] % 2 == 0) = false := beq_false_of_ne hp0
                simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hprev
                exact Or.inl hprev
            · have hbe : (compId[w] == k) = false := beq_false_of_ne hcw
              simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hprev
              exact Or.inl hprev
          · exact Or.inr ⟨List.mem_cons_of_mem w hmem, hS, hp⟩
        · rcases i2 b hb with hprev | ⟨hmem, hS, hp⟩
          · rw [hst_r] at hprev
            by_cases hcw : compId[w] = k
            · have hbe : (compId[w] == k) = true := beq_iff_eq.mpr hcw
              simp only [hbe, ↓reduceIte] at hprev
              by_cases hp0 : dfs.dep[w] % 2 = 0
              · have hbp : (dfs.dep[w] % 2 == 0) = true := beq_iff_eq.mpr hp0
                simp only [hbp, ↓reduceIte] at hprev
                exact Or.inl hprev
              · have hbp : (dfs.dep[w] % 2 == 0) = false := beq_false_of_ne hp0
                simp only [hbp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hprev
                subst hprev
                exact Or.inr ⟨List.mem_cons_self, (hcid w).mp hcw, by omega⟩
            · have hbe : (compId[w] == k) = false := beq_false_of_ne hcw
              simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hprev
              exact Or.inl hprev
          · exact Or.inr ⟨List.mem_cons_of_mem w hmem, hS, hp⟩
        · obtain ⟨z, hz, hzS, hzp⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · apply i5
            rw [hst_r]
            have hbe : (compId[z] == k) = true := beq_iff_eq.mpr ((hcid z).mpr hzS)
            have hbp : (dfs.dep[z] % 2 == 0) = true := beq_iff_eq.mpr hzp
            rw [hbe, hbp]; rfl
          · exact i3 ⟨z, hz', hzS, hzp⟩
        · obtain ⟨z, hz, hzS, hzp⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · apply i6
            rw [hst_r]
            have hbe : (compId[z] == k) = true := beq_iff_eq.mpr ((hcid z).mpr hzS)
            have hbp : (dfs.dep[z] % 2 == 0) = false := beq_false_of_ne (by omega)
            rw [hbe, hbp]; rfl
          · exact i4 ⟨z, hz', hzS, hzp⟩
        · apply i5
          rw [hst_r]
          split_ifs <;> simp [ha]
        · apply i6
          rw [hst_r]
          split_ifs <;> simp [hb]
    have hnot_same : ∀ b : Bool, ∃ w ∈ A.adj[r₀], w ∈ S ∧ (dfs.dep[w] % 2 == 1) = b := by
      intro b
      by_contra hno
      push Not at hno
      have hnot_bip : ¬ (G.induce ((insert r₀ S : Finset (Fin n)) : Set (Fin n))).IsBipartite :=
        hasOddCycle_iff_not_isBipartite.mp hodd
      apply hnot_bip
      let f : Fin n → Fin 2 := fun v =>
        if v = r₀ then (if b then (1 : Fin 2) else 0)
        else if dfs.dep[v] % 2 == 1 then 1 else 0
      have hf_r0 : f r₀ = if b then 1 else 0 := by simp [f]
      have hf_ne : ∀ v : Fin n, v ≠ r₀ → f v = if dfs.dep[v] % 2 == 1 then 1 else 0 :=
        fun v hv => by simp [f, hv]
      refine ⟨⟨fun v => f v.1, fun {x y} hxy => ?_⟩⟩
      have hne_xy : x.1 ≠ y.1 := G.ne_of_adj hxy
      have hadj_xy : G.Adj x.1 y.1 := hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxr | hxS <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyr | hyS
      · exact absurd (hxr.trans hyr.symm) hne_xy
      · have hyne : y.1 ≠ r₀ := fun h => hr_not (h ▸ hyS)
        have hry : G.Adj r₀ y.1 := Eq.mp (congrArg (fun z => G.Adj z y.1) hxr) hadj_xy
        have hnb := hno y.1 ((A.mem_iff r₀ y.1).mpr hry) hyS
        rw [hxr, hf_r0, hf_ne y.1 hyne]
        cases b <;> cases h1 : (dfs.dep[y.1] % 2 == 1) <;>
          first | exact absurd h1 hnb | decide
      · have hxne : x.1 ≠ r₀ := fun h => hr_not (h ▸ hxS)
        have hrx : G.Adj r₀ x.1 := Eq.mp (congrArg (fun z => G.Adj z x.1) hyr) hadj_xy.symm
        have hnb := hno x.1 ((A.mem_iff r₀ x.1).mpr hrx) hxS
        rw [hyr, hf_r0, hf_ne x.1 hxne]
        cases b <;> cases h1 : (dfs.dep[x.1] % 2 == 1) <;>
          first | exact absurd h1 hnb | decide
      · have hxne : x.1 ≠ r₀ := fun h => hr_not (h ▸ hxS)
        have hyne : y.1 ≠ r₀ := fun h => hr_not (h ▸ hyS)
        have hpar := hcol_prop x.1 hxS y.1 hyS hadj_xy
        rw [hf_ne x.1 hxne, hf_ne y.1 hyne]
        cases h1 : (dfs.dep[x.1] % 2 == 1) <;> cases h2 : (dfs.dep[y.1] % 2 == 1)
        · exact absurd (h1.trans h2.symm) hpar
        · decide
        · decide
        · exact absurd (h1.trans h2.symm) hpar
    have hboth : (∃ w ∈ A.adj[r₀], w ∈ S ∧ dfs.dep[w] % 2 = 0) ∧
        (∃ w ∈ A.adj[r₀], w ∈ S ∧ dfs.dep[w] % 2 = 1) := by
      obtain ⟨w0, hw0a, hw0S, hw0p⟩ := hnot_same false
      obtain ⟨w1, hw1a, hw1S, hw1p⟩ := hnot_same true
      refine ⟨⟨w0, hw0a, hw0S, ?_⟩, ⟨w1, hw1a, hw1S, beq_iff_eq.mp hw1p⟩⟩
      have hne1 : dfs.dep[w0] % 2 ≠ 1 := fun h => by rw [beq_iff_eq.mpr h] at hw0p; cases hw0p
      omega
    obtain ⟨hs1, hs2, hs3, hs4, _, _, ht_scan⟩ := hscan A.adj[r₀] (none, none)
    set pair := (listFoldM A.adj[r₀] (none, none) (scanOppNbr compId dfs.dep k)).ret
    have hp1 : pair.1.isSome = true := hs3 hboth.1
    have hp2 : pair.2.isSome = true := hs4 hboth.2
    obtain ⟨u₁, hu₁_eq⟩ := Option.isSome_iff_exists.mp hp1
    obtain ⟨u₂, hu₂_eq⟩ := Option.isSome_iff_exists.mp hp2
    have hu₁_info : u₁ ∈ A.adj[r₀] ∧ u₁ ∈ S ∧ dfs.dep[u₁] % 2 = 0 :=
      (hs1 u₁ hu₁_eq).resolve_left (fun h => nomatch h)
    have hu₂_info : u₂ ∈ A.adj[r₀] ∧ u₂ ∈ S ∧ dfs.dep[u₂] % 2 = 1 :=
      (hs2 u₂ hu₂_eq).resolve_left (fun h => nomatch h)
    have hne12 : u₁ ≠ u₂ := fun h => by subst h; omega
    obtain ⟨hunf_ret, hunf_time⟩ := findOppositeParityPair_unfold A.adj compId k u₀ rest r₀
    have hret_eq : (findOppositeParityPair A.adj compId k (u₀ :: rest) r₀).ret =
        some (u₁, u₂) := by
      have hpair_eq : pair = (some u₁, some u₂) := Prod.ext hu₁_eq hu₂_eq
      rw [hunf_ret]
      change pairToOpt pair = some (u₁, u₂)
      rw [hpair_eq]; rfl
    have hpot_le : treeDFSPot A.adj S st0.vis [u₀] ≤ 6 * adjListSize A.adj + 4 * n :=
      treeDFSPot_le_adjList A.adj S st0.vis [u₀]
    have ht_dfs_le : (treeDFSLoop A.adj compId k (u₀ :: rest).length st0 [u₀]).time ≤
        6 * adjListSize A.adj + 4 * n + 1 :=
      Nat.le_trans ht_dfs (Nat.le_trans hpot_le (Nat.le_succ _))
    have hdeg_r0 : (A.adj[r₀.val]'r₀.isLt).length ≤ adjListSize A.adj :=
      deg_le_adjListSize A.adj r₀
    have htime_le : (findOppositeParityPair A.adj compId k (u₀ :: rest) r₀).time ≤
        10 * adjListSize A.adj + 7 * n + 10 := by
      rw [hunf_time]
      exact combine_opp_time ht_dfs_le ht_scan hdeg_r0
    refine ⟨⟨u₁, u₂, hret_eq, hu₁_info.2.1, hu₂_info.2.1, hne12,
      ((A.mem_iff r₀ u₁).mp hu₁_info.1).symm, ((A.mem_iff r₀ u₂).mp hu₂_info.1).symm,
      fun v => dfs.dep[v] % 2 == 1, hcol_prop, ?_⟩, htime_le⟩
    dsimp only
    rw [hu₁_info.2.2, hu₂_info.2.2]; decide

/-- Edge mask selecting the edges of `U₀ = (insert r₀ S, E(G[S]) ∪ {s(r₀, u₁), s(r₀, u₂)})`. -/
def keepEU0 {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ u₁ u₂ : Fin n) (u v : Fin n) :
    TimeM ℕ Bool := do
  let cu ← vget compId u
  let cv ← vget compId v
  pure (((cu == k) && (cv == k)) ||
    ((u == r₀) && ((v == u₁) || (v == u₂))) ||
    ((v == r₀) && ((u == u₁) || (u == u₂))))

/-- Edge mask selecting the complementary edges `E(G_rem) = E(H') \ E(U₀)`. -/
def keepEGrem {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ u₁ u₂ : Fin n) (u v : Fin n) :
    TimeM ℕ Bool := do
  let b ← keepEU0 compId k r₀ u₁ u₂ u v
  pure (!b)

/-- Pure Boolean predicate underlying `keepEU0`. -/
def keepEU0Bool {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ u₁ u₂ u v : Fin n) : Bool :=
  ((compId[u] == k) && (compId[v] == k)) ||
    ((u == r₀) && ((v == u₁) || (v == u₂))) ||
    ((v == r₀) && ((u == u₁) || (u == u₂)))

/-- Symmetry of `keepEU0Bool`. -/
theorem keepEU0Bool_symm {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ u₁ u₂ u v : Fin n) :
    keepEU0Bool compId k r₀ u₁ u₂ u v = keepEU0Bool compId k r₀ u₁ u₂ v u := by
  unfold keepEU0Bool
  cases (compId[u] == k) <;> cases (compId[v] == k) <;>
    cases (u == r₀) <;> cases (v == r₀) <;>
    cases (u == u₁) <;> cases (u == u₂) <;>
    cases (v == u₁) <;> cases (v == u₂) <;> rfl

/-- Value and constant-time specs for `keepEU0` and `keepEGrem`. -/
theorem keepEU0_keepEGrem_spec {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ u₁ u₂ u v : Fin n) :
    (keepEU0 compId k r₀ u₁ u₂ u v).ret = keepEU0Bool compId k r₀ u₁ u₂ u v ∧
    (keepEU0 compId k r₀ u₁ u₂ u v).time ≤ 2 ∧
    (keepEGrem compId k r₀ u₁ u₂ u v).ret = !(keepEU0Bool compId k r₀ u₁ u₂ u v) ∧
    (keepEGrem compId k r₀ u₁ u₂ u v).time ≤ 2 := by
  exact ⟨rfl, by simp [keepEU0], rfl, by simp [keepEGrem, keepEU0]⟩

/-- Builds the Boolean vertex mask for `U₀` (`compId[v] == k || v == r₀`) in `O(n)` ticks. -/
def buildU0Mask {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ : Fin n) : TimeM ℕ (Vector Bool n) := do
  let m0 ← vinit n false
  finFoldM n m0 fun acc v => do
    let cv ← vget compId v
    if cv == k || v == r₀ then vset acc v true else pure acc

/-- Specification of `buildU0Mask`. -/
theorem buildU0Mask_spec {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ : Fin n) :
    (∀ v : Fin n, (buildU0Mask compId k r₀).ret[v] = true ↔ compId[v] = k ∨ v = r₀) ∧
    (buildU0Mask compId k r₀).time ≤ 4 * n + 2 := by
  have h := finFoldM_setTrue_spec (fun v => (compId[v] == k) || (v == r₀)) 2
    (fun acc v => do
      let cv ← vget compId v
      if cv == k || v == r₀ then vset acc v true else pure acc)
    (fun b u => by simp only [vget_bind]; split_ifs <;> rfl)
    (fun b u => by simp only [vget_bind]; split_ifs <;> simp)
  refine ⟨fun v => (h.1 v).trans ?_, h.2⟩
  simp [Bool.or_eq_true, beq_iff_eq]

private def checkGremNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (r₀ u₁ u₂ u : Fin n)
    (found : Bool) (w : Fin n) : TimeM ℕ Bool := do
  if found then pure true
  else do
    let cw ← vget compId w
    if cw == k + 1 then
      let excl := (w == r₀) && ((u == u₁) || (u == u₂))
      pure (!excl)
    else pure false

private def markGremOuter {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (k : ℕ) (r₀ u₁ u₂ : Fin n) (acc : Vector Bool n) (u : Fin n) :
    TimeM ℕ (Vector Bool n) := do
  let nbrs ← vget adj u
  let has ← listFoldM nbrs false (checkGremNbr compId k r₀ u₁ u₂ u)
  if has then vset acc u true else pure acc

/-- Builds the Boolean vertex mask for `G_rem = H_{k+1} ∪ {u ∈ H_k | ∃ w ∈ H_{k+1},
G.Adj u w ∧ s(u, w) ∉ {s(r₀, u₁), s(r₀, u₂)}}` in `O(n + m)` ticks. -/
def buildGremMask {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (k : ℕ) (verts : List (Fin n)) (r₀ u₁ u₂ : Fin n) : TimeM ℕ (Vector Bool n) := do
  let m0 ← buildSuffixMask compId (k + 1)
  listFoldM verts m0 (markGremOuter adj compId k r₀ u₁ u₂)

/-- Specification of `buildGremMask`. -/
theorem buildGremMask_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (verts : List (Fin n)) (hnd : verts.Nodup)
    (r₀ u₁ u₂ : Fin n) :
    (∀ v : Fin n, (buildGremMask A.adj compId k verts r₀ u₁ u₂).ret[v] = true ↔
      k + 1 ≤ compId[v] ∨
        (v ∈ verts ∧ ∃ w : Fin n, G.Adj v w ∧ compId[w] = k + 1 ∧
          ¬ (w = r₀ ∧ (v = u₁ ∨ v = u₂)))) ∧
    (buildGremMask A.adj compId k verts r₀ u₁ u₂).time ≤ 2 * adjListSize A.adj + 8 * n + 4 := by
  have hinner : ∀ (u : Fin n) (L : List (Fin n)) (acc : Bool),
      ((listFoldM L acc (checkGremNbr compId k r₀ u₁ u₂ u)).ret = true ↔
        acc = true ∨ ∃ w ∈ L, compId[w] = k + 1 ∧ ¬ (w = r₀ ∧ (u = u₁ ∨ u = u₂))) ∧
      (listFoldM L acc (checkGremNbr compId k r₀ u₁ u₂ u)).time ≤ 2 * L.length + 1 := by
    intro u L
    induction L with
    | nil => intro acc; exact ⟨by simp, by simp⟩
    | cons w ws ih =>
      intro acc
      have hst_r : (checkGremNbr compId k r₀ u₁ u₂ u acc w).ret =
          if acc = true then true
          else if compId[w] == k + 1 then !((w == r₀) && ((u == u₁) || (u == u₂)))
          else false := by
        cases acc with
        | true => simp [checkGremNbr]
        | false =>
          unfold checkGremNbr
          simp only [Bool.false_eq_true, ↓reduceIte, vget_bind]
          cases hcw : (compId[w] == k + 1) <;>
            simp only [↓reduceIte, Bool.false_eq_true, TimeM.ret_pure]
      have hst_t : (checkGremNbr compId k r₀ u₁ u₂ u acc w).time ≤ 1 := by
        cases acc with
        | true => simp [checkGremNbr]
        | false =>
          unfold checkGremNbr
          simp only [Bool.false_eq_true, ↓reduceIte, vget_bind]
          cases hcw : (compId[w] == k + 1) <;>
            (simp only [↓reduceIte, Bool.false_eq_true, TimeM.time_pure]; omega)
      have hc_r : (listFoldM (w :: ws) acc (checkGremNbr compId k r₀ u₁ u₂ u)).ret =
          (listFoldM ws (checkGremNbr compId k r₀ u₁ u₂ u acc w).ret
            (checkGremNbr compId k r₀ u₁ u₂ u)).ret := by simp
      have hc_t : (listFoldM (w :: ws) acc (checkGremNbr compId k r₀ u₁ u₂ u)).time =
          1 + (checkGremNbr compId k r₀ u₁ u₂ u acc w).time +
            (listFoldM ws (checkGremNbr compId k r₀ u₁ u₂ u acc w).ret
              (checkGremNbr compId k r₀ u₁ u₂ u)).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ihm, iht⟩ := ih (checkGremNbr compId k r₀ u₁ u₂ u acc w).ret
      refine ⟨?_, by rw [hc_t, List.length_cons]; omega⟩
      rw [hc_r, ihm, hst_r]
      cases acc with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_or, List.mem_cons]
        by_cases hcw : compId[w] = k + 1
        · have hbe : (compId[w] == k + 1) = true := beq_iff_eq.mpr hcw
          simp only [hbe, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
            Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          constructor
          · rintro (hne | ⟨z, hz, hcz, hnz⟩)
            · refine ⟨w, Or.inl rfl, hcw, fun ⟨hw, hu⟩ => ?_⟩
              rcases hne with h1 | ⟨h2, h3⟩
              · exact h1 hw
              · exact hu.elim h2 h3
            · exact ⟨z, Or.inr hz, hcz, hnz⟩
          · rintro ⟨z, rfl | hz, hcz, hnz⟩
            · left
              by_cases hwr : z = r₀
              · right; exact ⟨fun h => hnz ⟨hwr, Or.inl h⟩, fun h => hnz ⟨hwr, Or.inr h⟩⟩
              · exact Or.inl hwr
            · exact Or.inr ⟨z, hz, hcz, hnz⟩
        · have hbe : (compId[w] == k + 1) = false := beq_false_of_ne hcw
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, false_or]
          constructor
          · rintro ⟨z, hz, hcz, hnz⟩; exact ⟨z, Or.inr hz, hcz, hnz⟩
          · rintro ⟨z, rfl | hz, hcz, hnz⟩
            · exact absurd hcz hcw
            · exact ⟨z, hz, hcz, hnz⟩
  have houter : ∀ (L : List (Fin n)) (b : Vector Bool n), L.Nodup →
      (∀ v : Fin n, (listFoldM L b (markGremOuter A.adj compId k r₀ u₁ u₂)).ret[v] = true ↔
        b[v] = true ∨ (v ∈ L ∧ ∃ w : Fin n, G.Adj v w ∧ compId[w] = k + 1 ∧
          ¬ (w = r₀ ∧ (v = u₁ ∨ v = u₂)))) ∧
      (listFoldM L b (markGremOuter A.adj compId k r₀ u₁ u₂)).time ≤
        2 * (∑ u ∈ L.toFinset, (A.adj[u]).length) + 4 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro b _; exact ⟨fun v => by simp, by simp⟩
    | cons u us ih =>
      intro b hL
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hL
      have hu_not_f : u ∉ us.toFinset := by simpa using hu_not
      set hasU := (listFoldM A.adj[u] false (checkGremNbr compId k r₀ u₁ u₂ u)).ret
      have hhasU : hasU = true ↔ ∃ w : Fin n, G.Adj u w ∧ compId[w] = k + 1 ∧
          ¬ (w = r₀ ∧ (u = u₁ ∨ u = u₂)) := by
        have h1 := (hinner u A.adj[u] false).1
        rw [Bool.false_eq_true, false_or] at h1
        refine h1.trans ⟨fun ⟨w, hw, h⟩ => ⟨w, (A.mem_iff u w).mp hw, h⟩,
          fun ⟨w, hw, h⟩ => ⟨w, (A.mem_iff u w).mpr hw, h⟩⟩
      have hst_r : (markGremOuter A.adj compId k r₀ u₁ u₂ b u).ret =
          if hasU = true then b.set u true else b := by
        simp only [markGremOuter, vget_bind, TimeM.ret_bind, hasU]
        split_ifs <;> rfl
      have hst_t : (markGremOuter A.adj compId k r₀ u₁ u₂ b u).time ≤
          2 * (A.adj[u]).length + 3 := by
        unfold markGremOuter
        rw [TimeM.time_bind, TimeM.time_bind]
        have t1 : (vget A.adj u).time = 1 := rfl
        have t2 := (hinner u A.adj[u] false).2
        have t3 : (if hasU = true then vset b u true else pure b).time ≤ 1 := by
          cases hasU <;> simp
        change (vget A.adj u).time +
          ((listFoldM A.adj[u] false (checkGremNbr compId k r₀ u₁ u₂ u)).time +
            (if hasU = true then vset b u true else pure b).time) ≤ _
        omega
      have hc_r : (listFoldM (u :: us) b (markGremOuter A.adj compId k r₀ u₁ u₂)).ret =
          (listFoldM us (markGremOuter A.adj compId k r₀ u₁ u₂ b u).ret
            (markGremOuter A.adj compId k r₀ u₁ u₂)).ret := by simp
      have hc_t : (listFoldM (u :: us) b (markGremOuter A.adj compId k r₀ u₁ u₂)).time =
          1 + (markGremOuter A.adj compId k r₀ u₁ u₂ b u).time +
            (listFoldM us (markGremOuter A.adj compId k r₀ u₁ u₂ b u).ret
              (markGremOuter A.adj compId k r₀ u₁ u₂)).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ihm, iht⟩ := ih (markGremOuter A.adj compId k r₀ u₁ u₂ b u).ret hus_nd
      refine ⟨fun v => ?_, by
        rw [hc_t, List.toFinset_cons, Finset.sum_insert hu_not_f, List.length_cons]; omega⟩
      rw [hc_r, ihm v, hst_r, List.mem_cons]
      by_cases hvu : v = u
      · subst hvu
        cases hh : hasU with
        | true =>
          simp only [↓reduceIte, vec_get_set_eq, true_or, true_iff]
          exact Or.inr ⟨trivial, hhasU.mp hh⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hu_not, false_and, or_false]
          exact ⟨fun hb => Or.inl hb, fun h => h.elim id fun ⟨_, hex⟩ => by
            have := hhasU.mpr hex; rw [hh] at this; cases this⟩
      · cases hh : hasU with
        | true => simp only [↓reduceIte, vec_get_set_ne b hvu, hvu, false_or]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hvu, false_or]
  obtain ⟨hm0, ht0⟩ := buildSuffixMask_spec compId (k + 1)
  obtain ⟨hm, ht⟩ := houter verts (buildSuffixMask compId (k + 1)).ret hnd
  have hsum_le : (∑ u ∈ verts.toFinset, (A.adj[u]).length) ≤ adjListSize A.adj :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hlen_le : verts.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hnd]
    simpa using Finset.card_le_univ verts.toFinset
  have htime : (buildGremMask A.adj compId k verts r₀ u₁ u₂).time ≤
      2 * adjListSize A.adj + 8 * n + 4 := by
    unfold buildGremMask
    rw [TimeM.time_bind]
    omega
  refine ⟨fun v => ?_, htime⟩
  unfold buildGremMask
  rw [TimeM.ret_bind, hm v, hm0 v]

/-- Structural properties of the Theorem 3 (`x ≤ 1`, single-IOC) split of `H' = G[H_k ∪ H_{k+1}]`
into `G_rem` (`E₁`) and `U₀` (`E₂`): `G_rem` is connected, `U₀` is connected and even-cycle-free
with `oddCycleCount U₀ = 1`, and their lifted edge sets partition `E(H')`. -/
theorem extractThm3Split_props {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    {k : ℕ} (hk_last : k + 2 = comps.length)
    (htreeS : (G.induce ((tbdFinsets comps)[k]'(by rw [tbdFinsets_length]; omega) :
      Set (Fin n))).IsTree)
    (htreeT : (G.induce ((tbdFinsets comps)[k + 1]'(by rw [tbdFinsets_length]; omega) :
      Set (Fin n))).IsTree)
    {r₀ u₁ u₂ : Fin n}
    (hr₀T : r₀ ∈ (tbdFinsets comps)[k + 1]'(by rw [tbdFinsets_length]; omega))
    (hu₁S : u₁ ∈ (tbdFinsets comps)[k]'(by rw [tbdFinsets_length]; omega))
    (hu₂S : u₂ ∈ (tbdFinsets comps)[k]'(by rw [tbdFinsets_length]; omega))
    (hne12 : u₁ ≠ u₂) (hadj1 : G.Adj u₁ r₀) (hadj2 : G.Adj u₂ r₀)
    (colS : Fin n → Bool)
    (hcolS_prop : ∀ x ∈ (tbdFinsets comps)[k]'(by rw [tbdFinsets_length]; omega),
      ∀ y ∈ (tbdFinsets comps)[k]'(by rw [tbdFinsets_length]; omega), G.Adj x y → colS x ≠ colS y)
    (hcolS_opp : colS u₁ ≠ colS u₂)
    (E₁ E₂ : ExtractedGraph n)
    (hinj₁ : Function.Injective (fun i : Fin E₁.k => E₁.toOrig[i]))
    (hsurj₁ : ∀ v : Fin n, (∃ i : Fin E₁.k, E₁.toOrig[i] = v) ↔
      k + 1 ≤ compId[v] ∨
        (v ∈ (comps[k]'(by omega)).verts ∧ ∃ w : Fin n, G.Adj v w ∧ compId[w] = k + 1 ∧
          ¬ (w = r₀ ∧ (v = u₁ ∨ v = u₂))))
    (hinj₂ : Function.Injective (fun j : Fin E₂.k => E₂.toOrig[j]))
    (hsurj₂ : ∀ v : Fin n, (∃ j : Fin E₂.k, E₂.toOrig[j] = v) ↔ compId[v] = k ∨ v = r₀) :
    let H := tbdFinsets comps
    let kE₂ := keepEU0Bool compId k r₀ u₁ u₂
    let kE₁ : Fin n → Fin n → Bool := fun u v => !kE₂ u v
    let hsym₂ : ∀ u v : Fin n, G.Adj u v → kE₂ u v = kE₂ v u :=
      fun u v _ => keepEU0Bool_symm compId k r₀ u₁ u₂ u v
    let hsym₁ : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u :=
      fun u v _ => congrArg (!·) (keepEU0Bool_symm compId k r₀ u₁ u₂ u v)
    let G_rem := maskedSimpleGraph G kE₁ hsym₁ E₁
    let U₀ := maskedSimpleGraph G kE₂ hsym₂ E₂
    G_rem.Connected ∧
    0 < E₂.k ∧
    U₀.Connected ∧
    ¬ HasEvenCycle U₀ ∧
    oddCycleCount U₀ = 1 ∧
    Disjoint (liftedExtractedEdges G kE₁ hsym₁ E₁) (liftedExtractedEdges G kE₂ hsym₂ E₂) ∧
    inducedEdges G (suffixVerts H k) =
      liftedExtractedEdges G kE₁ hsym₁ E₁ ∪ liftedExtractedEdges G kE₂ hsym₂ E₂ := by
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hk_lt : k < comps.length := by omega
  have hk_H : k < H.length := by omega
  have hk1_H : k + 1 < H.length := by omega
  set S := H[k]'hk_H
  set T := H[k + 1]'hk1_H
  have hS_eq : S = (comps[k]'hk_lt).verts.toFinset := tbdFinsets_getElem comps k hk_H
  have hdisjST : Disjoint S T := htbd.disjoint_getElem hk_H hk1_H (by omega)
  have hcid_eq : ∀ (j : ℕ) (hj : j < H.length) (v : Fin n), compId[v] = j ↔ v ∈ H[j]'hj := by
    intro j hj v
    obtain ⟨U, hU, hvU⟩ := htbd.cover v
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hU
    have hm_c : m < comps.length := by omega
    have hvm : v ∈ (comps[m]'hm_c).verts := by
      rw [tbdFinsets_getElem] at hvU; exact List.mem_toFinset.mp hvU
    have hcm : compId[v] = m := hcid m hm_c v hvm
    rw [hcm]
    constructor
    · rintro rfl; exact hvU
    · intro hvj
      by_contra hne
      exact Finset.disjoint_left.mp (htbd.disjoint_getElem hm hj hne) hvU hvj
  have hcid_ge_T : ∀ v : Fin n, k + 1 ≤ compId[v] ↔ v ∈ T := by
    intro v
    obtain ⟨U, hU, hvU⟩ := htbd.cover v
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hU
    have hcm : compId[v] = m := (hcid_eq m hm v).mpr hvU
    rw [hcm]
    constructor
    · intro hle
      have hm_eq : m = k + 1 := by omega
      subst hm_eq; exact hvU
    · intro hvT
      have hm_eq : m = k + 1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (htbd.disjoint_getElem hm hk1_H hne) hvU hvT
      omega
  have hsuf_eq : suffixVerts H k = S ∪ T := by
    rw [suffixVerts_eq_union hk_H, strictSuffixVerts_eq, suffixVerts_eq_union hk1_H,
      strictSuffixVerts_eq, suffixVerts_of_length_le (by omega), Finset.union_empty]
  let kE₂ := keepEU0Bool compId k r₀ u₁ u₂
  let kE₁ : Fin n → Fin n → Bool := fun u v => !kE₂ u v
  let hsym₂ : ∀ u v : Fin n, G.Adj u v → kE₂ u v = kE₂ v u :=
    fun u v _ => keepEU0Bool_symm compId k r₀ u₁ u₂ u v
  let hsym₁ : ∀ u v : Fin n, G.Adj u v → kE₁ u v = kE₁ v u :=
    fun u v _ => congrArg (!·) (keepEU0Bool_symm compId k r₀ u₁ u₂ u v)
  let G_rem := maskedSimpleGraph G kE₁ hsym₁ E₁
  let U₀ := maskedSimpleGraph G kE₂ hsym₂ E₂
  have hnot_in_S_of_T : ∀ x ∈ T, x ∉ S := fun x hxT hxS => Finset.disjoint_left.mp hdisjST hxS hxT
  have hr₀_not_S : r₀ ∉ S := hnot_in_S_of_T r₀ hr₀T
  have hkE₂_TT : ∀ x ∈ T, ∀ y ∈ T, kE₂ x y = false := by
    intro x hx y hy
    have hcx : (compId[x] == k) = false :=
      beq_false_of_ne fun h => hnot_in_S_of_T x hx ((hcid_eq k hk_H x).mp h)
    have hcy : (compId[y] == k) = false :=
      beq_false_of_ne fun h => hnot_in_S_of_T y hy ((hcid_eq k hk_H y).mp h)
    have hx1 : (x == u₁) = false := beq_false_of_ne fun h => hnot_in_S_of_T x hx (h ▸ hu₁S)
    have hx2 : (x == u₂) = false := beq_false_of_ne fun h => hnot_in_S_of_T x hx (h ▸ hu₂S)
    have hy1 : (y == u₁) = false := beq_false_of_ne fun h => hnot_in_S_of_T y hy (h ▸ hu₁S)
    have hy2 : (y == u₂) = false := beq_false_of_ne fun h => hnot_in_S_of_T y hy (h ▸ hu₂S)
    simp only [kE₂, keepEU0Bool, hcx, hcy, hx1, hx2, hy1, hy2, Bool.or_false, Bool.and_false]
  have hkE₂_SS : ∀ x ∈ S, ∀ y ∈ S, kE₂ x y = true := by
    intro x hx y hy
    have hcx : (compId[x] == k) = true := beq_iff_eq.mpr ((hcid_eq k hk_H x).mpr hx)
    have hcy : (compId[y] == k) = true := beq_iff_eq.mpr ((hcid_eq k hk_H y).mpr hy)
    simp only [kE₂, keepEU0Bool, hcx, hcy, Bool.and_self, Bool.true_or]
  have hkE₂_ST : ∀ x ∈ S, ∀ y ∈ T, kE₂ x y = true ↔ y = r₀ ∧ (x = u₁ ∨ x = u₂) := by
    intro x hx y hy
    have hcy : (compId[y] == k) = false :=
      beq_false_of_ne fun h => hnot_in_S_of_T y hy ((hcid_eq k hk_H y).mp h)
    have hxr : (x == r₀) = false := beq_false_of_ne fun h => hr₀_not_S (h ▸ hx)
    simp only [kE₂, keepEU0Bool, hcy, hxr, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  have hGrem_conn : G_rem.Connected := by
    obtain ⟨ir, hir⟩ := (hsurj₁ r₀).mpr (Or.inl ((hcid_ge_T r₀).mpr hr₀T))
    have : Nonempty (Fin E₁.k) := ⟨ir⟩
    have hreach_T : ∀ (x y : Fin n) (hx : x ∈ T) (hy : y ∈ T) (ix iy : Fin E₁.k),
        E₁.toOrig[ix] = x → E₁.toOrig[iy] = y → G_rem.Reachable ix iy := by
      intro x y hx hy
      obtain ⟨p⟩ := htreeT.1 ⟨x, hx⟩ ⟨y, hy⟩
      have hwalk : ∀ {a b : (T : Set (Fin n))} (q : (G.induce (T : Set (Fin n))).Walk a b)
          (ia ib : Fin E₁.k), E₁.toOrig[ia] = a.1 → E₁.toOrig[ib] = b.1 →
          G_rem.Reachable ia ib := by
        intro a b q
        induction q with
        | nil =>
          intro ia ib ha hb
          have : ia = ib := hinj₁ (ha.trans hb.symm)
          subst this; exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ ha₁₂ rest ih =>
          intro ia ic ha hc
          obtain ⟨ib, hb⟩ :=
            (hsurj₁ a₂.1).mpr (Or.inl ((hcid_ge_T a₂.1).mpr (Finset.mem_coe.mp a₂.2)))
          have hadj : G_rem.Adj ia ib := by
            rw [maskedSimpleGraph_adj, ha, hb]
            exact ⟨ha₁₂, by
              simp only [kE₁, hkE₂_TT a₁.1 (Finset.mem_coe.mp a₁.2) a₂.1 (Finset.mem_coe.mp a₂.2),
                Bool.not_false]⟩
          exact hadj.reachable.trans (ih ib ic hb hc)
      exact hwalk p
    have hreach_ir : ∀ i : Fin E₁.k, G_rem.Reachable ir i := by
      intro i
      rcases (hsurj₁ E₁.toOrig[i]).mp ⟨i, rfl⟩ with hT | ⟨hvS, w, hvw, hcw, hnot_ex⟩
      · exact hreach_T r₀ E₁.toOrig[i] hr₀T ((hcid_ge_T _).mp hT) ir i hir rfl
      · have hwT : w ∈ T := (hcid_eq (k + 1) hk1_H w).mp hcw
        obtain ⟨iw, hiw⟩ := (hsurj₁ w).mpr (Or.inl ((hcid_ge_T w).mpr hwT))
        have h1 : G_rem.Reachable ir iw := hreach_T r₀ w hr₀T hwT ir iw hir hiw
        have hvS' : E₁.toOrig[i] ∈ S := by rw [hS_eq, List.mem_toFinset]; exact hvS
        have hk2_f : kE₂ E₁.toOrig[i] w = false := by
          cases h : kE₂ E₁.toOrig[i] w with
          | false => rfl
          | true => exact absurd ((hkE₂_ST _ hvS' w hwT).mp h) hnot_ex
        have hadj : G_rem.Adj iw i := by
          rw [maskedSimpleGraph_adj, hiw]
          exact ⟨hvw.symm, by simp only [kE₁, ← hsym₂ E₁.toOrig[i] w hvw, hk2_f, Bool.not_false]⟩
        exact h1.trans hadj.reachable
    exact ⟨fun a b => (hreach_ir a).symm.trans (hreach_ir b)⟩
  obtain ⟨jr, hjr⟩ := (hsurj₂ r₀).mpr (Or.inr rfl)
  obtain ⟨ju₁, hju₁⟩ := (hsurj₂ u₁).mpr (Or.inl ((hcid_eq k hk_H u₁).mpr hu₁S))
  obtain ⟨ju₂, hju₂⟩ := (hsurj₂ u₂).mpr (Or.inl ((hcid_eq k hk_H u₂).mpr hu₂S))
  have hk₂_pos : 0 < E₂.k := Fin.pos jr
  have hU₀_S_reach : ∀ (x y : Fin n) (hx : x ∈ S) (hy : y ∈ S) (jx jy : Fin E₂.k),
      E₂.toOrig[jx] = x → E₂.toOrig[jy] = y → U₀.Reachable jx jy := by
    intro x y hx hy
    obtain ⟨p⟩ := htreeS.1 ⟨x, hx⟩ ⟨y, hy⟩
    have hwalk : ∀ {a b : (S : Set (Fin n))} (q : (G.induce (S : Set (Fin n))).Walk a b)
        (ja jb : Fin E₂.k), E₂.toOrig[ja] = a.1 → E₂.toOrig[jb] = b.1 → U₀.Reachable ja jb := by
      intro a b q
      induction q with
      | nil =>
        intro ja jb ha hb
        have : ja = jb := hinj₂ (ha.trans hb.symm)
        subst this; exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ a₃ ha₁₂ rest ih =>
        intro ja jc ha hc
        obtain ⟨jb, hb⟩ :=
          (hsurj₂ a₂.1).mpr (Or.inl ((hcid_eq k hk_H a₂.1).mpr (Finset.mem_coe.mp a₂.2)))
        have hadj : U₀.Adj ja jb := by
          rw [maskedSimpleGraph_adj, ha, hb]
          exact ⟨ha₁₂, hkE₂_SS a₁.1 (Finset.mem_coe.mp a₁.2) a₂.1 (Finset.mem_coe.mp a₂.2)⟩
        exact hadj.reachable.trans (ih jb jc hb hc)
    exact hwalk p
  have hadj_u1r : U₀.Adj ju₁ jr := by
    rw [maskedSimpleGraph_adj, hju₁, hjr]
    exact ⟨hadj1, (hkE₂_ST u₁ hu₁S r₀ hr₀T).mpr ⟨rfl, Or.inl rfl⟩⟩
  have hadj_u2r : U₀.Adj ju₂ jr := by
    rw [maskedSimpleGraph_adj, hju₂, hjr]
    exact ⟨hadj2, (hkE₂_ST u₂ hu₂S r₀ hr₀T).mpr ⟨rfl, Or.inr rfl⟩⟩
  have hU₀_conn : U₀.Connected := by
    have : Nonempty (Fin E₂.k) := ⟨jr⟩
    have hreach_jr : ∀ j : Fin E₂.k, U₀.Reachable jr j := by
      intro j
      rcases (hsurj₂ E₂.toOrig[j]).mp ⟨j, rfl⟩ with hcj | hreq
      · exact hadj_u1r.symm.reachable.trans
          (hU₀_S_reach u₁ E₂.toOrig[j] hu₁S ((hcid_eq k hk_H _).mp hcj) ju₁ j hju₁ rfl)
      · have : j = jr := hinj₂ (hreq.trans hjr.symm)
        subst this; exact SimpleGraph.Reachable.refl _
    exact ⟨fun a b => (hreach_jr a).symm.trans (hreach_jr b)⟩
  let H₁ : Finset (Fin E₂.k) := Finset.univ.erase jr
  let H₂ : Finset (Fin E₂.k) := {jr}
  have hdisj12 : Disjoint H₁ H₂ := by simp [H₁, H₂]
  have hH1_mem : ∀ j : Fin E₂.k, j ∈ H₁ ↔ E₂.toOrig[j] ∈ S := fun j => by
    simp only [H₁, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hne
      rcases (hsurj₂ E₂.toOrig[j]).mp ⟨j, rfl⟩ with hcj | hreq
      · exact (hcid_eq k hk_H _).mp hcj
      · exact absurd (hinj₂ (hreq.trans hjr.symm)) hne
    · intro hjS heq
      subst heq; rw [hjr] at hjS; exact hr₀_not_S hjS
  let isoH1 : U₀.induce (H₁ : Set (Fin E₂.k)) ≃g G.induce (S : Set (Fin n)) :=
    { toFun := fun j =>
        ⟨E₂.toOrig[j.1], Finset.mem_coe.mpr ((hH1_mem j.1).mp (Finset.mem_coe.mp j.2))⟩
      invFun := fun v =>
        let hv := (hsurj₂ v.1).mpr (Or.inl ((hcid_eq k hk_H v.1).mpr (Finset.mem_coe.mp v.2)))
        ⟨hv.choose, Finset.mem_coe.mpr ((hH1_mem hv.choose).mpr
          (by rw [hv.choose_spec]; exact Finset.mem_coe.mp v.2))⟩
      left_inv := fun j => Subtype.ext (hinj₂ ((hsurj₂ E₂.toOrig[j.1]).mpr
        (Or.inl ((hcid_eq k hk_H _).mpr ((hH1_mem j.1).mp (Finset.mem_coe.mp j.2))))).choose_spec)
      right_inv := fun v => Subtype.ext ((hsurj₂ v.1).mpr
        (Or.inl ((hcid_eq k hk_H v.1).mpr (Finset.mem_coe.mp v.2)))).choose_spec
      map_rel_iff' := fun {a b} => by
        change G.Adj E₂.toOrig[a.1] E₂.toOrig[b.1] ↔ U₀.Adj a.1 b.1
        rw [maskedSimpleGraph_adj]
        have haS := (hH1_mem a.1).mp (Finset.mem_coe.mp a.2)
        have hbS := (hH1_mem b.1).mp (Finset.mem_coe.mp b.2)
        exact ⟨fun h => ⟨h, hkE₂_SS _ haS _ hbS⟩, And.left⟩ }
  have hH1_tree : (U₀.induce (H₁ : Set (Fin E₂.k))).IsTree := iso_isTree isoH1 htreeS
  have hno_H2 : ¬ HasEvenCycle (U₀.induce (H₂ : Set (Fin E₂.k))) := by
    intro hev
    obtain ⟨u, p, hp_cyc, _⟩ := hasEvenCycle_iff.mp hev
    have h3 := hp_cyc.three_le_length
    have hle : p.length ≤ Fintype.card (H₂ : Set (Fin E₂.k)) := by
      simpa using hp_cyc.length_le_natCard
    have hcard1 : Fintype.card (H₂ : Set (Fin E₂.k)) = 1 := by simp [H₂]
    omega
  have hodd_H2 : oddCycleCount (U₀.induce (H₂ : Set (Fin E₂.k))) = 0 := by
    rw [oddCycleCount_eq_ncard]
    have hemp : oddCycleEdgeSets (U₀.induce (H₂ : Set (Fin E₂.k))) = ∅ := by
      ext E
      simp only [mem_oddCycleEdgeSets, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, p, hp_cyc, _, _⟩
      have h3 := hp_cyc.three_le_length
      have hle : p.length ≤ Fintype.card (H₂ : Set (Fin E₂.k)) := by
        simpa using hp_cyc.length_le_natCard
      have hcard1 : Fintype.card (H₂ : Set (Fin E₂.k)) = 1 := by simp [H₂]
      omega
    rw [hemp, Set.ncard_empty]
  have hU₀_not_bip : ¬ U₀.IsBipartite := by
    rintro ⟨col⟩
    let cBool : Fin E₂.k → Bool := fun j => col j == 1
    have hc_prop_S : ∀ a b : (S : Set (Fin n)), (G.induce (S : Set (Fin n))).Adj a b →
        cBool (isoH1.symm a).1 ≠ cBool (isoH1.symm b).1 := by
      intro a b hab
      have hadj : U₀.Adj (isoH1.symm a).1 (isoH1.symm b).1 :=
        (isoH1.symm.map_rel_iff).mpr hab
      exact fin2_beq_ne (col.valid hadj)
    have hcolS_prop' : ∀ a b : (S : Set (Fin n)), (G.induce (S : Set (Fin n))).Adj a b →
        colS a.1 ≠ colS b.1 := fun a b hab =>
      hcolS_prop a.1 (Finset.mem_coe.mp a.2) b.1 (Finset.mem_coe.mp b.2) hab
    have hne_u1 : cBool ju₁ ≠ cBool jr := fin2_beq_ne (col.valid hadj_u1r)
    have hne_u2 : cBool ju₂ ≠ cBool jr := fin2_beq_ne (col.valid hadj_u2r)
    have hsame_u12 : cBool ju₁ = cBool ju₂ := bool_eq_of_ne_both hne_u1 hne_u2
    have hsym1 : (isoH1.symm ⟨u₁, Finset.mem_coe.mpr hu₁S⟩).1 = ju₁ := by
      apply hinj₂
      have := congrArg Subtype.val (isoH1.apply_symm_apply ⟨u₁, Finset.mem_coe.mpr hu₁S⟩)
      exact this.trans hju₁.symm
    have hsym2 : (isoH1.symm ⟨u₂, Finset.mem_coe.mpr hu₂S⟩).1 = ju₂ := by
      apply hinj₂
      have := congrArg Subtype.val (isoH1.apply_symm_apply ⟨u₂, Finset.mem_coe.mpr hu₂S⟩)
      exact this.trans hju₂.symm
    rcases eq_or_eq_not_of_isProper_connected htreeS.1 hc_prop_S hcolS_prop' with heq | hneq
    · have e1 : cBool ju₁ = colS u₁ := by
        rw [← hsym1]; exact congrFun heq ⟨u₁, Finset.mem_coe.mpr hu₁S⟩
      have e2 : cBool ju₂ = colS u₂ := by
        rw [← hsym2]; exact congrFun heq ⟨u₂, Finset.mem_coe.mpr hu₂S⟩
      exact hcolS_opp (e1.symm.trans (hsame_u12.trans e2))
    · have e1 : cBool ju₁ = !colS u₁ := by
        rw [← hsym1]; exact congrFun hneq ⟨u₁, Finset.mem_coe.mpr hu₁S⟩
      have e2 : cBool ju₂ = !colS u₂ := by
        rw [← hsym2]; exact congrFun hneq ⟨u₂, Finset.mem_coe.mpr hu₂S⟩
      have hbn : (!colS u₁) = (!colS u₂) := e1.symm.trans (hsame_u12.trans e2)
      exact hcolS_opp (Bool.not_inj hbn)
  have hU_union : H₁ ∪ H₂ = Finset.univ := by
    ext j; simp [H₁, H₂]
  have hU_ins : insert jr (H₁ : Set (Fin E₂.k)) = Set.univ := by
    ext j; simp [H₁]
  let isoUniv : U₀.induce (Set.univ : Set (Fin E₂.k)) ≃g U₀ :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j, Set.mem_univ j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hodd_ins : HasOddCycle (U₀.induce (insert jr (H₁ : Set (Fin E₂.k)))) := by
    rw [hU_ins]
    have hodd_U0 : HasOddCycle U₀ := hasOddCycle_iff_not_isBipartite.mpr hU₀_not_bip
    rw [hasOddCycle_iff] at hodd_U0 ⊢
    obtain ⟨v, p, hp_cyc, hp_odd⟩ := hodd_U0
    exact ⟨isoUniv.symm v, p.map isoUniv.symm.toHom, hp_cyc.map isoUniv.symm.injective,
      by simpa using hp_odd⟩
  have hedges2 : edgesBetween U₀ H₁ H₂ = {s(ju₁, jr), s(ju₂, jr)} := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [mem_edgesBetween, Finset.mem_insert, Finset.mem_singleton,
      SimpleGraph.mem_edgeFinset, H₂]
    constructor
    · rintro ⟨hadj, x, hx1, y, rfl, heq⟩
      have hxy : U₀.Adj x y := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      have hxS : E₂.toOrig[x] ∈ S := (hH1_mem x).mp hx1
      have hke : kE₂ E₂.toOrig[x] r₀ = true := by
        rw [← hjr]; exact (maskedSimpleGraph_adj.mp hxy).2
      have hdisj_x := ((hkE₂_ST _ hxS r₀ hr₀T).mp hke).2
      rw [heq]
      rcases hdisj_x with h1 | h2
      · left; rw [hinj₂ (h1.trans hju₁.symm)]
      · right; rw [hinj₂ (h2.trans hju₂.symm)]
    · rintro (heq | heq)
      · rw [heq]
        exact ⟨hadj_u1r, ju₁, (hH1_mem ju₁).mpr (by rw [hju₁]; exact hu₁S), jr, rfl, rfl⟩
      · rw [heq]
        exact ⟨hadj_u2r, ju₂, (hH1_mem ju₂).mpr (by rw [hju₂]; exact hu₂S), jr, rfl, rfl⟩
  have hcard2 : (edgesBetween U₀ H₁ H₂).card = 2 := by
    rw [hedges2, Finset.card_pair]
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne12 (hju₁.symm.trans ((congrArg (fun j : Fin E₂.k => E₂.toOrig[j]) h1).trans hju₂))
    · exact hr₀_not_S
        (hjr.symm.trans ((congrArg (fun j : Fin E₂.k => E₂.toOrig[j]) h1.symm).trans hju₁) ▸ hu₁S)
  obtain ⟨hno_union, hodd_union⟩ :=
    not_hasEvenCycle_and_oddCycleCount_union_of_two_edges hdisj12 hH1_tree hno_H2
      (Finset.mem_singleton_self jr) hodd_ins hcard2
  have hno_U0 : ¬ HasEvenCycle U₀ := fun h => by
    apply hno_union
    rw [hU_union, Finset.coe_univ]
    exact iso_hasEvenCycle isoUniv.symm h
  have hodd_U0 : oddCycleCount U₀ = 1 := by
    rw [← iso_oddCycleCount isoUniv]
    have h1 : (Set.univ : Set (Fin E₂.k)) = ((H₁ ∪ H₂ : Finset (Fin E₂.k)) : Set (Fin E₂.k)) := by
      rw [hU_union, Finset.coe_univ]
    rw [h1, hodd_union, hodd_H2]
  have hdisj_E : Disjoint (liftedExtractedEdges G kE₁ hsym₁ E₁)
      (liftedExtractedEdges G kE₂ hsym₂ E₂) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    refine Sym2.ind (fun a b hab1 hab2 => ?_) e h1 h2
    have h1' := (mem_liftedExtractedEdges_mk.mp hab1).2.1
    have h2' := (mem_liftedExtractedEdges_mk.mp hab2).2.1
    simp [kE₁, h2'] at h1'
  have hpart_E : inducedEdges G (suffixVerts H k) =
      liftedExtractedEdges G kE₁ hsym₁ E₁ ∪ liftedExtractedEdges G kE₂ hsym₂ E₂ := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [Finset.mem_union, mem_inducedEdges_mk, mem_liftedExtractedEdges_mk]
    constructor
    · rintro ⟨hab, ha, hb⟩
      rw [hsuf_eq, Finset.mem_union] at ha hb
      rcases ha with haS | haT <;> rcases hb with hbS | hbT
      · right
        exact ⟨hab, hkE₂_SS a haS b hbS,
          (hsurj₂ a).mpr (Or.inl ((hcid_eq k hk_H a).mpr haS)),
          (hsurj₂ b).mpr (Or.inl ((hcid_eq k hk_H b).mpr hbS))⟩
      · by_cases hke : kE₂ a b = true
        · right
          obtain ⟨rfl, _⟩ := (hkE₂_ST a haS b hbT).mp hke
          exact ⟨hab, hke, (hsurj₂ a).mpr (Or.inl ((hcid_eq k hk_H a).mpr haS)),
            (hsurj₂ b).mpr (Or.inr rfl)⟩
        · left
          have hkf : kE₂ a b = false := Bool.eq_false_iff.mpr hke
          have hnot_ex : ¬ (b = r₀ ∧ (a = u₁ ∨ a = u₂)) :=
            fun h => hke ((hkE₂_ST a haS b hbT).mpr h)
          have ha_v : a ∈ (comps[k]'hk_lt).verts := by rwa [hS_eq, List.mem_toFinset] at haS
          exact ⟨hab, by simp only [kE₁, hkf, Bool.not_false],
            (hsurj₁ a).mpr (Or.inr ⟨ha_v, b, hab, (hcid_eq (k + 1) hk1_H b).mpr hbT, hnot_ex⟩),
            (hsurj₁ b).mpr (Or.inl ((hcid_ge_T b).mpr hbT))⟩
      · by_cases hke : kE₂ b a = true
        · right
          obtain ⟨rfl, _⟩ := (hkE₂_ST b hbS a haT).mp hke
          exact ⟨hab, by rw [hsym₂ a b hab]; exact hke,
            (hsurj₂ a).mpr (Or.inr rfl),
            (hsurj₂ b).mpr (Or.inl ((hcid_eq k hk_H b).mpr hbS))⟩
        · left
          have hkf : kE₂ a b = false := by
            rw [hsym₂ a b hab]; exact Bool.eq_false_iff.mpr hke
          have hnot_ex : ¬ (a = r₀ ∧ (b = u₁ ∨ b = u₂)) :=
            fun h => hke ((hkE₂_ST b hbS a haT).mpr h)
          have hb_v : b ∈ (comps[k]'hk_lt).verts := by rwa [hS_eq, List.mem_toFinset] at hbS
          exact ⟨hab, by simp only [kE₁, hkf, Bool.not_false],
            (hsurj₁ a).mpr (Or.inl ((hcid_ge_T a).mpr haT)),
            (hsurj₁ b).mpr (Or.inr ⟨hb_v, a, hab.symm, (hcid_eq (k + 1) hk1_H a).mpr haT, hnot_ex⟩)⟩
      · left
        exact ⟨hab, by simp only [kE₁, hkE₂_TT a haT b hbT, Bool.not_false],
          (hsurj₁ a).mpr (Or.inl ((hcid_ge_T a).mpr haT)),
          (hsurj₁ b).mpr (Or.inl ((hcid_ge_T b).mpr hbT))⟩
    · rintro (⟨hab, _, ha₁, hb₁⟩ | ⟨hab, _, ha₂, hb₂⟩)
      · have hmem1 : ∀ v, (∃ i : Fin E₁.k, E₁.toOrig[i] = v) → v ∈ suffixVerts H k := fun v hv => by
          rw [hsuf_eq, Finset.mem_union]
          rcases (hsurj₁ v).mp hv with h1 | ⟨h2, _⟩
          · exact Or.inr ((hcid_ge_T v).mp h1)
          · exact Or.inl (by rw [hS_eq, List.mem_toFinset]; exact h2)
        exact ⟨hab, hmem1 a ha₁, hmem1 b hb₁⟩
      · have hmem2 : ∀ v, (∃ j : Fin E₂.k, E₂.toOrig[j] = v) → v ∈ suffixVerts H k := fun v hv => by
          rw [hsuf_eq, Finset.mem_union]
          rcases (hsurj₂ v).mp hv with h1 | rfl
          · exact Or.inl ((hcid_eq k hk_H v).mp h1)
          · exact Or.inr hr₀T
        exact ⟨hab, hmem2 a ha₂, hmem2 b hb₂⟩
  exact ⟨hGrem_conn, hk₂_pos, hU₀_conn, hno_U0, hodd_U0, hdisj_E, hpart_E⟩

end Thm3Split

end Papers.arxiv_2202_13727
