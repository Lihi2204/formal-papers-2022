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

public import Papers.arxiv_2202_13727.Defs
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Edge Deletion and Masked Subgraph Extraction

This module provides computable, unit-cost `TimeM ℕ` adjacency-list transformations:

## Main definitions

* `listRemove`: `O(|l|)`-time removal of all occurrences of an element from a list.
* `deleteEdgeAdj`: `O(m)`-time deletion of an undirected edge `s(a, b)` from an adjacency list.
* `ExtractedGraph`, `extractMaskedGraphAdj`, and `maskedSimpleGraph`: `O(n + m)`-time extraction
  and reindexing of a masked subgraph `(keepV, keepE)` to `Fin k`.

## Main results

* `deleteEdgeAdj_time_le` and `deleteEdgeAdj_spec`.
* `extractMaskedGraphAdj_spec`: full bijective vertex mapping, adjacency-list validity,
  `adjListSize` monotonicity, and `O(n + m)` time complexity.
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

/-- Removes all occurrences of `x` from a list `l` in `O(|l|)` ticks. -/
def listRemove {α : Type*} [DecidableEq α] (l : List α) (x : α) : TimeM ℕ (List α) :=
  listFoldM l [] fun acc y => do
    TimeM.tick 1
    if y = x then pure acc else pure (y :: acc)

private theorem listRemove_spec {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (∀ z : α, z ∈ (listRemove l x).ret ↔ z ∈ l ∧ z ≠ x) ∧
    (l.Nodup → (listRemove l x).ret.Nodup) ∧
    (listRemove l x).ret.length ≤ l.length ∧
    (listRemove l x).time ≤ 2 * l.length + 1 := by
  let step : List α → α → List α := fun a y => if y = x then a else y :: a
  have hret_eq : (listRemove l x).ret = l.foldl step [] := by
    rw [listRemove, listFoldM_ret]
    congr 1
    funext a y
    simp only [step, TimeM.ret_bind]
    split_ifs <;> rfl
  have hgen : ∀ (L acc : List α),
      (∀ z, z ∈ L.foldl step acc ↔ z ∈ acc ∨ (z ∈ L ∧ z ≠ x)) ∧
      (L.Nodup → acc.Nodup → (∀ z ∈ L, z ∉ acc) → (L.foldl step acc).Nodup) ∧
      (L.foldl step acc).length ≤ L.length + acc.length := by
    intro L
    induction L with
    | nil =>
      intro acc
      exact ⟨fun z => by simp, fun _ ha _ => ha, by simp⟩
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons]
      by_cases hyx : y = x
      · have hst : step acc y = acc := by simp [step, hyx]
        rw [hst]
        obtain ⟨hm, hnd, hlen⟩ := ih acc
        refine ⟨fun z => ?_, fun hL ha hdisj => ?_, ?_⟩
        · rw [hm]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact absurd hyx h2
              · exact Or.inr ⟨h1', h2⟩
        · exact hnd (List.nodup_cons.mp hL).2 ha fun z hz => hdisj z (List.mem_cons_of_mem _ hz)
        · rw [List.length_cons]; omega
      · have hst : step acc y = y :: acc := by simp [step, hyx]
        rw [hst]
        obtain ⟨hm, hnd, hlen⟩ := ih (y :: acc)
        refine ⟨fun z => ?_, fun hL ha hdisj => ?_, ?_⟩
        · rw [hm, List.mem_cons]
          constructor
          · rintro ((rfl | h) | ⟨h1, h2⟩)
            · exact Or.inr ⟨List.mem_cons_self, hyx⟩
            · exact Or.inl h
            · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl (Or.inr h)
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨h1', h2⟩
        · obtain ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hL
          exact hnd hys_nd (List.nodup_cons.mpr ⟨hdisj y List.mem_cons_self, ha⟩)
            fun z hz hmem => by
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hy_not hz
              · exact hdisj z (List.mem_cons_of_mem _ hz) hmem'
        · rw [List.length_cons] at hlen ⊢; omega
  obtain ⟨hm, hnd, hlen⟩ := hgen l []
  have ht := listFoldM_time_le l [] (fun acc y => do
      TimeM.tick 1; if y = x then pure acc else pure (y :: acc)) 1
    (fun acc y => by simp only [TimeM.time_bind, TimeM.time_tick]; split_ifs <;> simp)
  rw [hret_eq]
  refine ⟨fun z => by simpa using hm z, fun h => hnd h List.nodup_nil (by simp),
    by simpa using hlen, by rw [listRemove]; omega⟩

/-- Deletes undirected edge `s(a, b)` from adjacency list `adj` in `O(deg(a) + deg(b))` ticks. -/
def deleteEdgeAdj {n : ℕ} (adj : Vector (List (Fin n)) n) (a b : Fin n) :
    TimeM ℕ (Vector (List (Fin n)) n) := do
  let la ← vget adj a
  let la' ← listRemove la b
  let adj1 ← vset adj a la'
  let lb ← vget adj1 b
  let lb' ← listRemove lb a
  vset adj1 b lb'

/-- Linear `O(m)` time bound for `deleteEdgeAdj`. -/
theorem deleteEdgeAdj_time_le {n : ℕ} (adj : Vector (List (Fin n)) n) (a b : Fin n) :
    (deleteEdgeAdj adj a b).time ≤ 4 * adjListSize adj + 6 := by
  have hle_sz : ∀ v : Fin n, (adj[v]).length ≤ adjListSize adj := fun v =>
    Finset.single_le_sum (f := fun u : Fin n => (adj[u]).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
  simp only [deleteEdgeAdj, vget_ret, vget_time, vset_ret, vset_time, TimeM.time_bind]
  have h1 := (listRemove_spec adj[a] b).2.2.2
  have hlen_a := (listRemove_spec adj[a] b).2.2.1
  have h2 := (listRemove_spec ((adj.set a (listRemove adj[a] b).ret)[b]) a).2.2.2
  have hlb_le : ((adj.set a (listRemove adj[a] b).ret)[b]).length ≤ adjListSize adj := by
    by_cases hba : b = a
    · subst hba
      rw [vec_get_set_eq]
      exact hlen_a.trans (hle_sz b)
    · rw [vec_get_set_ne _ hba]
      exact hle_sz b
  have ha_le := hle_sz a
  omega

/-- Correctness of `deleteEdgeAdj`: returns a valid `AdjList` of `G.deleteEdges {s(a, b)}`
with non-increasing adjacency-list size. -/
theorem deleteEdgeAdj_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G) (a b : Fin n) :
    let adj' := (deleteEdgeAdj A.adj a b).ret
    (∀ u : Fin n, (adj'[u]).Nodup) ∧
    (∀ u v : Fin n, v ∈ adj'[u] ↔ (G.deleteEdges {s(a, b)}).Adj u v) ∧
    adjListSize adj' ≤ adjListSize A.adj := by
  have hret : (deleteEdgeAdj A.adj a b).ret =
      let adj1 := A.adj.set a (listRemove A.adj[a] b).ret
      adj1.set b (listRemove adj1[b] a).ret := by
    simp [deleteEdgeAdj]
  dsimp only
  rw [hret]
  set adj1 := A.adj.set a (listRemove A.adj[a] b).ret
  set adj2 := adj1.set b (listRemove adj1[b] a).ret
  have h1_nd : ∀ u : Fin n, (adj1[u]).Nodup := fun u => by
    by_cases hua : u = a
    · subst hua; rw [vec_get_set_eq]; exact (listRemove_spec _ _).2.1 (A.nodup u)
    · rw [vec_get_set_ne _ hua]; exact A.nodup u
  have h1_len : ∀ u : Fin n, (adj1[u]).length ≤ (A.adj[u]).length := fun u => by
    by_cases hua : u = a
    · subst hua; rw [vec_get_set_eq]; exact (listRemove_spec _ _).2.2.1
    · rw [vec_get_set_ne _ hua]
  have h2_nd : ∀ u : Fin n, (adj2[u]).Nodup := fun u => by
    by_cases hub : u = b
    · subst hub; rw [vec_get_set_eq]; exact (listRemove_spec _ _).2.1 (h1_nd u)
    · rw [vec_get_set_ne _ hub]; exact h1_nd u
  have h2_len : ∀ u : Fin n, (adj2[u]).length ≤ (A.adj[u]).length := fun u => by
    by_cases hub : u = b
    · subst hub; rw [vec_get_set_eq]; exact (listRemove_spec _ _).2.2.1.trans (h1_len u)
    · rw [vec_get_set_ne _ hub]; exact h1_len u
  refine ⟨h2_nd, fun u v => ?_, Finset.sum_le_sum fun u _ => h2_len u⟩
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  by_cases hub : u = b
  · subst hub
    rw [vec_get_set_eq, (listRemove_spec _ _).1]
    by_cases hba : u = a
    · subst hba
      rw [vec_get_set_eq, (listRemove_spec _ _).1, A.mem_iff]
      constructor
      · rintro ⟨⟨hadj, hvu⟩, _⟩
        exact ⟨hadj, fun h => by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hvu rfl⟩
      · rintro ⟨hadj, _⟩
        have hvu : v ≠ u := (G.ne_of_adj hadj).symm
        exact ⟨⟨hadj, hvu⟩, hvu⟩
    · rw [vec_get_set_ne _ hba, A.mem_iff]
      constructor
      · rintro ⟨hadj, hva⟩
        refine ⟨hadj, fun h => ?_⟩
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hba h1
        · exact hva h2
      · rintro ⟨hadj, hne⟩
        exact ⟨hadj, fun hva => hne (Or.inr ⟨rfl, hva⟩)⟩
  · rw [vec_get_set_ne _ hub]
    by_cases hua : u = a
    · subst hua
      rw [vec_get_set_eq, (listRemove_spec _ _).1, A.mem_iff]
      constructor
      · rintro ⟨hadj, hvb⟩
        refine ⟨hadj, fun h => ?_⟩
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvb h2
        · exact hub h1
      · rintro ⟨hadj, hne⟩
        exact ⟨hadj, fun hvb => hne (Or.inl ⟨rfl, hvb⟩)⟩
    · rw [vec_get_set_ne _ hua, A.mem_iff]
      constructor
      · intro hadj
        refine ⟨hadj, fun h => ?_⟩
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hua h1
        · exact hub h1
      · exact And.left

/-- Reindexed subgraph returned by `extractMaskedGraphAdj`. -/
structure ExtractedGraph (n : ℕ) where
  /-- Number of retained vertices. -/
  k : ℕ
  /-- Adjacency lists on `Fin k`. -/
  adj : Vector (List (Fin k)) k
  /-- Injection from extracted vertices `Fin k` back to original vertices `Fin n`. -/
  toOrig : Vector (Fin n) k
  /-- Partial inverse mapping each `v : Fin n` to its extracted index if retained. -/
  toSub : Vector (Option (Fin k)) n

/-- Pass 1 of subgraph extraction: collects retained vertices `keepV[v] = true`. -/
def extractKept {n : ℕ} (keepV : Vector Bool n) : TimeM ℕ (List (Fin n)) :=
  finFoldM n ([] : List (Fin n)) fun acc v => do
    let b ← vget keepV v
    if b then pure (v :: acc) else pure acc

/-- Pass 2 of subgraph extraction: builds the inverse index vector `toSub`. -/
def buildToSub {n k : ℕ} (toOrig : Vector (Fin n) k) : TimeM ℕ (Vector (Option (Fin k)) n) := do
  let toSub0 ← vinit n (none : Option (Fin k))
  finFoldM k toSub0 fun ts i => do
    let u ← vget toOrig i
    vset ts u (some i)

/-- Filters and reindexes a single adjacency list `nbrs` of vertex `u`. -/
def filterExtractedNbrs {n k : ℕ} (toSub : Vector (Option (Fin k)) n)
    (keepE : Fin n → Fin n → TimeM ℕ Bool) (u : Fin n) (nbrs : List (Fin n)) :
    TimeM ℕ (List (Fin k)) :=
  listFoldM nbrs ([] : List (Fin k)) fun acc w => do
    let mw ← vget toSub w
    match mw with
    | none => pure acc
    | some j =>
      let ok ← keepE u w
      if ok then pure (j :: acc) else pure acc

/-- Pass 3 of subgraph extraction: builds the reindexed adjacency lists `subAdj`. -/
def buildSubAdj {n k : ℕ} (adj : Vector (List (Fin n)) n) (toOrig : Vector (Fin n) k)
    (toSub : Vector (Option (Fin k)) n) (keepE : Fin n → Fin n → TimeM ℕ Bool) :
    TimeM ℕ (Vector (List (Fin k)) k) := do
  let subAdj0 ← vinit k ([] : List (Fin k))
  finFoldM k subAdj0 fun sa i => do
    let u ← vget toOrig i
    let nbrs ← vget adj u
    let filtered ← filterExtractedNbrs toSub keepE u nbrs
    vset sa i filtered

/-- Extracts and reindexes the subgraph of `adj` on vertices with `keepV[v] = true` and edges
satisfying `keepE u w`, in `O(n + m)` ticks. -/
def extractMaskedGraphAdj {n : ℕ} (adj : Vector (List (Fin n)) n) (keepV : Vector Bool n)
    (keepE : Fin n → Fin n → TimeM ℕ Bool) : TimeM ℕ (ExtractedGraph n) := do
  let kept ← extractKept keepV
  let k := kept.length
  TimeM.tick (k + 1)
  let toOrig : Vector (Fin n) k := kept.toArray.toVector
  let toSub ← buildToSub toOrig
  let subAdj ← buildSubAdj adj toOrig toSub keepE
  pure ⟨k, subAdj, toOrig, toSub⟩

/-- Simple graph on `Fin res.k` induced by `res.toOrig` and a symmetric edge mask `keepE`. -/
def maskedSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) (keepE : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u)
    (res : ExtractedGraph n) : SimpleGraph (Fin res.k) where
  Adj i j := G.Adj res.toOrig[i] res.toOrig[j] ∧ keepE res.toOrig[i] res.toOrig[j] = true
  symm := ⟨fun i j ⟨hadj, hk⟩ => ⟨hadj.symm, by rw [← hsym _ _ hadj]; exact hk⟩⟩
  loopless := ⟨fun i ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩

/-- Adjacency characterization for `maskedSimpleGraph`. -/
theorem maskedSimpleGraph_adj {n : ℕ} {G : SimpleGraph (Fin n)} {keepE : Fin n → Fin n → Bool}
    {hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u} {res : ExtractedGraph n}
    {i j : Fin res.k} :
    (maskedSimpleGraph G keepE hsym res).Adj i j ↔
      G.Adj res.toOrig[i] res.toOrig[j] ∧ keepE res.toOrig[i] res.toOrig[j] = true :=
  Iff.rfl

/-- Decidability of adjacency in `maskedSimpleGraph`. -/
instance instDecidableRelMaskedSimpleGraphAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (keepE : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u) (res : ExtractedGraph n) :
    DecidableRel (maskedSimpleGraph G keepE hsym res).Adj :=
  fun _ _ => decidable_of_iff' _ maskedSimpleGraph_adj

private theorem foldl_keepV_spec {n : ℕ} (keepV : Vector Bool n) :
    ∀ (L acc : List (Fin n)),
      let f : List (Fin n) → Fin n → List (Fin n) := fun a u => if keepV[u] then u :: a else a
      (∀ v : Fin n, v ∈ L.foldl f acc ↔ v ∈ acc ∨ (v ∈ L ∧ keepV[v] = true)) ∧
      (L.Nodup → acc.Nodup → (∀ v ∈ L, v ∉ acc) → (L.foldl f acc).Nodup) ∧
      (L.foldl f acc).length ≤ L.length + acc.length := by
  intro L
  induction L with
  | nil =>
    intro acc
    exact ⟨fun v => by simp, fun _ ha _ => ha, by simp⟩
  | cons u us ih =>
    intro acc
    dsimp only
    rw [List.foldl_cons]
    cases hku : keepV[u]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hm, hnd, hlen⟩ := ih acc
      refine ⟨fun v => ?_, fun hL ha hdisj => ?_, ?_⟩
      · rw [hm]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · rw [hku] at h2; cases h2
            · exact Or.inr ⟨h1', h2⟩
      · exact hnd (List.nodup_cons.mp hL).2 ha fun v hv => hdisj v (List.mem_cons_of_mem _ hv)
      · rw [List.length_cons]; omega
    · simp only [↓reduceIte]
      obtain ⟨hm, hnd, hlen⟩ := ih (u :: acc)
      refine ⟨fun v => ?_, fun hL ha hdisj => ?_, ?_⟩
      · rw [hm, List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨List.mem_cons_self, hku⟩
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨h1', h2⟩
      · obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hL
        exact hnd hus_nd (List.nodup_cons.mpr ⟨hdisj u List.mem_cons_self, ha⟩) fun v hv hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hu_not hv
          · exact hdisj v (List.mem_cons_of_mem _ hv) hmem'
      · rw [List.length_cons] at hlen ⊢; omega

private theorem foldl_toSub_spec {n k : ℕ} (toOrig : Vector (Fin n) k)
    (hinj : Function.Injective (fun i : Fin k => toOrig[i])) :
    ∀ (L : List (Fin k)) (ts : Vector (Option (Fin k)) n),
      L.Nodup →
      (∀ v : Fin n, ∀ i : Fin k, ts[v] = some i → toOrig[i] = v) →
      (∀ i ∈ L, (L.foldl (fun t j => t.set toOrig[j] (some j)) ts)[toOrig[i]] = some i) ∧
      (∀ v : Fin n, ∀ i : Fin k,
        (L.foldl (fun t j => t.set toOrig[j] (some j)) ts)[v] = some i → toOrig[i] = v) := by
  have hpres : ∀ (M : List (Fin k)) (t : Vector (Option (Fin k)) n) (v : Fin n),
      (∀ x ∈ M, toOrig[x] ≠ v) →
      (M.foldl (fun s x => s.set toOrig[x] (some x)) t)[v] = t[v] := by
    intro M
    induction M with
    | nil => intro t v _; rfl
    | cons x xs ihM =>
      intro t v hne
      rw [List.foldl_cons, ihM _ v (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
      exact vec_get_set_ne t (hne x List.mem_cons_self).symm _
  intro L
  induction L with
  | nil => intro ts _ hts; exact ⟨by simp, hts⟩
  | cons j js ih =>
    intro ts hnd hts
    obtain ⟨hj_not, hjs_nd⟩ := List.nodup_cons.mp hnd
    have hts' : ∀ v : Fin n, ∀ i : Fin k, (ts.set toOrig[j] (some j))[v] = some i →
        toOrig[i] = v := by
      intro v i h
      by_cases hv : v = toOrig[j]
      · subst hv; rw [vec_get_set_eq] at h; cases h; rfl
      · rw [vec_get_set_ne _ hv] at h; exact hts v i h
    obtain ⟨ih_in, ih_inv⟩ := ih (ts.set toOrig[j] (some j)) hjs_nd hts'
    rw [List.foldl_cons]
    refine ⟨fun i hi => ?_, ih_inv⟩
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [hpres js _ toOrig[i] (fun x hx heq => hj_not (hinj heq ▸ hx))]
      exact vec_get_set_eq _ _ _
    · exact ih_in i hi'

private theorem foldl_filterNbrs_spec {n k : ℕ} (toOrig : Vector (Fin n) k)
    (toSub : Vector (Option (Fin k)) n) (pred : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin k => toOrig[i]))
    (hiff : ∀ v : Fin n, ∀ i : Fin k, toSub[v] = some i ↔ toOrig[i] = v) :
    let step : List (Fin k) → Fin n → List (Fin k) := fun a w =>
      match toSub[w] with
      | none => a
      | some j => if pred w then j :: a else a
    ∀ (M : List (Fin n)) (acc : List (Fin k)),
      (∀ j : Fin k, j ∈ M.foldl step acc ↔ j ∈ acc ∨ (toOrig[j] ∈ M ∧ pred toOrig[j] = true)) ∧
      (M.Nodup → acc.Nodup → (∀ j ∈ acc, toOrig[j] ∉ M) → (M.foldl step acc).Nodup) ∧
      (M.foldl step acc).length ≤ M.length + acc.length := by
  intro step M
  induction M with
  | nil => intro acc; exact ⟨fun j => by simp, fun _ ha _ => ha, by simp⟩
  | cons w ws ih =>
    intro acc
    rw [List.foldl_cons]
    cases hmw : toSub[w] with
    | none =>
      have hst : step acc w = acc := by dsimp only [step]; rw [hmw]
      rw [hst]
      obtain ⟨hm, hnd, hlen⟩ := ih acc
      refine ⟨fun j => ?_, fun hM ha hdisj => ?_, ?_⟩
      · rw [hm]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp h1 with h1' | h1'
            · have := (hiff w j).mpr h1'; rw [hmw] at this; cases this
            · exact Or.inr ⟨h1', h2⟩
      · exact hnd (List.nodup_cons.mp hM).2 ha fun j hj hmem =>
          hdisj j hj (List.mem_cons_of_mem _ hmem)
      · rw [List.length_cons]; omega
    | some j₀ =>
      have hj0_eq : toOrig[j₀] = w := (hiff w j₀).mp hmw
      cases hok : pred w
      · have hst : step acc w = acc := by dsimp only [step]; rw [hmw, hok]; simp
        rw [hst]
        obtain ⟨hm, hnd, hlen⟩ := ih acc
        refine ⟨fun j => ?_, fun hM ha hdisj => ?_, ?_⟩
        · rw [hm]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp h1 with h1' | h1'
              · rw [h1', hok] at h2; cases h2
              · exact Or.inr ⟨h1', h2⟩
        · exact hnd (List.nodup_cons.mp hM).2 ha fun j hj hmem =>
            hdisj j hj (List.mem_cons_of_mem _ hmem)
        · rw [List.length_cons]; omega
      · have hst : step acc w = j₀ :: acc := by dsimp only [step]; rw [hmw, hok]; simp
        rw [hst]
        obtain ⟨hm, hnd, hlen⟩ := ih (j₀ :: acc)
        refine ⟨fun j => ?_, fun hM ha hdisj => ?_, ?_⟩
        · rw [hm, List.mem_cons]
          constructor
          · rintro ((rfl | h) | ⟨h1, h2⟩)
            · exact Or.inr ⟨hj0_eq ▸ List.mem_cons_self, hj0_eq ▸ hok⟩
            · exact Or.inl h
            · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl (Or.inr h)
            · rcases List.mem_cons.mp h1 with h1' | h1'
              · exact Or.inl (Or.inl (hinj (h1'.trans hj0_eq.symm)))
              · exact Or.inr ⟨h1', h2⟩
        · obtain ⟨hw_not, hws_nd⟩ := List.nodup_cons.mp hM
          have hj0_not : j₀ ∉ acc := fun hmem => hdisj j₀ hmem (hj0_eq ▸ List.mem_cons_self)
          exact hnd hws_nd (List.nodup_cons.mpr ⟨hj0_not, ha⟩) fun j hj hmem => by
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hw_not (hj0_eq ▸ hmem)
            · exact hdisj j hj' (List.mem_cons_of_mem _ hmem)
        · rw [List.length_cons] at hlen ⊢; omega

private theorem foldl_set_fin_spec {k : ℕ} {α : Type*} (g : Fin k → α) :
    ∀ (L : List (Fin k)) (v : Vector α k) (i : Fin k),
      (L.foldl (fun s j => s.set j (g j)) v)[i] = if i ∈ L then g i else v[i] := by
  intro L
  induction L with
  | nil => intro v i; simp
  | cons j js ih =>
    intro v i
    rw [List.foldl_cons, ih]
    by_cases hi : i ∈ js
    · simp [hi]
    · by_cases hij : i = j
      · subst hij
        simp only [hi, ↓reduceIte, List.mem_cons_self]
        exact vec_get_set_eq _ _ _
      · simp only [hi, ↓reduceIte, List.mem_cons, hij, false_or]
        exact vec_get_set_ne _ hij _

private theorem extractKept_spec {n : ℕ} (keepV : Vector Bool n) :
    (∀ v : Fin n, v ∈ (extractKept keepV).ret ↔ keepV[v] = true) ∧
    (extractKept keepV).ret.Nodup ∧
    (extractKept keepV).ret.length ≤ n ∧
    (extractKept keepV).time ≤ 2 * n + 1 := by
  have hkept_eq : (extractKept keepV).ret = (List.finRange n).foldl
      (fun a u => if keepV[u] then u :: a else a) [] := by
    rw [extractKept, finFoldM_ret]
    congr 1; funext a u; simp only [vget_ret, TimeM.ret_bind]
    by_cases h : keepV[u] = true <;> simp [h]
  obtain ⟨hm, hnd0, hlen0⟩ := foldl_keepV_spec keepV (List.finRange n) []
  rw [← hkept_eq] at hm hnd0 hlen0
  have ht := finFoldM_time_le n ([] : List (Fin n))
    (fun acc v => do let b ← vget keepV v; if b then pure (v :: acc) else pure acc) 1
    (fun acc v => by
      simp only [vget_ret, vget_time, TimeM.time_bind]
      by_cases h : keepV[v] = true <;> simp [h])
  exact ⟨fun v => by simpa [List.mem_finRange] using hm v,
    hnd0 (List.nodup_finRange n) List.nodup_nil (by simp),
    by simpa [List.length_finRange] using hlen0,
    by rw [extractKept]; omega⟩

private theorem buildToSub_spec {n k : ℕ} (toOrig : Vector (Fin n) k)
    (hinj : Function.Injective (fun i : Fin k => toOrig[i])) :
    (∀ i : Fin k, (buildToSub toOrig).ret[toOrig[i]] = some i) ∧
    (∀ v : Fin n, ∀ i : Fin k, (buildToSub toOrig).ret[v] = some i ↔ toOrig[i] = v) ∧
    (buildToSub toOrig).time ≤ n + 3 * k + 2 := by
  have hret : (buildToSub toOrig).ret = (List.finRange k).foldl
      (fun t j => t.set toOrig[j] (some j)) (vinit n (none : Option (Fin k))).ret := by
    simp only [buildToSub, TimeM.ret_bind]
    rw [finFoldM_ret]
    rfl
  obtain ⟨hat, honly⟩ := foldl_toSub_spec toOrig hinj (List.finRange k)
    (vinit n (none : Option (Fin k))).ret (List.nodup_finRange k)
    (fun v i h => by
      have : (vinit n (none : Option (Fin k))).ret[v] = none := by
        change (Vector.replicate n (none : Option (Fin k)))[v.val] = none; simp
      rw [this] at h; cases h)
  rw [← hret] at hat honly
  have hat_all : ∀ i : Fin k, (buildToSub toOrig).ret[toOrig[i]] = some i := fun i =>
    hat i (List.mem_finRange i)
  have ht : (buildToSub toOrig).time ≤ n + 3 * k + 2 := by
    simp only [buildToSub, TimeM.time_bind]
    have hv : (vinit n (none : Option (Fin k))).time = n + 1 := rfl
    have hf := finFoldM_time_le k (vinit n (none : Option (Fin k))).ret
      (fun ts i => do let u ← vget toOrig i; vset ts u (some i)) 2
      (fun ts i => by simp)
    omega
  exact ⟨hat_all, fun v i => ⟨honly v i, fun h => by rw [← h]; exact hat_all i⟩, ht⟩

private theorem filterExtractedNbrs_spec {n k : ℕ} (toOrig : Vector (Fin n) k)
    (toSub : Vector (Option (Fin k)) n) (keepE : Fin n → Fin n → TimeM ℕ Bool) (cE : ℕ)
    (hcE : ∀ u v : Fin n, (keepE u v).time ≤ cE)
    (hinj : Function.Injective (fun i : Fin k => toOrig[i]))
    (hiff : ∀ v : Fin n, ∀ i : Fin k, toSub[v] = some i ↔ toOrig[i] = v)
    (u : Fin n) (L : List (Fin n)) :
    (∀ j : Fin k, j ∈ (filterExtractedNbrs toSub keepE u L).ret ↔
      toOrig[j] ∈ L ∧ (keepE u toOrig[j]).ret = true) ∧
    (L.Nodup → (filterExtractedNbrs toSub keepE u L).ret.Nodup) ∧
    (filterExtractedNbrs toSub keepE u L).ret.length ≤ L.length ∧
    (filterExtractedNbrs toSub keepE u L).time ≤ (cE + 2) * L.length + 1 := by
  have heq : (filterExtractedNbrs toSub keepE u L).ret = L.foldl (fun a w =>
      match toSub[w] with
      | none => a
      | some j => if (keepE u w).ret then j :: a else a) [] := by
    rw [filterExtractedNbrs, listFoldM_ret]
    congr 1; funext a w
    simp only [vget_ret, TimeM.ret_bind]
    cases toSub[w] with
    | none => rfl
    | some j => simp only [TimeM.ret_bind]; split_ifs <;> rfl
  obtain ⟨hm, hnd, hlen⟩ := foldl_filterNbrs_spec toOrig toSub (fun w => (keepE u w).ret)
    hinj hiff L []
  rw [← heq] at hm hnd hlen
  have ht := listFoldM_time_le L [] (fun acc w => do
      let mw ← vget toSub w
      match mw with
      | none => pure acc
      | some j =>
        let ok ← keepE u w
        if ok then pure (j :: acc) else pure acc) (cE + 1)
    (fun acc w => by
      simp only [vget_ret, vget_time, TimeM.time_bind]
      cases toSub[w] with
      | none => simp
      | some j =>
        simp only [TimeM.time_bind]
        have := hcE u w
        split_ifs <;> simp <;> omega)
  rw [Nat.mul_comm] at ht
  exact ⟨fun j => by simpa using hm j, fun h => hnd h List.nodup_nil (by simp),
    by simpa using hlen, by rw [filterExtractedNbrs]; omega⟩

private theorem buildSubAdj_spec {n k : ℕ} (adj : Vector (List (Fin n)) n)
    (toOrig : Vector (Fin n) k) (toSub : Vector (Option (Fin k)) n)
    (keepE : Fin n → Fin n → TimeM ℕ Bool) (cE : ℕ)
    (hcE : ∀ u v : Fin n, (keepE u v).time ≤ cE)
    (hinj : Function.Injective (fun i : Fin k => toOrig[i]))
    (hiff : ∀ v : Fin n, ∀ i : Fin k, toSub[v] = some i ↔ toOrig[i] = v) :
    (∀ i : Fin k, (buildSubAdj adj toOrig toSub keepE).ret[i] =
      (filterExtractedNbrs toSub keepE toOrig[i] adj[toOrig[i]]).ret) ∧
    (buildSubAdj adj toOrig toSub keepE).time ≤
      (cE + 2) * adjListSize adj + 6 * k + 2 := by
  have hsum_orig : (∑ i : Fin k, (adj[toOrig[i]]).length) ≤ adjListSize adj := by
    calc (∑ i : Fin k, (adj[toOrig[i]]).length)
        = ∑ v ∈ Finset.univ.image (fun i : Fin k => toOrig[i]), (adj[v]).length := by
          symm
          exact Finset.sum_image (fun a _ b _ h => hinj h)
      _ ≤ ∑ v : Fin n, (adj[v]).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = adjListSize adj := rfl
  constructor
  · have hret : (buildSubAdj adj toOrig toSub keepE).ret = (List.finRange k).foldl
        (fun s j => s.set j (filterExtractedNbrs toSub keepE toOrig[j] adj[toOrig[j]]).ret)
        (vinit k ([] : List (Fin k))).ret := by
      simp only [buildSubAdj, TimeM.ret_bind]
      rw [finFoldM_ret]
      rfl
    intro i
    rw [hret, foldl_set_fin_spec (fun j =>
      (filterExtractedNbrs toSub keepE toOrig[j] adj[toOrig[j]]).ret)]
    simp [List.mem_finRange]
  · simp only [buildSubAdj, TimeM.time_bind]
    have hv : (vinit k ([] : List (Fin k))).time = k + 1 := rfl
    have hf := finFoldM_time_le_sum k (vinit k ([] : List (Fin k))).ret
      (fun sa i => do
        let u ← vget toOrig i
        let nbrs ← vget adj u
        let filtered ← filterExtractedNbrs toSub keepE u nbrs
        vset sa i filtered)
      (fun i => (cE + 2) * (adj[toOrig[i]]).length + 4)
      (fun sa i => by
        simp only [TimeM.time_bind]
        have h1 : (vget toOrig i).time = 1 := rfl
        have h2 : (vget adj (vget toOrig i).ret).time = 1 := rfl
        have h3 : (vset sa i (filterExtractedNbrs toSub keepE (vget toOrig i).ret
            (vget adj (vget toOrig i).ret).ret).ret).time = 1 := rfl
        have hr1 : (vget toOrig i).ret = toOrig[i] := rfl
        have hr2 : (vget adj toOrig[i]).ret = adj[toOrig[i]] := rfl
        have hft := (filterExtractedNbrs_spec toOrig toSub keepE cE hcE hinj hiff
          toOrig[i] adj[toOrig[i]]).2.2.2
        rw [h1, h2, h3, hr1, hr2]
        omega)
    have hsum : (∑ i : Fin k, ((cE + 2) * (adj[toOrig[i]]).length + 4)) ≤
        (cE + 2) * adjListSize adj + 4 * k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have := Nat.mul_le_mul_left (cE + 2) hsum_orig
      omega
    omega

/-- Combined correctness and `O(n + m)` time bound for `extractMaskedGraphAdj`. -/
theorem extractMaskedGraphAdj_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (keepV : Vector Bool n) (keepE : Fin n → Fin n → TimeM ℕ Bool) (cE : ℕ)
    (hcE : ∀ u v : Fin n, (keepE u v).time ≤ cE)
    (hsym : ∀ u v : Fin n, G.Adj u v → (keepE u v).ret = (keepE v u).ret) :
    let res := (extractMaskedGraphAdj A.adj keepV keepE).ret
    res.k ≤ n ∧
    Function.Injective (fun i : Fin res.k => res.toOrig[i]) ∧
    (∀ i : Fin res.k, keepV[res.toOrig[i]] = true ∧ res.toSub[res.toOrig[i]] = some i) ∧
    (∀ v : Fin n, ∀ i : Fin res.k, res.toSub[v] = some i ↔ res.toOrig[i] = v) ∧
    (∀ v : Fin n, (∃ i : Fin res.k, res.toOrig[i] = v) ↔ keepV[v] = true) ∧
    (∀ i : Fin res.k, (res.adj[i]).Nodup) ∧
    (∀ i j : Fin res.k, j ∈ res.adj[i] ↔
      (maskedSimpleGraph G (fun u v => (keepE u v).ret) hsym res).Adj i j) ∧
    adjListSize res.adj ≤ adjListSize A.adj ∧
    (extractMaskedGraphAdj A.adj keepV keepE).time ≤
      (cE + 2) * adjListSize A.adj + 13 * n + 10 := by
  obtain ⟨hkept_iff, hkept_nd, hkept_len, hkept_t⟩ := extractKept_spec keepV
  set kept := (extractKept keepV).ret
  set k := kept.length
  let toOrig : Vector (Fin n) k := kept.toArray.toVector
  have htoOrig_get : ∀ i : Fin k, toOrig[i] = kept[i] := fun i => by
    change (kept.toArray.toVector)[i.val] = kept[i.val]; simp
  have htoOrig_inj : Function.Injective (fun i : Fin k => toOrig[i]) := by
    intro i j hij
    dsimp only at hij
    rw [htoOrig_get i, htoOrig_get j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hkept_nd).mp hij)
  have htoOrig_keepV : ∀ i : Fin k, keepV[toOrig[i]] = true := fun i => by
    rw [← hkept_iff, htoOrig_get i]; exact List.getElem_mem _
  have htoOrig_surj : ∀ v : Fin n, (∃ i : Fin k, toOrig[i] = v) ↔ keepV[v] = true := by
    intro v
    rw [← hkept_iff]
    constructor
    · rintro ⟨i, rfl⟩; rw [htoOrig_get i]; exact List.getElem_mem _
    · intro hv
      obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hv
      exact ⟨⟨idx, hlt⟩, by rw [htoOrig_get]; exact hget⟩
  obtain ⟨htoSub_at, htoSub_iff, htoSub_t⟩ := buildToSub_spec toOrig htoOrig_inj
  set toSub := (buildToSub toOrig).ret
  obtain ⟨hsubAdj_at, hsubAdj_t⟩ :=
    buildSubAdj_spec A.adj toOrig toSub keepE cE hcE htoOrig_inj htoSub_iff
  set subAdj := (buildSubAdj A.adj toOrig toSub keepE).ret
  have hsum_orig : (∑ i : Fin k, (A.adj[toOrig[i]]).length) ≤ adjListSize A.adj := by
    calc (∑ i : Fin k, (A.adj[toOrig[i]]).length)
        = ∑ v ∈ Finset.univ.image (fun i : Fin k => toOrig[i]), (A.adj[v]).length := by
          symm
          exact Finset.sum_image (fun a _ b _ h => htoOrig_inj h)
      _ ≤ ∑ v : Fin n, (A.adj[v]).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = adjListSize A.adj := rfl
  have hadj_sz_le : adjListSize subAdj ≤ adjListSize A.adj := by
    calc adjListSize subAdj
        = ∑ i : Fin k, (subAdj[i]).length := rfl
      _ ≤ ∑ i : Fin k, (A.adj[toOrig[i]]).length :=
          Finset.sum_le_sum fun i _ => by
            rw [hsubAdj_at i]
            exact (filterExtractedNbrs_spec toOrig toSub keepE cE hcE htoOrig_inj htoSub_iff
              toOrig[i] A.adj[toOrig[i]]).2.2.1
      _ ≤ adjListSize A.adj := hsum_orig
  have htime : (extractMaskedGraphAdj A.adj keepV keepE).time ≤
      (cE + 2) * adjListSize A.adj + 13 * n + 10 := by
    simp only [extractMaskedGraphAdj, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    change (extractKept keepV).time +
      ((k + 1) + ((buildToSub toOrig).time + ((buildSubAdj A.adj toOrig toSub keepE).time + 0))) ≤ _
    omega
  have hres_eq : (extractMaskedGraphAdj A.adj keepV keepE).ret = ⟨k, subAdj, toOrig, toSub⟩ := by
    simp only [extractMaskedGraphAdj, TimeM.ret_bind, TimeM.ret_pure]
    rfl
  suffices h : ∀ res : ExtractedGraph n,
      res = ⟨k, subAdj, toOrig, toSub⟩ →
      res.k ≤ n ∧
      Function.Injective (fun i : Fin res.k => res.toOrig[i]) ∧
      (∀ i : Fin res.k, keepV[res.toOrig[i]] = true ∧ res.toSub[res.toOrig[i]] = some i) ∧
      (∀ v : Fin n, ∀ i : Fin res.k, res.toSub[v] = some i ↔ res.toOrig[i] = v) ∧
      (∀ v : Fin n, (∃ i : Fin res.k, res.toOrig[i] = v) ↔ keepV[v] = true) ∧
      (∀ i : Fin res.k, (res.adj[i]).Nodup) ∧
      (∀ i j : Fin res.k, j ∈ res.adj[i] ↔
        (maskedSimpleGraph G (fun u v => (keepE u v).ret) hsym res).Adj i j) ∧
      adjListSize res.adj ≤ adjListSize A.adj ∧
      (extractMaskedGraphAdj A.adj keepV keepE).time ≤
        (cE + 2) * adjListSize A.adj + 13 * n + 10 from
    h _ hres_eq
  rintro _ rfl
  refine ⟨hkept_len, htoOrig_inj, fun i => ⟨htoOrig_keepV i, htoSub_at i⟩,
    htoSub_iff, htoOrig_surj,
    fun i => by
      rw [hsubAdj_at i]
      exact (filterExtractedNbrs_spec toOrig toSub keepE cE hcE htoOrig_inj htoSub_iff
        toOrig[i] A.adj[toOrig[i]]).2.1 (A.nodup _),
    fun i j => by
      rw [hsubAdj_at i,
        (filterExtractedNbrs_spec toOrig toSub keepE cE hcE htoOrig_inj htoSub_iff
          toOrig[i] A.adj[toOrig[i]]).1, A.mem_iff]
      rfl,
    hadj_sz_le, htime⟩

end Papers.arxiv_2202_13727
