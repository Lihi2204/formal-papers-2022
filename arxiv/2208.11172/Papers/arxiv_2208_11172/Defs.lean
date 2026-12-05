module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aymen Takie Eddine Selmi, Mohamed Faouzi
   Zerarka, Abdelhakim Cheriet, "Dilation two embedding one-by-one particular sub-quadtree into
   M-dimentional crossed cubes", arXiv:2208.11172, https://arxiv.org/abs/2208.11172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Log
public import PaperLib.Combinatorics.SimpleGraph.CrossedCube
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Core Definitions for Embedding Particular Sub-Quadtrees into Crossed Cubes

This module formalizes the preliminary definitions and dimension function from Sections 2 and 3.1
of Selmi, Zerarka, and Cheriet, *Dilation two embedding one-by-one particular sub-quadtree into
M-dimentional crossed cubes* (`arXiv:2208.11172`):

* Definition 01 (`main.tex:186-189`): Complete `k`-ary rooted trees `karyTreeGraph k n`,
  specializing to the quadtree `QT_n` (`qtGraph n`, `(4^n - 1) / 3` vertices) and the particular
  sub-quadtree `PQT_n` (`pqtGraph n`, `(3^n - 1) / 2` vertices), together with their tree
  structure, recursive decomposition, and canonical sub-`PQT_5` embeddings.
* Definition 02 (`main.tex:190-200`, ): Direct reuse of the canonical
  `PaperLib` hypercube `SimpleGraph.hypercubeGraph` (`Q_m`) and crossed cube
  `SimpleGraph.crossedCubeGraph` (`CQ_m`) with `SimpleGraph.pairRelated`, plus sub-crossed-cube
  predicates `InSubCQ`.
* Definition 03 (`main.tex:180, 202-204`): Graph embeddings `(f, R)` (`GraphEmbedding G H`),
  route injectivity on edges, and `ℕ∞`-valued embedding dilation `embeddingDilation`.
* Section 3.1 (`main.tex:227-233`): The target crossed-cube dimension function `dimCQ n`.
-/

public section

namespace Papers.arxiv_2208_11172

open SimpleGraph

/-! ### 1. Definition 01: Quadtree `QT_n` and Particular Sub-Quadtree `PQT_n` -/

/-- A vertex of the complete `k`-ary rooted tree of `n` levels, represented by its child-index
address `path : List (Fin k)` of length strictly less than `n`. The root has `path = []`,
corresponding to address `0` in Definition 01 (`main.tex:186-189`). -/
@[ext]
structure KAryTreeVertex (k n : ℕ) where
  /-- Sequence of child choices from the root. -/
  path : List (Fin k)
  /-- Depth bound ensuring `path.length < n`. -/
  length_lt : path.length < n

instance instDecidableEqKAryTreeVertex (k n : ℕ) : DecidableEq (KAryTreeVertex k n) :=
  fun u v ↦ decidable_of_iff (u.path = v.path) ⟨fun h ↦ KAryTreeVertex.ext h, congrArg _⟩

/-- The root vertex `0` of the `k`-ary tree of `n` levels (for `1 ≤ n`). -/
def KAryTreeVertex.root {k n : ℕ} (hn : 1 ≤ n) : KAryTreeVertex k n :=
  ⟨[], by simp; omega⟩

@[simp]
theorem KAryTreeVertex.path_root {k n : ℕ} (hn : 1 ≤ n) :
    (KAryTreeVertex.root (k := k) hn).path = [] := by rfl

instance instInhabitedKAryTreeVertexSucc (k n : ℕ) : Inhabited (KAryTreeVertex k (n + 1)) :=
  ⟨KAryTreeVertex.root (Nat.succ_pos n)⟩

/-- Prepend a top-level child branch `c` to embed `T_n` into `T_{n+1}` (`0(c+1)PQT_n`). -/
def KAryTreeVertex.cons {k n : ℕ} (c : Fin k) (v : KAryTreeVertex k n) :
    KAryTreeVertex k (n + 1) :=
  ⟨c :: v.path, by simpa using Nat.succ_lt_succ v.length_lt⟩

@[simp]
theorem KAryTreeVertex.path_cons {k n : ℕ} (c : Fin k) (v : KAryTreeVertex k n) :
    (v.cons c).path = c :: v.path := by rfl

/-- Append a leaf-ward child index `c` to a non-leaf vertex `v` (`A_{p-1}suff_i`). -/
def KAryTreeVertex.child {k n : ℕ} (v : KAryTreeVertex k n) (c : Fin k)
    (hv : v.path.length + 1 < n) : KAryTreeVertex k n :=
  ⟨v.path ++ [c], by simpa using hv⟩

@[simp]
theorem KAryTreeVertex.path_child {k n : ℕ} (v : KAryTreeVertex k n) (c : Fin k)
    (hv : v.path.length + 1 < n) : (v.child c hv).path = v.path ++ [c] := by rfl

/-- `KAryTreeVertex k 0` is empty. -/
def karyTreeVertexZeroEquiv (k : ℕ) : KAryTreeVertex k 0 ≃ Empty where
  toFun v := absurd v.length_lt (Nat.not_lt_zero _)
  invFun e := e.elim
  left_inv v := absurd v.length_lt (Nat.not_lt_zero _)
  right_inv e := e.elim

/-- Recursive decomposition of `KAryTreeVertex k (n + 1)` into the root and `k` copies of
`KAryTreeVertex k n` (`main.tex:205-206`). -/
def karyTreeVertexSuccEquiv (k n : ℕ) :
    KAryTreeVertex k (n + 1) ≃ Unit ⊕ (Fin k × KAryTreeVertex k n) where
  toFun v :=
    match h : v.path with
    | [] => Sum.inl ()
    | c :: rest => Sum.inr (c, ⟨rest, by
        have hlen := v.length_lt
        rw [h, List.length_cons] at hlen
        omega⟩)
  invFun
    | Sum.inl () => KAryTreeVertex.root (Nat.succ_pos n)
    | Sum.inr (c, u) => u.cons c
  left_inv v := by
    cases v with
    | mk p hp =>
      cases p with
      | nil => rfl
      | cons c rest => rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨c, ⟨p, hp⟩⟩
    · rfl
    · rfl

instance instFintypeKAryTreeVertex (k : ℕ) : (n : ℕ) → Fintype (KAryTreeVertex k n)
  | 0 => Fintype.ofEquiv Empty (karyTreeVertexZeroEquiv k).symm
  | n + 1 =>
    let _ := instFintypeKAryTreeVertex k n
    Fintype.ofEquiv (Unit ⊕ (Fin k × KAryTreeVertex k n)) (karyTreeVertexSuccEquiv k n).symm

/-- Number of vertices of the `0`-level `k`-ary tree. -/
@[simp]
theorem card_karyTreeVertex_zero (k : ℕ) : Fintype.card (KAryTreeVertex k 0) = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun v ↦ (karyTreeVertexZeroEquiv k v).elim⟩

/-- Recurrence for the number of vertices of the `n`-level `k`-ary tree. -/
theorem card_karyTreeVertex_succ (k n : ℕ) :
    Fintype.card (KAryTreeVertex k (n + 1)) = 1 + k * Fintype.card (KAryTreeVertex k n) := by
  rw [Fintype.card_congr (karyTreeVertexSuccEquiv k n), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_fin]

/-- Closed-form geometric-sum identity `(k - 1) * |V(T_{k,n})| = k^n - 1` for `1 ≤ k`. -/
theorem mul_card_karyTreeVertex (k n : ℕ) (hk : 1 ≤ k) :
    (k - 1) * Fintype.card (KAryTreeVertex k n) = k ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [card_karyTreeVertex_succ, mul_add, mul_one, mul_left_comm, ih]
    have hpow : 1 ≤ k ^ m := Nat.one_le_pow m k hk
    have hpow' : 1 ≤ k ^ (m + 1) := Nat.one_le_pow (m + 1) k hk
    zify [hk, hpow, hpow']
    ring

/-- The simple undirected graph on `KAryTreeVertex k n` whose edges connect each parent `A_{p-1}`
to its children `A_{p-1}suff_i` (`main.tex:188`). -/
def karyTreeGraph (k n : ℕ) : SimpleGraph (KAryTreeVertex k n) where
  Adj u v := (∃ c : Fin k, v.path = u.path ++ [c]) ∨ (∃ c : Fin k, u.path = v.path ++ [c])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
    · have := congrArg List.length hc; simp at this
    · have := congrArg List.length hc; simp at this⟩

/-- Adjacency characterization for `karyTreeGraph`. -/
theorem karyTreeGraph_adj_iff {k n : ℕ} {u v : KAryTreeVertex k n} :
    (karyTreeGraph k n).Adj u v ↔
      (∃ c : Fin k, v.path = u.path ++ [c]) ∨ (∃ c : Fin k, u.path = v.path ++ [c]) := by rfl

/-- Every non-leaf vertex is adjacent to each of its children. -/
theorem karyTreeGraph_adj_child {k n : ℕ} (v : KAryTreeVertex k n) (c : Fin k)
    (hv : v.path.length + 1 < n) : (karyTreeGraph k n).Adj v (v.child c hv) :=
  Or.inl ⟨c, rfl⟩

/-- The root is adjacent to each depth-`1` vertex `cons c root`. -/
theorem karyTreeGraph_adj_root_cons_root {k n : ℕ} (hn : 1 ≤ n) (c : Fin k) :
    (karyTreeGraph k (n + 1)).Adj (KAryTreeVertex.root (Nat.succ_pos n))
      ((KAryTreeVertex.root hn).cons c) :=
  Or.inl ⟨c, rfl⟩

/-- Prepending a child index `c` gives an induced subgraph embedding of `T_{k,n}` into
`T_{k,n+1}`. -/
def karyTreeConsEmbedding (k n : ℕ) (c : Fin k) :
    karyTreeGraph k n ↪g karyTreeGraph k (n + 1) where
  toFun := KAryTreeVertex.cons c
  inj' u v h := by
    have hp := congrArg KAryTreeVertex.path h
    exact KAryTreeVertex.ext (List.cons.inj hp).2
  map_rel_iff' {u v} := by
    change (karyTreeGraph k (n + 1)).Adj (u.cons c) (v.cons c) ↔ (karyTreeGraph k n).Adj u v
    simp only [karyTreeGraph_adj_iff, KAryTreeVertex.path_cons, List.cons_append,
      List.cons.injEq, true_and]

/-- Every vertex of `karyTreeGraph k n` (`1 ≤ n`) is reachable from the root. -/
theorem karyTreeGraph_reachable_root {k n : ℕ} (hn : 1 ≤ n) (v : KAryTreeVertex k n) :
    (karyTreeGraph k n).Reachable (KAryTreeVertex.root hn) v := by
  rcases v with ⟨p, hp⟩
  induction p using List.reverseRecOn with
  | nil => exact Reachable.refl _
  | append_singleton xs c ih =>
    have hxs : xs.length < n := by simp at hp; omega
    have hadj : (karyTreeGraph k n).Adj ⟨xs, hxs⟩ ⟨xs ++ [c], hp⟩ := Or.inl ⟨c, rfl⟩
    exact (ih hxs).trans hadj.reachable

/-- `karyTreeGraph k n` is connected whenever `1 ≤ n`. -/
theorem karyTreeGraph_connected (k n : ℕ) (hn : 1 ≤ n) : (karyTreeGraph k n).Connected :=
  let _ : Nonempty (KAryTreeVertex k n) := ⟨KAryTreeVertex.root hn⟩
  ⟨fun u v ↦ (karyTreeGraph_reachable_root hn u).symm.trans (karyTreeGraph_reachable_root hn v)⟩

/-- In a `k`-ary tree, every non-empty closed walk of length `≥ 1` has a backtracking step,
so `karyTreeGraph k n` is acyclic. -/
theorem karyTreeGraph_isAcyclic (k n : ℕ) : (karyTreeGraph k n).IsAcyclic := by
  intro v w hw
  have hlen3_w : 3 ≤ w.length := hw.three_le_length
  have hlen_pos : 0 < w.length := by omega
  have hge : ∀ i (hi : i < w.length), (w.getVert i).path.length ≤
      (Finset.univ.sup fun j : Fin w.length ↦ (w.getVert j.1).path.length) := fun i hi ↦
    Finset.le_sup (f := fun j : Fin w.length ↦ (w.getVert j.1).path.length)
      (Finset.mem_univ ⟨i, hi⟩)
  have hne_fin : (Finset.univ : Finset (Fin w.length)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hlen_pos⟩⟩
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne_fin
    (fun j : Fin w.length ↦ (w.getVert j.1).path.length)
  let u := w.getVert jmax.1
  have hu_mem : u ∈ w.support := w.getVert_mem_support jmax.1
  let w' : (karyTreeGraph k n).Walk u u := w.rotate u hu_mem
  have hw' : w'.IsCycle := hw.rotate hu_mem
  have hmax_all : ∀ x ∈ w'.support, x.path.length ≤ u.path.length := by
    intro x hx
    have hx' : x ∈ w.support := (Walk.mem_support_rotate_iff w u hu_mem).1 hx
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.1 hx'
    subst hi_eq
    by_cases hilt : i < w.length
    · rw [← hjmax]; exact hge i hilt
    · have hi_w : i = w.length := by omega
      subst hi_w
      rw [Walk.getVert_length]
      have h0 : (w.getVert 0).path.length ≤ u.path.length := by
        rw [← hjmax]; exact hge 0 hlen_pos
      simpa using h0
  cases h : w' with
  | nil => exact hw'.ne_nil h
  | cons hadj₁ rest =>
    rename_i a
    have ha_mem : a ∈ w'.support := by rw [h]; simp
    have ha_le : a.path.length ≤ u.path.length := hmax_all a ha_mem
    have ha_parent : ∃ c : Fin k, u.path = a.path ++ [c] := by
      rcases hadj₁ with ⟨c, hc⟩ | ⟨c, hc⟩
      · exfalso; have := congrArg List.length hc; simp at this; omega
      · exact ⟨c, hc⟩
    have hrev : w'.reverse.IsCycle := hw'.reverse
    cases hr : w'.reverse with
    | nil => exact hrev.ne_nil hr
    | cons hadj_last rest_rev =>
      rename_i b
      have hb_mem : b ∈ w'.support := by
        have hb_rev : b ∈ w'.reverse.support := by rw [hr]; simp
        rwa [Walk.support_reverse, List.mem_reverse] at hb_rev
      have hb_le : b.path.length ≤ u.path.length := hmax_all b hb_mem
      have hb_parent : ∃ c : Fin k, u.path = b.path ++ [c] := by
        rcases hadj_last with ⟨c, hc⟩ | ⟨c, hc⟩
        · exfalso; have := congrArg List.length hc; simp at this; omega
        · exact ⟨c, hc⟩
      obtain ⟨ca, hca⟩ := ha_parent
      obtain ⟨cb, hcb⟩ := hb_parent
      have hab : a = b := by
        have heq : a.path ++ [ca] = b.path ++ [cb] := hca.symm.trans hcb
        exact KAryTreeVertex.ext (List.append_inj_left' heq rfl)
      have hlen3 : 3 ≤ w'.length := hw'.three_le_length
      have h_edges_nodup : w'.edges.Nodup := hw'.edges_nodup
      rw [h, Walk.edges_cons, List.nodup_cons] at h_edges_nodup
      have hrest_ne : rest.edges ≠ [] := by
        intro hnil
        have hlen_e : w'.edges.length = 1 := by simp [h, hnil]
        rw [Walk.length_edges] at hlen_e
        omega
      have hrev_eq : s(u, b) :: rest_rev.edges = rest.edges.reverse ++ [s(u, a)] := by
        have h1 : w'.reverse.edges = s(u, b) :: rest_rev.edges := by rw [hr]; rfl
        have h2 : w'.reverse.edges = w'.edges.reverse := Walk.edges_reverse w'
        rw [h2, h, Walk.edges_cons, List.reverse_cons] at h1
        exact h1.symm
      cases hre : rest.edges.reverse with
      | nil => exact hrest_ne (List.reverse_eq_nil_iff.1 hre)
      | cons e0 es =>
        rw [hre, List.cons_append] at hrev_eq
        have he0 : s(u, b) = e0 := (List.cons.inj hrev_eq).1
        have hmem_rev : s(u, b) ∈ rest.edges.reverse := by rw [hre, he0]; simp
        have hmem_b : s(u, b) ∈ rest.edges := List.mem_reverse.1 hmem_rev
        rw [← hab] at hmem_b
        exact h_edges_nodup.1 hmem_b

/-- `karyTreeGraph k n` is a tree whenever `1 ≤ n`. -/
theorem karyTreeGraph_isTree (k n : ℕ) (hn : 1 ≤ n) : (karyTreeGraph k n).IsTree :=
  ⟨karyTreeGraph_connected k n hn, karyTreeGraph_isAcyclic k n⟩

/-- Vertices of the quadtree `QT_n` (Definition 01, `main.tex:188`). -/
abbrev QTVertex (n : ℕ) : Type := KAryTreeVertex 4 n

/-- The quadtree graph `QT_n` (Definition 01, `main.tex:188`). -/
abbrev qtGraph (n : ℕ) : SimpleGraph (QTVertex n) := karyTreeGraph 4 n

/-- `QT_n` has `(4^n - 1) / 3` vertices (Definition 01, `main.tex:188`). -/
theorem card_qtVertex (n : ℕ) : Fintype.card (QTVertex n) = (4 ^ n - 1) / 3 := by
  have h : 3 * Fintype.card (QTVertex n) = 4 ^ n - 1 := mul_card_karyTreeVertex 4 n (by omega)
  omega

/-- Vertices of the particular sub-quadtree `PQT_n` (Definition 01, `main.tex:188`). -/
abbrev PQTVertex (n : ℕ) : Type := KAryTreeVertex 3 n

/-- The particular sub-quadtree graph `PQT_n` (Definition 01, `main.tex:188`). -/
abbrev pqtGraph (n : ℕ) : SimpleGraph (PQTVertex n) := karyTreeGraph 3 n

/-- `PQT_n` has `(3^n - 1) / 2` vertices (Definition 01, `main.tex:188`). -/
theorem card_pqtVertex (n : ℕ) : Fintype.card (PQTVertex n) = (3 ^ n - 1) / 2 := by
  have h : 2 * Fintype.card (PQTVertex n) = 3 ^ n - 1 := mul_card_karyTreeVertex 3 n (by omega)
  omega

/-- `PQT_n` is a tree for every `1 ≤ n`. -/
theorem pqtGraph_isTree (n : ℕ) (hn : 1 ≤ n) : (pqtGraph n).IsTree :=
  karyTreeGraph_isTree 3 n hn

/-- `PQT_n` embeds as an induced subgraph of `QT_n` obtained by removing every left child
`0 : Fin 4` (Definition 01, `main.tex:188`). -/
def pqtToQT (n : ℕ) : pqtGraph n ↪g qtGraph n where
  toFun v := ⟨v.path.map Fin.succ, by simpa using v.length_lt⟩
  inj' u v h := by
    have hp := congrArg KAryTreeVertex.path h
    exact KAryTreeVertex.ext (List.map_injective_iff.2 (Fin.succ_injective 3) hp)
  map_rel_iff' {u v} := by
    simp only [karyTreeGraph_adj_iff]
    have hstep : ∀ x y : PQTVertex n,
        (∃ c : Fin 4, y.path.map Fin.succ = x.path.map Fin.succ ++ [c]) ↔
        ∃ c : Fin 3, y.path = x.path ++ [c] := by
      intro x y
      constructor
      · rintro ⟨c, hc⟩
        have hlen : y.path.length = x.path.length + 1 := by
          have := congrArg List.length hc; simpa using this
        cases hy : y.path using List.reverseRecOn with
        | nil => simp [hy] at hlen
        | append_singleton ys d =>
          rw [hy, List.map_append, List.map_singleton] at hc
          have h1 : ys.map Fin.succ = x.path.map Fin.succ :=
            List.append_inj_left' hc rfl
          exact ⟨d, by rw [List.map_injective_iff.2 (Fin.succ_injective 3) h1]⟩
      · rintro ⟨c, hc⟩
        exact ⟨c.succ, by rw [hc, List.map_append, List.map_singleton]⟩
    exact or_congr (hstep u v) (hstep v u)

/-- Canonical induced subgraph embedding of a sub-`PQT_5` rooted at prefix `pref` of length
`n - 5` into `PQT_n` (used in Lemma 4, `main.tex:630-631`). -/
def subPQT5Embedding {n : ℕ} (hn : 5 ≤ n) (pref : Fin (n - 5) → Fin 3) :
    pqtGraph 5 ↪g pqtGraph n where
  toFun s := ⟨List.ofFn pref ++ s.path, by
    rw [List.length_append, List.length_ofFn]
    have hs := s.length_lt
    omega⟩
  inj' u v h := by
    have hp := congrArg KAryTreeVertex.path h
    exact KAryTreeVertex.ext (List.append_cancel_left hp)
  map_rel_iff' {u v} := by
    change (karyTreeGraph 3 n).Adj ⟨List.ofFn pref ++ u.path, _⟩ ⟨List.ofFn pref ++ v.path, _⟩ ↔
      (karyTreeGraph 3 5).Adj u v
    simp only [karyTreeGraph_adj_iff, List.append_assoc]
    have hstep : ∀ x y : List (Fin 3),
        (∃ c : Fin 3, List.ofFn pref ++ y = List.ofFn pref ++ (x ++ [c])) ↔
        ∃ c : Fin 3, y = x ++ [c] := fun x y ↦
      exists_congr fun _ ↦ ⟨List.append_cancel_left, congrArg _⟩
    exact or_congr (hstep u.path v.path) (hstep v.path u.path)

/-- The address path of `subPQT5Embedding hn pref s` is `List.ofFn pref ++ s.path`. -/
@[simp]
theorem subPQT5Embedding_path {n : ℕ} (hn : 5 ≤ n) (pref : Fin (n - 5) → Fin 3)
    (s : PQTVertex 5) :
    (subPQT5Embedding hn pref s).path = List.ofFn pref ++ s.path := by rfl

/-! ### 2. Definition 02: Crossed Cubes `CQ_m` and Sub-Crossed-Cubes -/

/-- Canonical hypercube graph `Q_m` (Definition 02, `main.tex:190-191`), reused from `PaperLib`. -/
abbrev hypercube (m : ℕ) : SimpleGraph (Fin m → Bool) := SimpleGraph.hypercubeGraph m

/-- Canonical crossed cube graph `CQ_m` (Definition 02, `main.tex:190-200`), reused from
`PaperLib`. -/
abbrev crossedCube (m : ℕ) : SimpleGraph (Fin m → Bool) := SimpleGraph.crossedCubeGraph m

/-- Predicate asserting that vertex `x` of `CQ_m` lies in the sub-crossed-cube `sub-CQ_k` whose
top `m - k` bits equal `top` (Notations & Lemma 4, `main.tex:212-214, 631`). -/
def InSubCQ {m k : ℕ} (hk : k ≤ m) (top : Fin (m - k) → Bool) (x : Fin m → Bool) : Prop :=
  ∀ j : Fin (m - k), x ⟨k + j.1, by omega⟩ = top j

/-- Characterization of `InSubCQ`. -/
theorem inSubCQ_iff {m k : ℕ} {hk : k ≤ m} {top : Fin (m - k) → Bool} {x : Fin m → Bool} :
    InSubCQ hk top x ↔ ∀ j : Fin (m - k), x ⟨k + j.1, by omega⟩ = top j := by rfl

/-- Every vertex in `CQ_m` belongs to a unique `sub-CQ_k` given by its top `m - k` bits. -/
def topBits {m k : ℕ} (hk : k ≤ m) (x : Fin m → Bool) : Fin (m - k) → Bool :=
  fun j ↦ x ⟨k + j.1, by omega⟩

theorem inSubCQ_topBits {m k : ℕ} (hk : k ≤ m) (x : Fin m → Bool) :
    InSubCQ hk (topBits hk x) x := fun _ ↦ rfl

/-- Two sub-`CQ_k`s with different top-bit prefixes are disjoint. -/
theorem eq_of_inSubCQ {m k : ℕ} (hk : k ≤ m) {t₁ t₂ : Fin (m - k) → Bool} {x : Fin m → Bool}
    (h₁ : InSubCQ hk t₁ x) (h₂ : InSubCQ hk t₂ x) : t₁ = t₂ :=
  funext fun j ↦ (h₁ j).symm.trans (h₂ j)

/-! ### 3. Definition 03: Graph Embeddings `(f, R)` and Dilation -/

/-- A one-to-one ("one-by-one") graph embedding `(f, R)` of `G` into `H` (Introduction &
Definition 03, `main.tex:180, 202-204`): an injective vertex map `toFun` together with a
symmetric simple-path routing `route` for every edge of `G`. -/
@[ext]
structure GraphEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Injective vertex mapping `f : V(G) → V(H)`. -/
  toFun : V → W
  /-- Injectivity of `f`. -/
  injective : Function.Injective toFun
  /-- Path routing `R(u, v)` connecting `f(u)` to `f(v)` in `H`. -/
  route : ∀ ⦃u v : V⦄, G.Adj u v → H.Walk (toFun u) (toFun v)
  /-- Each routed walk `R(u, v)` is a simple path. -/
  route_isPath : ∀ ⦃u v : V⦄ (h : G.Adj u v), (route h).IsPath
  /-- Undirected symmetry `R(v, u) = R(u, v).reverse`. -/
  route_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), route h.symm = (route h).reverse

/-- Every `GraphEmbedding` induces an injective routing map on undirected edges: if two routed
paths have identical supports up to reversal, they come from the same edge of `G`. -/
theorem GraphEmbedding.route_edge_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : GraphEmbedding G H) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hsup : (e.route h₁).support = (e.route h₂).support ∨
      (e.route h₁).support = (e.route h₂).support.reverse) :
    s(u₁, v₁) = s(u₂, v₂) := by
  have hhead : ∀ ⦃x y : V⦄ (h : G.Adj x y),
      (e.route h).support.head (Walk.support_ne_nil _) = e.toFun x := fun _ _ h ↦
    Walk.head_support (e.route h)
  have hlast : ∀ ⦃x y : V⦄ (h : G.Adj x y),
      (e.route h).support.getLast (Walk.support_ne_nil _) = e.toFun y := fun _ _ h ↦
    Walk.getLast_support (e.route h)
  rcases hsup with heq | hrev
  · have hu : e.toFun u₁ = e.toFun u₂ := by
      rw [← hhead h₁, ← hhead h₂]; congr 1
    have hv : e.toFun v₁ = e.toFun v₂ := by
      rw [← hlast h₁, ← hlast h₂]; congr 1
    rw [e.injective hu, e.injective hv]
  · have hu : e.toFun u₁ = e.toFun v₂ := by
      rw [← hhead h₁, ← hlast h₂,
        ← List.head_reverse (List.reverse_ne_nil_iff.2 (Walk.support_ne_nil _))]
      congr 1
    have hv : e.toFun v₁ = e.toFun u₂ := by
      rw [← hlast h₁, ← hhead h₂,
        ← List.getLast_reverse (List.reverse_ne_nil_iff.2 (Walk.support_ne_nil _))]
      congr 1
    rw [e.injective hu, e.injective hv, Sym2.eq_swap]

/-- Predicate asserting that every routed path in `e` has length at most `d`. -/
def GraphEmbedding.HasRouteDilationLe {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : GraphEmbedding G H) (d : ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), (e.route h).length ≤ d

/-- Characterization of `GraphEmbedding.HasRouteDilationLe`. -/
theorem GraphEmbedding.hasRouteDilationLe_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : GraphEmbedding G H} {d : ℕ} :
    e.HasRouteDilationLe d ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v), (e.route h).length ≤ d := by rfl

/-- The dilation of a vertex mapping `f : V → W` from `G` into `H` (Definition 03,
`main.tex:203`), defined in `ℕ∞` as the supremum of `H.edist (f u) (f v)` over all edges `(u, v)`
of `G` (avoiding totalization artifacts on disconnected pairs). -/
noncomputable def embeddingDilation {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) : ℕ∞ :=
  ⨆ e : { p : V × V // G.Adj p.1 p.2 }, H.edist (f e.1.1) (f e.1.2)

/-- Characterization of `embeddingDilation G H f ≤ d`. -/
theorem embeddingDilation_le_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {d : ℕ∞} :
    embeddingDilation G H f ≤ d ↔ ∀ ⦃u v : V⦄, G.Adj u v → H.edist (f u) (f v) ≤ d := by
  simp only [embeddingDilation, iSup_le_iff, Subtype.forall, Prod.forall]

/-- A route dilation bound `≤ d` implies both `H.edist (f u) (f v) ≤ d`, `H.dist (f u) (f v) ≤ d`,
reachability, and `embeddingDilation G H f ≤ d`. -/
theorem GraphEmbedding.edist_le_of_hasRouteDilationLe {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {e : GraphEmbedding G H} {d : ℕ} (hd : e.HasRouteDilationLe d)
    {u v : V} (h : G.Adj u v) : H.edist (e.toFun u) (e.toFun v) ≤ d :=
  (H.edist_le (e.route h)).trans (Nat.cast_le.2 (hd h))

theorem GraphEmbedding.dist_le_of_hasRouteDilationLe {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {e : GraphEmbedding G H} {d : ℕ} (hd : e.HasRouteDilationLe d)
    {u v : V} (h : G.Adj u v) : H.dist (e.toFun u) (e.toFun v) ≤ d :=
  (H.dist_le (e.route h)).trans (hd h)

theorem GraphEmbedding.embeddingDilation_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : GraphEmbedding G H} {d : ℕ} (hd : e.HasRouteDilationLe d) :
    embeddingDilation G H e.toFun ≤ d :=
  embeddingDilation_le_iff.2 fun _ _ h ↦ e.edist_le_of_hasRouteDilationLe hd h

/-- Exact dilation equality when an upper bound `d` is achieved by some edge of `G`. -/
theorem embeddingDilation_eq_of_le_of_exists {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} {d : ℕ∞}
    (hle : embeddingDilation G H f ≤ d)
    (hex : ∃ u v, G.Adj u v ∧ d ≤ H.edist (f u) (f v)) :
    embeddingDilation G H f = d := by
  apply le_antisymm hle
  obtain ⟨u, v, huv, hge⟩ := hex
  exact hge.trans (le_iSup (fun e : { p : V × V // G.Adj p.1 p.2 } ↦ H.edist (f e.1.1) (f e.1.2))
    ⟨(u, v), huv⟩)

/-! ### 4. Section 3.1: Dimension Function `dimCQ n` -/

/-- Target crossed-cube dimension `m` as a function of the height `n` of `PQT_n`
(Section 3.1, `main.tex:227-233`, with the ceiling `⌈log₂((3^n - 1) / 2)⌉` made explicit
for `n ≤ 8` in agreement with Tables 1–5). -/
def dimCQ (n : ℕ) : ℕ :=
  if n ≤ 8 then Nat.clog 2 ((3 ^ n - 1) / 2) else (n - 8) * 2 + 12

@[simp] theorem dimCQ_zero : dimCQ 0 = 0 := by decide
@[simp] theorem dimCQ_one : dimCQ 1 = 0 := by decide
@[simp] theorem dimCQ_two : dimCQ 2 = 2 := by decide
@[simp] theorem dimCQ_three : dimCQ 3 = 4 := by decide
@[simp] theorem dimCQ_four : dimCQ 4 = 6 := by decide
@[simp] theorem dimCQ_five : dimCQ 5 = 7 := by decide
@[simp] theorem dimCQ_six : dimCQ 6 = 9 := by decide
@[simp] theorem dimCQ_seven : dimCQ 7 = 11 := by decide
@[simp] theorem dimCQ_eight : dimCQ 8 = 12 := by decide

/-- For `n ≥ 8`, increasing `n` by `1` increases `dimCQ n` by `2`. -/
theorem dimCQ_succ_of_eight_le {n : ℕ} (hn : 8 ≤ n) : dimCQ (n + 1) = dimCQ n + 2 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · decide
  · have h1 : ¬ (n + 1 ≤ 8) := by omega
    have h2 : ¬ (n ≤ 8) := by omega
    simp only [dimCQ, h1, h2, ↓reduceIte]
    omega

/-- For `n ≥ 5`, `dimCQ n ≥ 7`. -/
theorem seven_le_dimCQ {n : ℕ} (hn : 5 ≤ n) : 7 ≤ dimCQ n := by
  by_cases h8 : n ≤ 8
  · interval_cases n <;> decide
  · simp only [dimCQ, h8, ↓reduceIte]; omega

/-- Capacity bound: `|V(PQT_n)| ≤ 2 ^ dimCQ n` for every `n`. -/
theorem card_pqtVertex_le_two_pow_dimCQ (n : ℕ) :
    Fintype.card (PQTVertex n) ≤ 2 ^ dimCQ n := by
  rw [card_pqtVertex]
  by_cases h8 : n ≤ 8
  · simp only [dimCQ, h8, ↓reduceIte]
    exact Nat.le_pow_clog (by decide) _
  · induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm8 : m ≤ 8
      · have hm : m = 8 := by omega
        subst hm; decide
      · have hle : (3 ^ m - 1) / 2 ≤ 2 ^ dimCQ m := ih hm8
        rw [dimCQ_succ_of_eight_le (by omega)]
        have hrec : (3 ^ (m + 1) - 1) / 2 = 3 * ((3 ^ m - 1) / 2) + 1 := by
          rw [← card_pqtVertex (m + 1), ← card_pqtVertex m]
          change Fintype.card (KAryTreeVertex 3 (m + 1)) = 3 * Fintype.card (KAryTreeVertex 3 m) + 1
          rw [card_karyTreeVertex_succ]
          omega
        have hpos : 1 ≤ 2 ^ dimCQ m := Nat.one_le_pow _ 2 (by omega)
        have hpow2 : 2 ^ (dimCQ m + 2) = 4 * 2 ^ dimCQ m := by ring
        omega

end Papers.arxiv_2208_11172
