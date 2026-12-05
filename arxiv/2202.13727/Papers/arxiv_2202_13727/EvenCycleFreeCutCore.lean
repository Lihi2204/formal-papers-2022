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

public import Papers.arxiv_2202_13727.GreedyCut
import Mathlib.Tactic.Linarith

/-!
# Single-Block Primitives and Step-Function Theory for Lemma 4

This module implements the linear-time per-block primitives and proves the exact single-block
characterization underlying **Lemma 4** (`lem4`, Section 4 of `arXiv:2202.13727`):

For each IOC tree block `H_k` in an even-cycle-free connected graph `G`, `H_k` is a tree connected
to its unique root `r_k ∈ H_{> k}` by exactly two edges `s(u₁, r_k), s(u₂, r_k)`. Letting `P` be
the unique path from `u₁` to `u₂` in `H_k` (of odd length `L`), `d(v) = decide (dep[v] % 2 = 1)`
the canonical 2-coloring of `H_k`, and `idx(v) ∈ {0, ..., L}` the projection index of `v` onto `P`,
a Boolean coloring `c` of `H_k ∪ {r_k}` with `c r_k = b` leaves at most one edge of
`E(H_k) ∪ {s(u₁, r_k), s(u₂, r_k)}` monochromatic **if and only if** the relative parity
`c v == d v` is a step function `if idx(v) < s then b else !b` for some `s ∈ {0, ..., L + 1}`.

## Main definitions

* `BlockRec`: saved per-block data (`root`, `verts`, `sTrue`, `sFalse`) for the backward pass.
* `findCrossEdges`, `treeDFSLoop`, `extractPathLoop`, `initPathIdx`, `propagateIdxLoop`.

## Main results

* `findCrossEdges_spec`, `treeDFSLoop_spec`, `extractPathLoop_spec`, `initPathIdx_spec`,
  `propagateIdxLoop_spec`.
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

private theorem vec_get_congr {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : i = j) :
    v[i] = v[j] := by
  subst h; rfl

/-- Minimum of two `Option ℕ` values (`none` represents `+∞`). -/
def minOpt (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- Strict interval separation predicate `a < b` where `none` represents `-∞` on the left and
`+∞` on the right. -/
def optLt (a b : Option ℕ) : Bool :=
  match a, b with
  | some x, some y => decide (x < y)
  | _, _ => true

/-- Characterization of `minOpt a b = some d`. -/
theorem minOpt_eq_some_iff {a b : Option ℕ} {d : ℕ} (h : minOpt a b = some d) :
    (a = some d ∨ b = some d) ∧ (∀ x, a = some x → d ≤ x) ∧ (∀ y, b = some y → d ≤ y) := by
  cases a with
  | none =>
    cases b with
    | none => simp [minOpt] at h
    | some y =>
      simp only [minOpt, Option.some.injEq] at h; subst h
      exact ⟨Or.inr rfl, by simp, fun _ hy => by cases hy; exact le_rfl⟩
  | some x =>
    cases b with
    | none =>
      simp only [minOpt, Option.some.injEq] at h; subst h
      exact ⟨Or.inl rfl, fun _ hx => by cases hx; exact le_rfl, by simp⟩
    | some y =>
      simp only [minOpt, Option.some.injEq] at h; subst h
      refine ⟨?_, fun _ hx => by cases hx; exact min_le_left _ _,
        fun _ hy => by cases hy; exact min_le_right _ _⟩
      rcases min_choice x y with hmin | hmin <;> simp [hmin]

/-- Characterization of `maxOpt a b = some d`. -/
theorem maxOpt_eq_some_iff {a b : Option ℕ} {d : ℕ} (h : maxOpt a b = some d) :
    (a = some d ∨ b = some d) ∧ (∀ x, a = some x → x ≤ d) ∧ (∀ y, b = some y → y ≤ d) := by
  cases a with
  | none =>
    rw [maxOpt_none_left] at h; subst h
    exact ⟨Or.inr rfl, by simp, fun _ hy => by cases hy; exact le_rfl⟩
  | some x =>
    cases b with
    | none =>
      rw [maxOpt_none_right] at h; cases h
      exact ⟨Or.inl rfl, fun _ hx => by cases hx; exact le_rfl, by simp⟩
    | some y =>
      rw [maxOpt_some_some] at h; cases h
      refine ⟨?_, fun _ hx => by cases hx; exact le_max_left _ _,
        fun _ hy => by cases hy; exact le_max_right _ _⟩
      rcases max_choice x y with hmax | hmax <;> simp [hmax]

/-- Upper bound witness for `maxOpt` on the left operand. -/
theorem maxOpt_ge_left {a b : Option ℕ} {x : ℕ} (h : a = some x) :
    ∃ d, maxOpt a b = some d ∧ x ≤ d := by
  subst h
  cases b with
  | none => exact ⟨x, maxOpt_none_right _, le_rfl⟩
  | some y => exact ⟨max x y, maxOpt_some_some x y, le_max_left x y⟩

/-- Upper bound witness for `maxOpt` on the right operand. -/
theorem maxOpt_ge_right {a b : Option ℕ} {y : ℕ} (h : b = some y) :
    ∃ d, maxOpt a b = some d ∧ y ≤ d := by
  subst h
  cases a with
  | none => exact ⟨y, maxOpt_none_left _, le_rfl⟩
  | some x => exact ⟨max x y, maxOpt_some_some x y, le_max_right x y⟩

/-- Lower bound witness for `minOpt` on the left operand. -/
theorem minOpt_le_left {a b : Option ℕ} {x : ℕ} (h : a = some x) :
    ∃ d, minOpt a b = some d ∧ d ≤ x := by
  subst h
  cases b with
  | none => exact ⟨x, rfl, le_rfl⟩
  | some y => exact ⟨min x y, rfl, min_le_left x y⟩

/-- Lower bound witness for `minOpt` on the right operand. -/
theorem minOpt_le_right {a b : Option ℕ} {y : ℕ} (h : b = some y) :
    ∃ d, minOpt a b = some d ∧ d ≤ y := by
  subst h
  cases a with
  | none => exact ⟨y, rfl, le_rfl⟩
  | some x => exact ⟨min x y, rfl, min_le_right x y⟩

/-- Boolean characterization of `optLt`. -/
theorem optLt_iff (a b : Option ℕ) :
    optLt a b = true ↔ ∀ x y : ℕ, a = some x → b = some y → x < y := by
  cases a <;> cases b <;> simp [optLt]

/-- Saved per-block reconstruction data computed during the forward pass of Lemma 4. -/
structure BlockRec (n : ℕ) where
  /-- Unique attachment root `r_i ∈ strictSuffixVerts H i`. -/
  root : Fin n
  /-- Vertex list of component `H_i`. -/
  verts : List (Fin n)
  /-- Step split point when `ans[root] = true`. -/
  sTrue : ℕ
  /-- Step split point when `ans[root] = false`. -/
  sFalse : ℕ

/-- Collects all directed cross-edges `(u, w)` with `u ∈ verts` and `k < compId[w]`. -/
private def findCrossNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u : Fin n)
    (acc : List (Fin n × Fin n)) (w : Fin n) : TimeM ℕ (List (Fin n × Fin n)) := do
  let cw ← vget compId w
  if k < cw then pure ((u, w) :: acc) else pure acc

private def findCrossOuter {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (k : ℕ) (acc : List (Fin n × Fin n)) (u : Fin n) : TimeM ℕ (List (Fin n × Fin n)) := do
  let nbrs ← vget adj u
  listFoldM nbrs acc (findCrossNbr compId k u)

/-- Scans `verts` and collects all cross-edges `(u, w)` to components with index `> k`. -/
def findCrossEdges {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (verts : List (Fin n)) : TimeM ℕ (List (Fin n × Fin n)) :=
  listFoldM verts [] (findCrossOuter adj compId k)

/-- Mutable state for the local tree-DFS pass computing `vis`, `dep`, and `par`. -/
structure TreeDFSState (n : ℕ) where
  /-- Shared visited bitvector (monotone `false → true`). -/
  vis : Vector Bool n
  /-- Tree depth from the block start vertex `u₁`. -/
  dep : Vector ℕ n
  /-- Parent pointer in the spanning tree of the block. -/
  par : Vector (Fin n) n

private def treeDFSNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u : Fin n) (du : ℕ)
    (st : TreeDFSState n × List (Fin n)) (w : Fin n) :
    TimeM ℕ (TreeDFSState n × List (Fin n)) := do
  let cw ← vget compId w
  if cw == k then
    let vw ← vget st.1.vis w
    if vw then pure st
    else do
      let vis' ← vset st.1.vis w true
      let dep' ← vset st.1.dep w (du + 1)
      let par' ← vset st.1.par w u
      pure (⟨vis', dep', par'⟩, w :: st.2)
  else pure st

/-- One push-time DFS expansion step on vertex `u` inside component `k`, recording `dep` and
`par`. -/
def treeDFSStep {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (st : TreeDFSState n) (u : Fin n) (rest : List (Fin n)) :
    TimeM ℕ (TreeDFSState n × List (Fin n)) := do
  let du ← vget st.dep u
  let nbrs ← vget adj u
  listFoldM nbrs (st, rest) (treeDFSNbr compId k u du)

/-- Push-time DFS loop on component `k` computing depths `dep` and parent pointers `par`. -/
def treeDFSLoop {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ) :
    ℕ → TreeDFSState n → List (Fin n) → TimeM ℕ (TreeDFSState n)
  | 0, st, _ => pure st
  | _ + 1, st, [] => pure st
  | fuel + 1, st, u :: rest => do
    TimeM.tick 1
    let res ← treeDFSStep adj compId k st u rest
    treeDFSLoop adj compId k fuel res.1 res.2

/-- Climbs `par` from `cur` for `steps` steps, returning `[v_0, ..., cur]` in root-to-`cur`
order. -/
def extractPathLoop {n : ℕ} (par : Vector (Fin n) n) :
    ℕ → Fin n → List (Fin n) → TimeM ℕ (List (Fin n))
  | 0, _, acc => pure acc
  | steps + 1, cur, acc => do
    TimeM.tick 1
    let p ← vget par cur
    extractPathLoop par steps p (p :: acc)

/-- Marks each vertex `path[j]` with `pidx[path[j]] := some j`. -/
def initPathIdx {n : ℕ} (pidx : Vector (Option ℕ) n) (path : List (Fin n)) :
    TimeM ℕ (Vector (Option ℕ) n) :=
  listFoldM path.zipIdx pidx fun vec pair => vset vec pair.1 (some pair.2)

private def propIdxNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (iu : Option ℕ)
    (st : Vector (Option ℕ) n × List (Fin n)) (w : Fin n) :
    TimeM ℕ (Vector (Option ℕ) n × List (Fin n)) := do
  let cw ← vget compId w
  if cw == k then
    let pw ← vget st.1 w
    if pw.isNone then do
      let pidx' ← vset st.1 w iu
      pure (pidx', w :: st.2)
    else pure st
  else pure st

/-- One push-time DFS step propagating `pidx[u]` to all unindexed neighbors `w` in component `k`. -/
def propagateIdxStep {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (pidx : Vector (Option ℕ) n) (u : Fin n) (rest : List (Fin n)) :
    TimeM ℕ (Vector (Option ℕ) n × List (Fin n)) := do
  let iu ← vget pidx u
  let nbrs ← vget adj u
  listFoldM nbrs (pidx, rest) (propIdxNbr compId k iu)

/-- Push-time DFS loop propagating projection indices `pidx` from path `P` to all of `H_k`. -/
def propagateIdxLoop {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ) :
    ℕ → Vector (Option ℕ) n → List (Fin n) → TimeM ℕ (Vector (Option ℕ) n)
  | 0, pidx, _ => pure pidx
  | _ + 1, pidx, [] => pure pidx
  | fuel + 1, pidx, u :: rest => do
    TimeM.tick 1
    let res ← propagateIdxStep adj compId k pidx u rest
    propagateIdxLoop adj compId k fuel res.1 res.2

section PrimitiveSpecs

private theorem findCrossNbr_ret {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u : Fin n)
    (acc : List (Fin n × Fin n)) (w : Fin n) :
    (findCrossNbr compId k u acc w).ret =
      if k < compId[w] then (u, w) :: acc else acc := by
  simp only [findCrossNbr, vget_bind]
  by_cases h : k < compId[w] <;> simp only [h, ↓reduceIte, TimeM.ret_pure]

private theorem findCrossNbr_time_le {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u : Fin n)
    (acc : List (Fin n × Fin n)) (w : Fin n) :
    (findCrossNbr compId k u acc w).time ≤ 1 := by
  simp only [findCrossNbr, vget_bind]
  split_ifs <;> simp

/-- Correctness and amortized `O(|verts| + ∑ deg)` time bound for `findCrossEdges`. -/
theorem findCrossEdges_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (verts : List (Fin n)) (hnd : verts.Nodup) :
    let res := (findCrossEdges A.adj compId k verts).ret
    res.Nodup ∧
    (∀ p : Fin n × Fin n, p ∈ res ↔ p.1 ∈ verts ∧ G.Adj p.1 p.2 ∧ k < compId[p.2]) ∧
    (findCrossEdges A.adj compId k verts).time ≤
      2 * (∑ u ∈ verts.toFinset, (A.adj[u]).length) + 3 * verts.length + 1 := by
  have hinner : ∀ (u : Fin n) (L : List (Fin n)) (acc : List (Fin n × Fin n)),
      L.Nodup → acc.Nodup → (∀ w ∈ L, (u, w) ∉ acc) →
      let r := (listFoldM L acc (findCrossNbr compId k u)).ret
      r.Nodup ∧
      (∀ p : Fin n × Fin n, p ∈ r ↔ p ∈ acc ∨ (p.1 = u ∧ p.2 ∈ L ∧ k < compId[p.2])) := by
    intro u L
    induction L with
    | nil =>
      intro acc _ hndA _
      exact ⟨hndA, fun p => by simp ⟩
    | cons w ws ih =>
      intro acc hndL hndA hdisj
      obtain ⟨hw_not, hws_nd⟩ := List.nodup_cons.mp hndL
      have hcons : (listFoldM (w :: ws) acc (findCrossNbr compId k u)).ret =
          (listFoldM ws (findCrossNbr compId k u acc w).ret (findCrossNbr compId k u)).ret := by
        simp
      dsimp only
      rw [hcons, findCrossNbr_ret]
      by_cases hkw : k < compId[w]
      · simp only [hkw, ↓reduceIte]
        have hndA' : ((u, w) :: acc).Nodup :=
          List.nodup_cons.mpr ⟨hdisj w List.mem_cons_self, hndA⟩
        have hdisj' : ∀ z ∈ ws, (u, z) ∉ (u, w) :: acc := fun z hz hm => by
          rcases List.mem_cons.mp hm with heq | hm'
          · exact hw_not ((Prod.mk.inj heq).2 ▸ hz)
          · exact hdisj z (List.mem_cons_of_mem w hz) hm'
        obtain ⟨ih_nd, ih_mem⟩ := ih ((u, w) :: acc) hws_nd hndA' hdisj'
        refine ⟨ih_nd, fun p => ?_⟩
        rw [ih_mem, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hacc) | ⟨h1, h2, h3⟩)
          · exact Or.inr ⟨rfl, Or.inl rfl, hkw⟩
          · exact Or.inl hacc
          · exact Or.inr ⟨h1, Or.inr h2, h3⟩
        · rintro (hacc | ⟨h1, rfl | h2, h3⟩)
          · exact Or.inl (Or.inr hacc)
          · exact Or.inl (Or.inl (Prod.ext h1 rfl))
          · exact Or.inr ⟨h1, h2, h3⟩
      · simp only [hkw, ↓reduceIte]
        obtain ⟨ih_nd, ih_mem⟩ :=
          ih acc hws_nd hndA (fun z hz => hdisj z (List.mem_cons_of_mem w hz))
        refine ⟨ih_nd, fun p => ?_⟩
        rw [ih_mem, List.mem_cons]
        constructor
        · rintro (hacc | ⟨h1, h2, h3⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨h1, Or.inr h2, h3⟩
        · rintro (hacc | ⟨h1, rfl | h2, h3⟩)
          · exact Or.inl hacc
          · exact absurd h3 hkw
          · exact Or.inr ⟨h1, h2, h3⟩
  have houter : ∀ (L : List (Fin n)) (acc : List (Fin n × Fin n)),
      L.Nodup → acc.Nodup → (∀ p ∈ acc, p.1 ∉ L) →
      let m := listFoldM L acc (findCrossOuter A.adj compId k)
      m.ret.Nodup ∧
      (∀ p : Fin n × Fin n, p ∈ m.ret ↔ p ∈ acc ∨ (p.1 ∈ L ∧ G.Adj p.1 p.2 ∧ k < compId[p.2])) ∧
      m.time ≤ 2 * (∑ u ∈ L.toFinset, (A.adj[u]).length) + 3 * L.length + 1 := by
    intro L
    induction L with
    | nil =>
      intro acc _ hndA _
      exact ⟨hndA, fun p => by simp, by simp⟩
    | cons u us ih =>
      intro acc hndL hndA hdisj
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hndL
      have hu_not_f : u ∉ us.toFinset := by simpa using hu_not
      have hst_nd_mem := hinner u A.adj[u] acc (A.nodup u) hndA
        (fun w _ hm => hdisj (u, w) hm List.mem_cons_self)
      have hst_ret : (findCrossOuter A.adj compId k acc u).ret =
          (listFoldM A.adj[u] acc (findCrossNbr compId k u)).ret := by
        simp [findCrossOuter]
      have hst_t : (findCrossOuter A.adj compId k acc u).time ≤ 2 * (A.adj[u]).length + 2 := by
        unfold findCrossOuter
        rw [TimeM.time_bind]
        have t1 : (vget A.adj u).time = 1 := rfl
        have t2 := listFoldM_time_le A.adj[u] acc (findCrossNbr compId k u) 1
          (fun b a _ => findCrossNbr_time_le compId k u b a)
        change (vget A.adj u).time +
          (listFoldM A.adj[u] acc (findCrossNbr compId k u)).time ≤ _
        omega
      have hdisj' : ∀ p ∈ (findCrossOuter A.adj compId k acc u).ret, p.1 ∉ us := fun p hp hpu => by
        rw [hst_ret, hst_nd_mem.2] at hp
        rcases hp with hacc | ⟨rfl, _, _⟩
        · exact hdisj p hacc (List.mem_cons_of_mem u hpu)
        · exact hu_not hpu
      obtain ⟨ih_nd, ih_mem, ih_t⟩ := ih (findCrossOuter A.adj compId k acc u).ret hus_nd
        (by rw [hst_ret]; exact hst_nd_mem.1) hdisj'
      have hcons_r : (listFoldM (u :: us) acc (findCrossOuter A.adj compId k)).ret =
          (listFoldM us (findCrossOuter A.adj compId k acc u).ret
            (findCrossOuter A.adj compId k)).ret := by simp
      have hcons_t : (listFoldM (u :: us) acc (findCrossOuter A.adj compId k)).time =
          1 + (findCrossOuter A.adj compId k acc u).time +
            (listFoldM us (findCrossOuter A.adj compId k acc u).ret
              (findCrossOuter A.adj compId k)).time := by
        simp only [listFoldM_cons_time]; omega
      dsimp only
      rw [hcons_r, hcons_t, List.toFinset_cons, Finset.sum_insert hu_not_f, List.length_cons]
      refine ⟨ih_nd, fun p => ?_, by omega⟩
      rw [ih_mem, hst_ret, hst_nd_mem.2, List.mem_cons, A.mem_iff]
      constructor
      · rintro ((hacc | ⟨rfl, hadj, hkw⟩) | ⟨h1, h2, h3⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨Or.inl rfl, hadj, hkw⟩
        · exact Or.inr ⟨Or.inr h1, h2, h3⟩
      · rintro (hacc | ⟨rfl | h1, h2, h3⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr ⟨rfl, h2, h3⟩)
        · exact Or.inr ⟨h1, h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := houter verts [] hnd List.nodup_nil (by simp)
  exact ⟨h1, fun p => by simpa [findCrossEdges] using h2 p, h3⟩

private theorem treeDFSNbr_time_le {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u : Fin n) (du : ℕ)
    (st : TreeDFSState n × List (Fin n)) (w : Fin n) :
    (treeDFSNbr compId k u du st w).time ≤ 5 := by
  simp only [treeDFSNbr, vget_bind, vset_bind]
  split_ifs <;> simp

private theorem treeDFSNbr_ret {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (u : Fin n) (du : ℕ)
    (st : TreeDFSState n × List (Fin n)) (w : Fin n) :
    (treeDFSNbr compId k u du st w).ret =
      if compId[w] == k then
        if st.1.vis[w] then st
        else (⟨st.1.vis.set w true, st.1.dep.set w (du + 1), st.1.par.set w u⟩, w :: st.2)
      else st := by
  simp only [treeDFSNbr, vget_bind, vset_bind]
  split_ifs <;> simp

/-- Unfinished vertices in component `S` during `treeDFSLoop` (unvisited or still on `stk`). -/
def treeRemSet {n : ℕ} (S : Finset (Fin n)) (vis : Vector Bool n) (stk : List (Fin n)) :
    Finset (Fin n) :=
  S.filter (fun w => vis[w] = false ∨ w ∈ stk)

/-- Tree parent-depth invariant maintained by `treeDFSLoop` on component `S` rooted at `r0`. -/
def TreeParInv {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r0 : Fin n)
    (st : TreeDFSState n) : Prop :=
  ∀ w ∈ S, st.vis[w] = true →
    (w = r0 ∧ st.dep[w] = 0 ∧ st.par[w] = r0) ∨
    (w ≠ r0 ∧ st.par[w] ∈ S ∧ st.vis[st.par[w]] = true ∧ G.Adj st.par[w] w ∧
      st.dep[w] = st.dep[st.par[w]] + 1)

/-- Semantic unfolding of `TreeParInv`. -/
theorem treeParInv_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {r0 : Fin n}
    {st : TreeDFSState n} :
    TreeParInv G S r0 st ↔
      ∀ w ∈ S, st.vis[w] = true →
        (w = r0 ∧ st.dep[w] = 0 ∧ st.par[w] = r0) ∨
        (w ≠ r0 ∧ st.par[w] ∈ S ∧ st.vis[st.par[w]] = true ∧ G.Adj st.par[w] w ∧
          st.dep[w] = st.dep[st.par[w]] + 1) :=
  Iff.rfl

/-- Potential for `treeDFSLoop`. -/
def treeDFSPot {n : ℕ} (adj : Vector (List (Fin n)) n) (S : Finset (Fin n))
    (vis : Vector Bool n) (stk : List (Fin n)) : ℕ :=
  ∑ v ∈ treeRemSet S vis stk, (6 * (adj[v]).length + 4)

/-- Membership characterization for `treeRemSet`. -/
theorem mem_treeRemSet {n : ℕ} {S : Finset (Fin n)} {vis : Vector Bool n} {stk : List (Fin n)}
    {w : Fin n} :
    w ∈ treeRemSet S vis stk ↔ w ∈ S ∧ (vis[w] = false ∨ w ∈ stk) := by
  simp [treeRemSet]

/-- Bound on `treeDFSPot` in terms of component vertex degrees. -/
theorem treeDFSPot_le {n : ℕ} (adj : Vector (List (Fin n)) n) (S : Finset (Fin n))
    (vis : Vector Bool n) (stk : List (Fin n)) :
    treeDFSPot adj S vis stk ≤ ∑ v ∈ S, (6 * (adj[v]).length + 4) :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)

private theorem treeDFSStep_fold_spec {n : ℕ} {G : SimpleGraph (Fin n)} (compId : Vector ℕ n)
    (k : ℕ) (S : Finset (Fin n)) (r0 : Fin n)
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (st0 : TreeDFSState n) (u : Fin n) (huS : u ∈ S) :
    ∀ (L : List (Fin n)) (s : TreeDFSState n) (stk : List (Fin n)),
      (∀ w ∈ L, G.Adj u w) →
      (∀ w : Fin n, w ∉ S → s.vis[w] = st0.vis[w] ∧ s.dep[w] = st0.dep[w] ∧
        s.par[w] = st0.par[w]) →
      (∀ w : Fin n, st0.vis[w] = true → s.vis[w] = true ∧ s.dep[w] = st0.dep[w] ∧
        s.par[w] = st0.par[w]) →
      stk.Nodup →
      (∀ w ∈ stk, w ∈ S ∧ s.vis[w] = true) →
      TreeParInv G S r0 s →
      s.vis[r0] = true →
      s.vis[u] = true → s.dep[u] = st0.dep[u] →
      let r := (listFoldM L (s, stk) (treeDFSNbr compId k u st0.dep[u])).ret
      (∀ w : Fin n, w ∉ S → r.1.vis[w] = st0.vis[w] ∧ r.1.dep[w] = st0.dep[w] ∧
        r.1.par[w] = st0.par[w]) ∧
      (∀ w : Fin n, s.vis[w] = true → r.1.vis[w] = true ∧ r.1.dep[w] = s.dep[w] ∧
        r.1.par[w] = s.par[w]) ∧
      (∀ w ∈ S, r.1.vis[w] = true ↔ s.vis[w] = true ∨ w ∈ L) ∧
      (∀ w : Fin n, w ∈ r.2 ↔ w ∈ stk ∨ (w ∈ S ∧ w ∈ L ∧ s.vis[w] = false)) ∧
      r.2.Nodup ∧
      (∀ w ∈ r.2, w ∈ S ∧ r.1.vis[w] = true) ∧
      TreeParInv G S r0 r.1 := by
  intro L
  induction L with
  | nil =>
    intro s stk _ hout _ hnd hstk htree _ _ _
    dsimp only; rw [listFoldM_nil_ret]
    exact ⟨hout, fun _ hw => ⟨hw, rfl, rfl⟩, fun _ _ => by simp, fun _ => by simp, hnd, hstk, htree⟩
  | cons z zs ih =>
    intro s stk hL hout hmon hnd hstk htree hr0 hu_vis hu_dep
    have huz : G.Adj u z := hL z List.mem_cons_self
    have hzs : ∀ w ∈ zs, G.Adj u w := fun w hw => hL w (List.mem_cons_of_mem z hw)
    have hcons : (listFoldM (z :: zs) (s, stk) (treeDFSNbr compId k u st0.dep[u])).ret =
        (listFoldM zs (treeDFSNbr compId k u st0.dep[u] (s, stk) z).ret
          (treeDFSNbr compId k u st0.dep[u])).ret := by
      simp
    dsimp only
    rw [hcons, treeDFSNbr_ret]
    by_cases hzS : z ∈ S
    · have hcz : (compId[z] == k) = true := beq_iff_eq.mpr ((hcid z).mpr hzS)
      simp only [hcz, ↓reduceIte]
      cases hvz : s.vis[z] with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ :=
          ih s stk hzs hout hmon hnd hstk htree hr0 hu_vis hu_dep
        refine ⟨i1, i2, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
        · rw [i3 w hwS, List.mem_cons]
          constructor
          · exact fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h'))
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl hvz
            · exact Or.inr h
        · rw [i4 w, List.mem_cons]
          constructor
          · exact fun h => h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, Or.inr h2, h3⟩)
          · rintro (h | ⟨h1, rfl | h2, h3⟩)
            · exact Or.inl h
            · rw [hvz] at h3; cases h3
            · exact Or.inr ⟨h1, h2, h3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let s1 : TreeDFSState n := ⟨s.vis.set z true, s.dep.set z (st0.dep[u] + 1), s.par.set z u⟩
        have hz_not_stk : z ∉ stk := fun h => by
          have := (hstk z h).2; rw [hvz] at this; cases this
        have hmon01 : ∀ w : Fin n, s.vis[w] = true →
            s1.vis[w] = true ∧ s1.dep[w] = s.dep[w] ∧ s1.par[w] = s.par[w] := fun w hw => by
          have hne : w ≠ z := fun h => by subst h; rw [hvz] at hw; cases hw
          exact ⟨by rw [vec_get_set_ne _ hne]; exact hw, vec_get_set_ne _ hne _,
            vec_get_set_ne _ hne _⟩
        have hout1 : ∀ w : Fin n, w ∉ S →
            s1.vis[w] = st0.vis[w] ∧ s1.dep[w] = st0.dep[w] ∧ s1.par[w] = st0.par[w] :=
          fun w hw => by
            have hne : w ≠ z := fun h => hw (h ▸ hzS)
            simpa only [s1, vec_get_set_ne _ hne] using hout w hw
        have hmon1 : ∀ w : Fin n, st0.vis[w] = true →
            s1.vis[w] = true ∧ s1.dep[w] = st0.dep[w] ∧ s1.par[w] = st0.par[w] := fun w hw => by
          obtain ⟨hv0, hd0, hp0⟩ := hmon w hw
          obtain ⟨hv1, hd1, hp1⟩ := hmon01 w hv0
          exact ⟨hv1, hd1.trans hd0, hp1.trans hp0⟩
        have hstk1 : ∀ w ∈ z :: stk, w ∈ S ∧ s1.vis[w] = true := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hzS, vec_get_set_eq s.vis w true⟩
          · exact ⟨(hstk w hw').1, (hmon01 w (hstk w hw').2).1⟩
        have htree1 : TreeParInv G S r0 s1 := by
          intro w hwS hwv
          by_cases hwz : w = z
          · subst hwz
            have hz_ne_r0 : w ≠ r0 := fun h => by subst h; rw [hvz] at hr0; cases hr0
            right
            have hpar_eq : s1.par[w] = u := vec_get_set_eq s.par w u
            have hdep_eq : s1.dep[w] = st0.dep[u] + 1 := vec_get_set_eq s.dep w _
            have hu_vis1 : s1.vis[u] = true := (hmon01 u hu_vis).1
            have hu_dep1 : s1.dep[u] = st0.dep[u] := (hmon01 u hu_vis).2.1.trans hu_dep
            refine ⟨hz_ne_r0, hpar_eq ▸ huS, (vec_get_congr s1.vis hpar_eq).trans hu_vis1,
              hpar_eq ▸ huz, ?_⟩
            rw [hdep_eq, vec_get_congr s1.dep hpar_eq, hu_dep1]
          · have hvw0 : s.vis[w] = true := by rwa [vec_get_set_ne _ hwz] at hwv
            obtain ⟨_, hd1, hp1⟩ := hmon01 w hvw0
            rcases htree w hwS hvw0 with ⟨rfl, hd0, hp0⟩ | ⟨hne, hpS, hpv, hadj, hdep⟩
            · exact Or.inl ⟨rfl, hd1.trans hd0, hp1.trans hp0⟩
            · obtain ⟨hpv1, hpd1, _⟩ := hmon01 s.par[w] hpv
              exact Or.inr ⟨hne, hp1 ▸ hpS, (vec_get_congr s1.vis hp1).trans hpv1, hp1 ▸ hadj,
                by rw [hd1, vec_get_congr s1.dep hp1, hpd1, hdep]⟩
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ :=
          ih s1 (z :: stk) hzs hout1 hmon1 (List.nodup_cons.mpr ⟨hz_not_stk, hnd⟩) hstk1 htree1
            (hmon01 r0 hr0).1 (hmon01 u hu_vis).1 ((hmon01 u hu_vis).2.1.trans hu_dep)
        refine ⟨i1, fun w hw => ?_, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
        · obtain ⟨hv1, hd1, hp1⟩ := hmon01 w hw
          obtain ⟨hv2, hd2, hp2⟩ := i2 w hv1
          exact ⟨hv2, hd2.trans hd1, hp2.trans hp1⟩
        · rw [i3 w hwS, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz
            have h1t : s1.vis[w] = true := vec_get_set_eq s.vis w true
            simp [h1t]
          · rw [vec_get_set_ne _ hwz]; simp [hwz]
        · rw [i4 w, List.mem_cons, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz
            have h1t : s1.vis[w] = true := vec_get_set_eq s.vis w true
            simp [h1t, hzS, hvz]
          · rw [vec_get_set_ne _ hwz]; simp [hwz]
    · have hcz : (compId[z] == k) = false := beq_false_of_ne fun h => hzS ((hcid z).mp h)
      simp only [hcz, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ :=
        ih s stk hzs hout hmon hnd hstk htree hr0 hu_vis hu_dep
      refine ⟨i1, i2, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
      · rw [i3 w hwS, List.mem_cons]
        have hwz : w ≠ z := fun h => hzS (h ▸ hwS)
        simp [hwz]
      · rw [i4 w, List.mem_cons]
        constructor
        · exact fun h => h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, Or.inr h2, h3⟩)
        · rintro (h | ⟨h1, rfl | h2, h3⟩)
          · exact Or.inl h
          · exact absurd h1 hzS
          · exact Or.inr ⟨h1, h2, h3⟩

/-- Full specification of `treeDFSLoop`: discovers every reachable vertex in `S`, records exact
tree depths and parent pointers, leaves vertices outside `S` untouched, and runs in amortized
`treeDFSPot` ticks. -/
theorem treeDFSLoop_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (S : Finset (Fin n)) (r0 : Fin n)
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S) :
    ∀ (fuel : ℕ) (st : TreeDFSState n) (stk : List (Fin n)),
      (treeRemSet S st.vis stk).card ≤ fuel →
      st.vis[r0] = true →
      stk.Nodup →
      (∀ w ∈ stk, w ∈ S ∧ st.vis[w] = true) →
      TreeParInv G S r0 st →
      (∀ x ∈ S, st.vis[x] = true → x ∉ stk → ∀ y ∈ S, G.Adj x y → st.vis[y] = true) →
      let res := (treeDFSLoop A.adj compId k fuel st stk).ret
      (∀ w : Fin n, w ∉ S → res.vis[w] = st.vis[w] ∧ res.dep[w] = st.dep[w] ∧
        res.par[w] = st.par[w]) ∧
      (∀ w : Fin n, st.vis[w] = true → res.vis[w] = true ∧ res.dep[w] = st.dep[w] ∧
        res.par[w] = st.par[w]) ∧
      TreeParInv G S r0 res ∧
      (∀ x ∈ S, res.vis[x] = true → ∀ y ∈ S, G.Adj x y → res.vis[y] = true) ∧
      (treeDFSLoop A.adj compId k fuel st stk).time ≤ treeDFSPot A.adj S st.vis stk := by
  intro fuel
  induction fuel with
  | zero =>
    intro st stk hfuel _ _ hstk htree hfront
    have hemp : treeRemSet S st.vis stk = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    have hstk_nil : stk = [] := by
      cases stk with
      | nil => rfl
      | cons u rest =>
        have hmem : u ∈ treeRemSet S st.vis (u :: rest) :=
          mem_treeRemSet.mpr ⟨(hstk u List.mem_cons_self).1, Or.inr List.mem_cons_self⟩
        rw [hemp] at hmem; cases hmem
    subst hstk_nil
    dsimp only [treeDFSLoop, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => ⟨h, rfl, rfl⟩, htree,
      fun x hxS hxv y hyS hxy => hfront x hxS hxv (by simp) y hyS hxy, Nat.zero_le _⟩
  | succ fuel ih =>
    intro st stk hfuel hr0 hnd hstk htree hfront
    cases stk with
    | nil =>
      dsimp only [treeDFSLoop, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => ⟨h, rfl, rfl⟩, htree,
        fun x hxS hxv y hyS hxy => hfront x hxS hxv (by simp) y hyS hxy, Nat.zero_le _⟩
    | cons u rest =>
      obtain ⟨hu_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨huS, hu_vis⟩ := hstk u List.mem_cons_self
      have hrest_S : ∀ w ∈ rest, w ∈ S ∧ st.vis[w] = true := fun w hw =>
        hstk w (List.mem_cons_of_mem u hw)
      have hstep_ret : (treeDFSStep A.adj compId k st u rest).ret =
          (listFoldM A.adj[u] (st, rest) (treeDFSNbr compId k u st.dep[u])).ret := by
        simp [treeDFSStep]
      have hstep_t : (treeDFSStep A.adj compId k st u rest).time ≤ 6 * (A.adj[u]).length + 3 := by
        unfold treeDFSStep
        rw [TimeM.time_bind, TimeM.time_bind]
        have t1 : (vget st.dep u).time = 1 := rfl
        have t2 : (vget A.adj u).time = 1 := rfl
        have t3 := listFoldM_time_le A.adj[u] (st, rest) (treeDFSNbr compId k u st.dep[u]) 5
          (fun b a _ => treeDFSNbr_time_le compId k u st.dep[u] b a)
        change (vget st.dep u).time + ((vget A.adj u).time +
          (listFoldM A.adj[u] (st, rest) (treeDFSNbr compId k u st.dep[u])).time) ≤ _
        omega
      obtain ⟨hs1, hs2, hs3_raw, hs4_raw, hs5, hs6, hs7⟩ :=
        treeDFSStep_fold_spec compId k S r0 hcid st u huS A.adj[u] st rest
          (fun w hw => (A.mem_iff u w).mp hw) (fun _ _ => ⟨rfl, rfl, rfl⟩)
          (fun _ h => ⟨h, rfl, rfl⟩) hrest_nd hrest_S htree hr0 hu_vis rfl
      set stepRes := (listFoldM A.adj[u] (st, rest) (treeDFSNbr compId k u st.dep[u])).ret
      have hs3 : ∀ w ∈ S, stepRes.1.vis[w] = true ↔ st.vis[w] = true ∨ G.Adj u w := fun w hwS => by
        rw [hs3_raw w hwS, A.mem_iff]
      have hs4 : ∀ w : Fin n, w ∈ stepRes.2 ↔ w ∈ rest ∨ (w ∈ S ∧ G.Adj u w ∧ st.vis[w] = false) :=
        fun w => by rw [hs4_raw w, A.mem_iff]
      have hs8 : ∀ x ∈ S, stepRes.1.vis[x] = true → x ∉ stepRes.2 →
          ∀ y ∈ S, G.Adj x y → stepRes.1.vis[y] = true := by
        intro x hxS hxv hx_not y hyS hxy
        by_cases hxu : x = u
        · subst hxu; exact (hs3 y hyS).mpr (Or.inr hxy)
        · have hxv0 : st.vis[x] = true := by
            cases h0 : st.vis[x] with
            | true => rfl
            | false =>
              rcases (hs3 x hxS).mp hxv with h | h
              · rw [h0] at h; cases h
              · exact absurd ((hs4 x).mpr (Or.inr ⟨hxS, h, h0⟩)) hx_not
          have hx_not_ur : x ∉ u :: rest := by
            rw [List.mem_cons]
            rintro (rfl | hx_r)
            · exact hxu rfl
            · exact hx_not ((hs4 x).mpr (Or.inl hx_r))
          exact (hs2 y (hfront x hxS hxv0 hx_not_ur y hyS hxy)).1
      have hrem_eq : treeRemSet S stepRes.1.vis stepRes.2 =
          (treeRemSet S st.vis (u :: rest)).erase u := by
        ext w
        simp only [treeRemSet, Finset.mem_erase, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hwS, hwf | hws⟩
          · have hwf0 : st.vis[w] = false := by
              cases h0 : st.vis[w] with
              | false => rfl
              | true => have := (hs2 w h0).1; rw [hwf] at this; cases this
            have hne : w ≠ u := fun h => by subst h; rw [hu_vis] at hwf0; cases hwf0
            exact ⟨hne, hwS, Or.inl hwf0⟩
          · rcases (hs4 w).mp hws with hwr | ⟨_, _, hwf0⟩
            · exact ⟨fun h => hu_not_rest (h ▸ hwr), hwS, Or.inr (Or.inr hwr)⟩
            · exact ⟨(fun h => by subst h; rw [hu_vis] at hwf0; cases hwf0), hwS, Or.inl hwf0⟩
        · rintro ⟨hwu, hwS, hwf0 | rfl | hwr⟩
          · cases h1 : stepRes.1.vis[w] with
            | false => exact ⟨hwS, Or.inl rfl⟩
            | true =>
              rcases (hs3 w hwS).mp h1 with ht | hadj
              · rw [hwf0] at ht; cases ht
              · exact ⟨hwS, Or.inr ((hs4 w).mpr (Or.inr ⟨hwS, hadj, hwf0⟩))⟩
          · exact absurd rfl hwu
          · exact ⟨hwS, Or.inr ((hs4 w).mpr (Or.inl hwr))⟩
      have hu_in_rem : u ∈ treeRemSet S st.vis (u :: rest) :=
        mem_treeRemSet.mpr ⟨huS, Or.inr List.mem_cons_self⟩
      have hcard_drop : (treeRemSet S stepRes.1.vis stepRes.2).card + 1 =
          (treeRemSet S st.vis (u :: rest)).card := by
        rw [hrem_eq, Finset.card_erase_add_one hu_in_rem]
      have hpot_drop : treeDFSPot A.adj S stepRes.1.vis stepRes.2 + (6 * (A.adj[u]).length + 4) =
          treeDFSPot A.adj S st.vis (u :: rest) := by
        unfold treeDFSPot
        rw [hrem_eq, Finset.sum_erase_add _ _ hu_in_rem]
      obtain ⟨i1, i2, i3, i4, itime⟩ :=
        ih stepRes.1 stepRes.2 (by omega) (hs2 r0 hr0).1 hs5 hs6 hs7 hs8
      have hret_eq : (treeDFSLoop A.adj compId k (fuel + 1) st (u :: rest)).ret =
          (treeDFSLoop A.adj compId k fuel stepRes.1 stepRes.2).ret := by
        simp [treeDFSLoop, stepRes, hstep_ret]
      have htime_eq : (treeDFSLoop A.adj compId k (fuel + 1) st (u :: rest)).time =
          1 + (treeDFSStep A.adj compId k st u rest).time +
            (treeDFSLoop A.adj compId k fuel stepRes.1 stepRes.2).time := by
        simp only [treeDFSLoop, TimeM.time_bind, TimeM.time_tick, stepRes, hstep_ret]; omega
      dsimp only
      rw [hret_eq, htime_eq]
      refine ⟨fun w hw => ?_, fun w hw => ?_, i3, i4, by omega⟩
      · obtain ⟨a1, a2, a3⟩ := hs1 w hw
        obtain ⟨b1, b2, b3⟩ := i1 w hw
        exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
      · obtain ⟨a1, a2, a3⟩ := hs2 w hw
        obtain ⟨b1, b2, b3⟩ := i2 w a1
        exact ⟨b1, b2.trans a2, b3.trans a3⟩

/-- Predicate asserting that `P` starts with a depth-indexed tree path of length `steps` from `r0`
to `cur` inside `S`. -/
def IsTreePath {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r0 : Fin n)
    (dep : Vector ℕ n) (steps : ℕ) (cur : Fin n) (P : List (Fin n)) : Prop :=
  ∃ hlen : steps < P.length,
    (∀ (j : ℕ) (hj : j ≤ steps), P[j]'(by omega) ∈ S ∧ dep[P[j]'(by omega)] = j) ∧
    P[0]'(by omega) = r0 ∧
    P[steps]'hlen = cur ∧
    (∀ (j : ℕ) (hj : j < steps), G.Adj (P[j]'(by omega)) (P[j + 1]'(by omega)))

/-- Semantic unfolding of `IsTreePath`. -/
theorem isTreePath_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {r0 : Fin n}
    {dep : Vector ℕ n} {steps : ℕ} {cur : Fin n} {P : List (Fin n)} :
    IsTreePath G S r0 dep steps cur P ↔
      ∃ hlen : steps < P.length,
        (∀ (j : ℕ) (hj : j ≤ steps), P[j]'(by omega) ∈ S ∧ dep[P[j]'(by omega)] = j) ∧
        P[0]'(by omega) = r0 ∧
        P[steps]'hlen = cur ∧
        (∀ (j : ℕ) (hj : j < steps), G.Adj (P[j]'(by omega)) (P[j + 1]'(by omega))) :=
  Iff.rfl

/-- Exact length of the path returned by `extractPathLoop`. -/
theorem extractPathLoop_length {n : ℕ} (par : Vector (Fin n) n) :
    ∀ (steps : ℕ) (cur : Fin n) (acc : List (Fin n)),
      (extractPathLoop par steps cur acc).ret.length = steps + acc.length := by
  intro steps
  induction steps with
  | zero => intro cur acc; simp [extractPathLoop]
  | succ steps ih =>
    intro cur acc
    have hr : (extractPathLoop par (steps + 1) cur acc).ret =
        (extractPathLoop par steps par[cur] (par[cur] :: acc)).ret := by
      simp [extractPathLoop]
    rw [hr, ih, List.length_cons]
    omega

/-- Specification of `extractPathLoop`: climbs `steps = dep[cur]` parent pointers to recover the
unique tree path from `r0` to `cur` in `2 * steps` ticks. -/
theorem extractPathLoop_spec {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n)) (r0 : Fin n)
    (dep : Vector ℕ n) (par : Vector (Fin n) n)
    (htree : ∀ w ∈ S,
      (w = r0 ∧ dep[w] = 0 ∧ par[w] = r0) ∨
      (w ≠ r0 ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1)) :
    ∀ (steps : ℕ) (cur : Fin n) (acc : List (Fin n)),
      cur ∈ S → dep[cur] = steps →
      IsTreePath G S r0 dep steps cur (extractPathLoop par steps cur (cur :: acc)).ret ∧
      (extractPathLoop par steps cur (cur :: acc)).time ≤ 2 * steps := by
  intro steps
  induction steps with
  | zero =>
    intro cur acc hcur hd0
    have hr0 : cur = r0 := by
      rcases htree cur hcur with ⟨h, _, _⟩ | ⟨_, _, _, hd⟩
      · exact h
      · omega
    dsimp only [extractPathLoop, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨⟨by simp, fun j hj => ?_, by simp [hr0], by simp, fun j hj => by omega⟩, Nat.zero_le _⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact ⟨hcur, hd0⟩
  | succ steps ih =>
    intro cur acc hcur hds
    have hpar_info : par[cur] ∈ S ∧ G.Adj par[cur] cur ∧ dep[par[cur]] = steps := by
      rcases htree cur hcur with ⟨_, hd0, _⟩ | ⟨_, hpS, hadj, hd⟩
      · omega
      · exact ⟨hpS, hadj, by omega⟩
    have hret : (extractPathLoop par (steps + 1) cur (cur :: acc)).ret =
        (extractPathLoop par steps par[cur] (par[cur] :: cur :: acc)).ret := by
      simp [extractPathLoop]
    have ht : (extractPathLoop par (steps + 1) cur (cur :: acc)).time =
        2 + (extractPathLoop par steps par[cur] (par[cur] :: cur :: acc)).time := by
      simp only [extractPathLoop, TimeM.time_bind, TimeM.time_tick, vget_bind]; omega
    obtain ⟨⟨_, imem, i0, ilast, iadj⟩, itime⟩ :=
      ih par[cur] (cur :: acc) hpar_info.1 hpar_info.2.2
    have hdrop : ∀ (k : ℕ) (x : Fin n) (a : List (Fin n)),
        (extractPathLoop par k x a).ret.drop k = a := by
      intro k
      induction k with
      | zero => intro x a; simp [extractPathLoop]
      | succ k ihk =>
        intro x a
        have hr : (extractPathLoop par (k + 1) x a).ret =
            (extractPathLoop par k par[x] (par[x] :: a)).ret := by simp [extractPathLoop]
        rw [hr]
        have h1 := ihk par[x] (par[x] :: a)
        rw [← List.drop_drop, h1]
        rfl
    have hlen' : steps + 1 <
        (extractPathLoop par steps par[cur] (par[cur] :: cur :: acc)).ret.length := by
      rw [extractPathLoop_length, List.length_cons, List.length_cons]; omega
    have hlast_eq :
        (extractPathLoop par steps par[cur] (par[cur] :: cur :: acc)).ret[steps + 1]'hlen' =
          cur := by
      have hd := hdrop steps par[cur] (par[cur] :: cur :: acc)
      have hopt :
          (extractPathLoop par steps par[cur] (par[cur] :: cur :: acc)).ret[steps + 1]? =
            some cur := by
        rw [← List.getElem?_drop, hd]; rfl
      rw [List.getElem?_eq_getElem hlen'] at hopt
      exact Option.some.inj hopt
    rw [hret, ht]
    refine ⟨⟨hlen', fun j hj => ?_, i0, hlast_eq, fun j hj => ?_⟩, by omega⟩
    · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact imem j (Nat.le_of_lt_succ hlt)
      · exact ⟨by rw [hlast_eq]; exact hcur, (vec_get_congr dep hlast_eq).trans hds⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact iadj j hlt
      · rw [ilast, hlast_eq]; exact hpar_info.2.1

/-- Specification of `initPathIdx`: sets `pidx[P[j]] = some j` for all `j < P.length`, preserves
all vertices outside `P`, and runs in `≤ 2 * P.length + 1` ticks. -/
theorem initPathIdx_spec {n : ℕ} (pidx : Vector (Option ℕ) n) (P : List (Fin n)) (hnd : P.Nodup) :
    let res := (initPathIdx pidx P).ret
    (∀ v : Fin n, v ∉ P → res[v] = pidx[v]) ∧
    (∀ (j : ℕ) (hj : j < P.length), res[P[j]] = some j) ∧
    (initPathIdx pidx P).time ≤ 2 * P.length + 1 := by
  have hfold : ∀ (L : List (Fin n × ℕ)) (vec : Vector (Option ℕ) n),
      (L.map Prod.fst).Nodup →
      let r := (listFoldM L vec fun v pair => vset v pair.1 (some pair.2)).ret
      (∀ v : Fin n, v ∉ L.map Prod.fst → r[v] = vec[v]) ∧
      (∀ p ∈ L, r[p.1] = some p.2) := by
    intro L
    induction L with
    | nil =>
      intro vec _
      exact ⟨fun _ _ => rfl, fun _ hp => by cases hp⟩
    | cons x xs ih =>
      intro vec hndL
      have hnd' : (x.1 :: xs.map Prod.fst).Nodup := hndL
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd'
      have hcons : (listFoldM (x :: xs) vec fun v pair => vset v pair.1 (some pair.2)).ret =
          (listFoldM xs (vec.set x.1 (some x.2))
            fun v pair => vset v pair.1 (some pair.2)).ret := by
        simp
      dsimp only
      rw [hcons]
      obtain ⟨i1, i2⟩ := ih (vec.set x.1 (some x.2)) hxs_nd
      refine ⟨fun v hv => ?_, fun p hp => ?_⟩
      · have hv_ne : v ≠ x.1 := fun h => hv (by simp [h])
        have hv_xs : v ∉ xs.map Prod.fst := fun h => hv (by simp [h])
        rw [i1 v hv_xs, vec_get_set_ne _ hv_ne]
      · rcases List.mem_cons.mp hp with rfl | hpx
        · rw [i1 p.1 hx_not, vec_get_set_eq]
        · exact i2 p hpx
  have hmap : P.zipIdx.map Prod.fst = P := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  have hnd_z : (P.zipIdx.map Prod.fst).Nodup := by rw [hmap]; exact hnd
  obtain ⟨h1, h2⟩ := hfold P.zipIdx pidx hnd_z
  have ht : (initPathIdx pidx P).time ≤ 2 * P.length + 1 := by
    unfold initPathIdx
    have hle := listFoldM_time_le P.zipIdx pidx (fun vec pair => vset vec pair.1 (some pair.2)) 1
      (fun _ _ _ => le_rfl)
    simp only [List.length_zipIdx] at hle
    omega
  refine ⟨fun v hv => h1 v (by rw [hmap]; exact hv), fun j hj => ?_, ht⟩
  have hmem : (P[j], j) ∈ P.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hj], by simp⟩
  exact h2 (P[j], j) hmem

/-- Unfinished vertices in component `S` during `propagateIdxLoop`. -/
def propRemSet {n : ℕ} (S : Finset (Fin n)) (pidx : Vector (Option ℕ) n) (stk : List (Fin n)) :
    Finset (Fin n) :=
  S.filter (fun w => (pidx[w]).isNone = true ∨ w ∈ stk)

/-- Potential for `propagateIdxLoop`. -/
def propIdxPot {n : ℕ} (adj : Vector (List (Fin n)) n) (S : Finset (Fin n))
    (pidx : Vector (Option ℕ) n) (stk : List (Fin n)) : ℕ :=
  ∑ v ∈ propRemSet S pidx stk, (4 * (adj[v]).length + 4)

/-- Membership characterization for `propRemSet`. -/
theorem mem_propRemSet {n : ℕ} {S : Finset (Fin n)} {pidx : Vector (Option ℕ) n}
    {stk : List (Fin n)} {w : Fin n} :
    w ∈ propRemSet S pidx stk ↔ w ∈ S ∧ ((pidx[w]).isNone = true ∨ w ∈ stk) := by
  simp [propRemSet]

/-- Bound on `propIdxPot` in terms of component vertex degrees. -/
theorem propIdxPot_le {n : ℕ} (adj : Vector (List (Fin n)) n) (S : Finset (Fin n))
    (pidx : Vector (Option ℕ) n) (stk : List (Fin n)) :
    propIdxPot adj S pidx stk ≤ ∑ v ∈ S, (4 * (adj[v]).length + 4) :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)

private theorem propIdxNbr_time_le {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (iu : Option ℕ)
    (st : Vector (Option ℕ) n × List (Fin n)) (w : Fin n) :
    (propIdxNbr compId k iu st w).time ≤ 3 := by
  simp only [propIdxNbr, vget_bind, vset_bind]
  split_ifs <;> simp

private theorem propIdxNbr_ret {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (iu : Option ℕ)
    (st : Vector (Option ℕ) n × List (Fin n)) (w : Fin n) :
    (propIdxNbr compId k iu st w).ret =
      if compId[w] == k then
        if (st.1[w]).isNone then (st.1.set w iu, w :: st.2) else st
      else st := by
  simp only [propIdxNbr, vget_bind, vset_bind]
  split_ifs <;> simp

private theorem propagateIdxStep_fold_spec {n : ℕ} {G : SimpleGraph (Fin n)} (compId : Vector ℕ n)
    (k : ℕ) (S : Finset (Fin n)) (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (R : Fin n → ℕ → Prop) (pidx0 : Vector (Option ℕ) n)
    (hR_step : ∀ u w j, u ∈ S → w ∈ S → G.Adj u w → pidx0[w] = none → R u j → R w j)
    (u : Fin n) (huS : u ∈ S) (ju : ℕ) (hRu : R u ju) :
    ∀ (L : List (Fin n)) (p : Vector (Option ℕ) n) (stk : List (Fin n)),
      (∀ w ∈ L, G.Adj u w) →
      (∀ w : Fin n, w ∉ S → p[w] = pidx0[w]) →
      (∀ w : Fin n, ∀ j, pidx0[w] = some j → p[w] = some j) →
      stk.Nodup →
      (∀ w ∈ stk, w ∈ S ∧ (p[w]).isSome = true) →
      (∀ w ∈ S, ∀ j, p[w] = some j → R w j) →
      let r := (listFoldM L (p, stk) (propIdxNbr compId k (some ju))).ret
      (∀ w : Fin n, w ∉ S → r.1[w] = pidx0[w]) ∧
      (∀ w : Fin n, ∀ j, p[w] = some j → r.1[w] = some j) ∧
      (∀ w ∈ S, (r.1[w]).isSome = true ↔ (p[w]).isSome = true ∨ w ∈ L) ∧
      (∀ w : Fin n, w ∈ r.2 ↔ w ∈ stk ∨ (w ∈ S ∧ w ∈ L ∧ (p[w]).isNone = true)) ∧
      r.2.Nodup ∧
      (∀ w ∈ r.2, w ∈ S ∧ (r.1[w]).isSome = true) ∧
      (∀ w ∈ S, ∀ j, r.1[w] = some j → R w j) := by
  intro L
  induction L with
  | nil =>
    intro p stk _ hout _ hnd hstk hR
    dsimp only; rw [listFoldM_nil_ret]
    exact ⟨hout, fun _ _ h => h, fun _ _ => by simp, fun _ => by simp, hnd, hstk, hR⟩
  | cons z zs ih =>
    intro p stk hL hout hmon hnd hstk hR
    have huz : G.Adj u z := hL z List.mem_cons_self
    have hzs : ∀ w ∈ zs, G.Adj u w := fun w hw => hL w (List.mem_cons_of_mem z hw)
    have hcons : (listFoldM (z :: zs) (p, stk) (propIdxNbr compId k (some ju))).ret =
        (listFoldM zs (propIdxNbr compId k (some ju) (p, stk) z).ret
          (propIdxNbr compId k (some ju))).ret := by
      simp
    dsimp only
    rw [hcons, propIdxNbr_ret]
    by_cases hzS : z ∈ S
    · have hcz : (compId[z] == k) = true := beq_iff_eq.mpr ((hcid z).mpr hzS)
      simp only [hcz, ↓reduceIte]
      cases hpz : p[z] with
      | some jz =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih p stk hzs hout hmon hnd hstk hR
        refine ⟨i1, i2, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
        · rw [i3 w hwS, List.mem_cons]
          constructor
          · exact fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h'))
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl (by simp [hpz])
            · exact Or.inr h
        · rw [i4 w, List.mem_cons]
          constructor
          · exact fun h => h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, Or.inr h2, h3⟩)
          · rintro (h | ⟨h1, rfl | h2, h3⟩)
            · exact Or.inl h
            · simp [hpz] at h3
            · exact Or.inr ⟨h1, h2, h3⟩
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        let p1 := p.set z (some ju)
        have hz_not_stk : z ∉ stk := fun h => by
          have := (hstk z h).2; simp [hpz] at this
        have hpz0 : pidx0[z] = none := by
          cases h0 : pidx0[z] with
          | none => rfl
          | some j0 => have := hmon z j0 h0; rw [hpz] at this; cases this
        have hmon01 : ∀ w : Fin n, ∀ j, p[w] = some j → p1[w] = some j := fun w j hw => by
          have hne : w ≠ z := fun h => by subst h; rw [hpz] at hw; cases hw
          rw [vec_get_set_ne _ hne]; exact hw
        have hout1 : ∀ w : Fin n, w ∉ S → p1[w] = pidx0[w] := fun w hw => by
          have hne : w ≠ z := fun h => hw (h ▸ hzS)
          rw [vec_get_set_ne _ hne]; exact hout w hw
        have hmon1 : ∀ w : Fin n, ∀ j, pidx0[w] = some j → p1[w] = some j := fun w j hw =>
          hmon01 w j (hmon w j hw)
        have hstk1 : ∀ w ∈ z :: stk, w ∈ S ∧ (p1[w]).isSome = true := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hzS, by simp [p1]⟩
          · obtain ⟨hwS, hws⟩ := hstk w hw'
            rcases Option.isSome_iff_exists.mp hws with ⟨j, hj⟩
            exact ⟨hwS, by rw [hmon01 w j hj]; rfl⟩
        have hR1 : ∀ w ∈ S, ∀ j, p1[w] = some j → R w j := fun w hwS j hwj => by
          by_cases hwz : w = z
          · subst hwz
            have hjeq : some ju = some j := (vec_get_set_eq p w (some ju)).symm.trans hwj
            cases hjeq
            exact hR_step u w ju huS hzS huz hpz0 hRu
          · rw [vec_get_set_ne _ hwz] at hwj
            exact hR w hwS j hwj
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ :=
          ih p1 (z :: stk) hzs hout1 hmon1 (List.nodup_cons.mpr ⟨hz_not_stk, hnd⟩) hstk1 hR1
        refine ⟨i1, fun w j hw => i2 w j (hmon01 w j hw), fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
        · rw [i3 w hwS, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz; simp [p1]
          · rw [vec_get_set_ne _ hwz]; simp [hwz]
        · rw [i4 w, List.mem_cons, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz; simp [p1, hzS, hpz]
          · rw [vec_get_set_ne _ hwz]; simp [hwz]
    · have hcz : (compId[z] == k) = false := beq_false_of_ne fun h => hzS ((hcid z).mp h)
      simp only [hcz, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih p stk hzs hout hmon hnd hstk hR
      refine ⟨i1, i2, fun w hwS => ?_, fun w => ?_, i5, i6, i7⟩
      · rw [i3 w hwS, List.mem_cons]
        have hwz : w ≠ z := fun h => hzS (h ▸ hwS)
        simp [hwz]
      · rw [i4 w, List.mem_cons]
        constructor
        · exact fun h => h.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, Or.inr h2, h3⟩)
        · rintro (h | ⟨h1, rfl | h2, h3⟩)
          · exact Or.inl h
          · exact absurd h1 hzS
          · exact Or.inr ⟨h1, h2, h3⟩

/-- Full specification of `propagateIdxLoop`: propagates initial `pidx0` indices throughout every
vertex of `S` reachable from the initial stack, preserves any step-closed invariant `R`, leaves
vertices outside `S` untouched, and runs in amortized `propIdxPot` ticks. -/
theorem propagateIdxLoop_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (compId : Vector ℕ n) (k : ℕ) (S : Finset (Fin n))
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (R : Fin n → ℕ → Prop) (pidx0 : Vector (Option ℕ) n)
    (hR_step : ∀ u w j, u ∈ S → w ∈ S → G.Adj u w → pidx0[w] = none → R u j → R w j) :
    ∀ (fuel : ℕ) (p : Vector (Option ℕ) n) (stk : List (Fin n)),
      (propRemSet S p stk).card ≤ fuel →
      (∀ w : Fin n, w ∉ S → p[w] = pidx0[w]) →
      (∀ w : Fin n, ∀ j, pidx0[w] = some j → p[w] = some j) →
      stk.Nodup →
      (∀ w ∈ stk, w ∈ S ∧ (p[w]).isSome = true) →
      (∀ w ∈ S, ∀ j, p[w] = some j → R w j) →
      (∀ x ∈ S, (p[x]).isSome = true → x ∉ stk → ∀ y ∈ S, G.Adj x y → (p[y]).isSome = true) →
      let res := (propagateIdxLoop A.adj compId k fuel p stk).ret
      (∀ w : Fin n, w ∉ S → res[w] = pidx0[w]) ∧
      (∀ w : Fin n, ∀ j, p[w] = some j → res[w] = some j) ∧
      (∀ w ∈ S, ∀ j, res[w] = some j → R w j) ∧
      (∀ x ∈ S, (res[x]).isSome = true → ∀ y ∈ S, G.Adj x y → (res[y]).isSome = true) ∧
      (propagateIdxLoop A.adj compId k fuel p stk).time ≤ propIdxPot A.adj S p stk := by
  intro fuel
  induction fuel with
  | zero =>
    intro p stk hfuel hout _ _ hstk hR hfront
    have hemp : propRemSet S p stk = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    have hstk_nil : stk = [] := by
      cases stk with
      | nil => rfl
      | cons u rest =>
        have hmem : u ∈ propRemSet S p (u :: rest) :=
          mem_propRemSet.mpr ⟨(hstk u List.mem_cons_self).1, Or.inr List.mem_cons_self⟩
        rw [hemp] at hmem; cases hmem
    subst hstk_nil
    dsimp only [propagateIdxLoop, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hout, fun _ _ h => h, hR,
      fun x hxS hxs y hyS hxy => hfront x hxS hxs (by simp) y hyS hxy, Nat.zero_le _⟩
  | succ fuel ih =>
    intro p stk hfuel hout hmon hnd hstk hR hfront
    cases stk with
    | nil =>
      dsimp only [propagateIdxLoop, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨hout, fun _ _ h => h, hR,
        fun x hxS hxs y hyS hxy => hfront x hxS hxs (by simp) y hyS hxy, Nat.zero_le _⟩
    | cons u rest =>
      obtain ⟨hu_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨huS, hu_some⟩ := hstk u List.mem_cons_self
      obtain ⟨ju, hju⟩ := Option.isSome_iff_exists.mp hu_some
      have hRu : R u ju := hR u huS ju hju
      have hrest_S : ∀ w ∈ rest, w ∈ S ∧ (p[w]).isSome = true := fun w hw =>
        hstk w (List.mem_cons_of_mem u hw)
      have hstep_ret : (propagateIdxStep A.adj compId k p u rest).ret =
          (listFoldM A.adj[u] (p, rest) (propIdxNbr compId k (some ju))).ret := by
        simp [propagateIdxStep, hju]
      have hstep_t : (propagateIdxStep A.adj compId k p u rest).time ≤
          4 * (A.adj[u]).length + 3 := by
        unfold propagateIdxStep
        rw [TimeM.time_bind, TimeM.time_bind]
        have t1 : (vget p u).time = 1 := rfl
        have t2 : (vget A.adj u).time = 1 := rfl
        have t3 := listFoldM_time_le A.adj[u] (p, rest) (propIdxNbr compId k p[u]) 3
          (fun b a _ => propIdxNbr_time_le compId k p[u] b a)
        change (vget p u).time + ((vget A.adj u).time +
          (listFoldM A.adj[u] (p, rest) (propIdxNbr compId k p[u])).time) ≤ _
        omega
      obtain ⟨hs1, hs2, hs3_raw, hs4_raw, hs5, hs6, hs7⟩ :=
        propagateIdxStep_fold_spec compId k S hcid R pidx0 hR_step u huS ju hRu
          A.adj[u] p rest (fun w hw => (A.mem_iff u w).mp hw) hout hmon hrest_nd hrest_S hR
      set stepRes := (listFoldM A.adj[u] (p, rest) (propIdxNbr compId k (some ju))).ret
      have hs3 : ∀ w ∈ S, (stepRes.1[w]).isSome = true ↔ (p[w]).isSome = true ∨ G.Adj u w :=
        fun w hwS => by rw [hs3_raw w hwS, A.mem_iff]
      have hs4 : ∀ w : Fin n,
          w ∈ stepRes.2 ↔ w ∈ rest ∨ (w ∈ S ∧ G.Adj u w ∧ (p[w]).isNone = true) :=
        fun w => by rw [hs4_raw w, A.mem_iff]
      have hs_mon : ∀ w : Fin n, ∀ j, pidx0[w] = some j → stepRes.1[w] = some j := fun w j h0 =>
        hs2 w j (hmon w j h0)
      have hs8 : ∀ x ∈ S, (stepRes.1[x]).isSome = true → x ∉ stepRes.2 →
          ∀ y ∈ S, G.Adj x y → (stepRes.1[y]).isSome = true := by
        intro x hxS hxs hx_not y hyS hxy
        by_cases hxu : x = u
        · subst hxu; exact (hs3 y hyS).mpr (Or.inr hxy)
        · have hxs0 : (p[x]).isSome = true := by
            cases h0 : p[x] with
            | some _ => rfl
            | none =>
              rcases (hs3 x hxS).mp hxs with h | h
              · simp [h0] at h
              · exact absurd ((hs4 x).mpr (Or.inr ⟨hxS, h, by simp [h0]⟩)) hx_not
          have hx_not_ur : x ∉ u :: rest := by
            rw [List.mem_cons]
            rintro (rfl | hx_r)
            · exact hxu rfl
            · exact hx_not ((hs4 x).mpr (Or.inl hx_r))
          obtain ⟨jy, hjy⟩ := Option.isSome_iff_exists.mp (hfront x hxS hxs0 hx_not_ur y hyS hxy)
          rw [hs2 y jy hjy]; rfl
      have hrem_eq : propRemSet S stepRes.1 stepRes.2 =
          (propRemSet S p (u :: rest)).erase u := by
        ext w
        simp only [propRemSet, Finset.mem_erase, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hwS, hwn | hws⟩
          · have hwn0 : (p[w]).isNone = true := by
              cases h0 : p[w] with
              | none => rfl
              | some j0 => rw [hs2 w j0 h0] at hwn; simp at hwn
            have hne : w ≠ u := fun h => by subst h; simp [hju] at hwn0
            exact ⟨hne, hwS, Or.inl hwn0⟩
          · rcases (hs4 w).mp hws with hwr | ⟨_, _, hwn0⟩
            · exact ⟨fun h => hu_not_rest (h ▸ hwr), hwS, Or.inr (Or.inr hwr)⟩
            · exact ⟨(fun h => by subst h; simp [hju] at hwn0), hwS, Or.inl hwn0⟩
        · rintro ⟨hwu, hwS, hwn0 | rfl | hwr⟩
          · cases h1 : stepRes.1[w] with
            | none => exact ⟨hwS, Or.inl rfl⟩
            | some j1 =>
              have h1s : (stepRes.1[w]).isSome = true := by simp [h1]
              rcases (hs3 w hwS).mp h1s with ht | hadj
              · simp [Option.isNone_iff_eq_none.mp hwn0] at ht
              · exact ⟨hwS, Or.inr ((hs4 w).mpr (Or.inr ⟨hwS, hadj, hwn0⟩))⟩
          · exact absurd rfl hwu
          · exact ⟨hwS, Or.inr ((hs4 w).mpr (Or.inl hwr))⟩
      have hu_in_rem : u ∈ propRemSet S p (u :: rest) :=
        mem_propRemSet.mpr ⟨huS, Or.inr List.mem_cons_self⟩
      have hcard_drop : (propRemSet S stepRes.1 stepRes.2).card + 1 =
          (propRemSet S p (u :: rest)).card := by
        rw [hrem_eq, Finset.card_erase_add_one hu_in_rem]
      have hpot_drop : propIdxPot A.adj S stepRes.1 stepRes.2 + (4 * (A.adj[u]).length + 4) =
          propIdxPot A.adj S p (u :: rest) := by
        unfold propIdxPot
        rw [hrem_eq, Finset.sum_erase_add _ _ hu_in_rem]
      obtain ⟨i1, i2, i3, i4, itime⟩ :=
        ih stepRes.1 stepRes.2 (by omega) hs1 hs_mon hs5 hs6 hs7 hs8
      have hret_eq : (propagateIdxLoop A.adj compId k (fuel + 1) p (u :: rest)).ret =
          (propagateIdxLoop A.adj compId k fuel stepRes.1 stepRes.2).ret := by
        simp [propagateIdxLoop, stepRes, hstep_ret]
      have htime_eq : (propagateIdxLoop A.adj compId k (fuel + 1) p (u :: rest)).time =
          1 + (propagateIdxStep A.adj compId k p u rest).time +
            (propagateIdxLoop A.adj compId k fuel stepRes.1 stepRes.2).time := by
        simp only [propagateIdxLoop, TimeM.time_bind, TimeM.time_tick, stepRes, hstep_ret]; omega
      dsimp only
      rw [hret_eq, htime_eq]
      exact ⟨i1, fun w j hw => i2 w j (hs2 w j hw), i3, i4, by omega⟩

end PrimitiveSpecs

end Papers.arxiv_2202_13727
