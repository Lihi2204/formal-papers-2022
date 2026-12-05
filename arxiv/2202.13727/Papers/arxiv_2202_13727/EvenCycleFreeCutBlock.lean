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

public import Papers.arxiv_2202_13727.EvenCycleFreeCutCore
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Block Bounds, Coloring Primitives, and Step-Function Theory for Lemma 4

This module provides the remaining linear-time per-block coloring and bound-scanning primitives
for **Lemma 4** (`lem4`, Section 4 of `arXiv:2202.13727`), together with the exact step-function
characterization of constrained `(m_block - 1)`-cuts on an IOC tree block attached to its root `r`
by two edges `s(u₁, r), s(u₂, r)`.

## Main definitions

* `BlockBounds`, `scanBlockBounds`, `colorBlockVerts`, `checkLastTree`, `writeLastTree`.
* `blockEdges`, `uncutBlockEdges`, `pathEdgeSet`.

## Main results

* `scanBlockBounds_spec`, `colorBlockVerts_spec`, `checkLastTree_spec`, `writeLastTree_spec`.
* `dep_adj_parity_ne`, `odd_dep_of_ioc_two_cross`, `pidx_eq_of_adj_not_on_path`.
* `step_coloring_uncut_le_one`, `step_coloring_agrees_fixed_true`,
  `step_coloring_agrees_fixed_false`, `optLt_of_uncut_le_one`.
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

private theorem list_get_congr {α : Type*} (L : List α) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

/-- Accumulator of the four projection-index bounds `(minT, maxT, minF, maxF)` on a block. -/
structure BlockBounds where
  /-- Minimum `idx(v)` among fixed vertices demanding relative parity `true`. -/
  minT : Option ℕ
  /-- Maximum `idx(v)` among fixed vertices demanding relative parity `true`. -/
  maxT : Option ℕ
  /-- Minimum `idx(v)` among fixed vertices demanding relative parity `false`. -/
  minF : Option ℕ
  /-- Maximum `idx(v)` among fixed vertices demanding relative parity `false`. -/
  maxF : Option ℕ

private def scanBoundsStep {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (b : BlockBounds) (v : Fin n) : TimeM ℕ BlockBounds := do
  let fv ← vget fixed v
  match fv with
  | none => pure b
  | some cv => do
    let dv ← vget dep v
    let iv ← vget pidx v
    let j := iv.getD 0
    if cv == (dv % 2 == 1) then
      pure { b with minT := minOpt b.minT (some j), maxT := maxOpt b.maxT (some j) }
    else
      pure { b with minF := minOpt b.minF (some j), maxF := maxOpt b.maxF (some j) }

/-- Scans `verts` in `O(|verts|)` ticks to compute `(minT, maxT, minF, maxF)`. -/
def scanBlockBounds {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (verts : List (Fin n)) : TimeM ℕ BlockBounds :=
  listFoldM verts ⟨none, none, none, none⟩ (scanBoundsStep dep pidx fixed)

/-- Colors all vertices of a block `rec` during the backward pass given `b = ans[rec.root]`. -/
def colorBlockVerts {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (ans : Vector Bool n) (rec : BlockRec n) : TimeM ℕ (Vector Bool n) := do
  let b ← vget ans rec.root
  let s := if b then rec.sTrue else rec.sFalse
  listFoldM rec.verts ans fun col v => do
    let dv ← vget dep v
    let iv ← vget pidx v
    let j := iv.getD 0
    let p := if j < s then b else !b
    let d := dv % 2 == 1
    let cv := if p then d else !d
    vset col v cv

/-- Checks whether the two proper 2-colorings `d` (`pos`) and `!d` (`neg`) of the final tree
component agree with `fixed` on `verts`. -/
def checkLastTree {n : ℕ} (dep : Vector ℕ n) (fixed : Vector (Option Bool) n)
    (verts : List (Fin n)) : TimeM ℕ (Bool × Bool) :=
  listFoldM verts (true, true) fun acc v => do
    let fv ← vget fixed v
    match fv with
    | none => pure acc
    | some cv => do
      let dv ← vget dep v
      let d := dv % 2 == 1
      pure (acc.1 && (cv == d), acc.2 && (cv == !d))

/-- Writes the chosen proper 2-coloring (`flip = false` for `d`, `flip = true` for `!d`) of the
final tree component into `ans`. -/
def writeLastTree {n : ℕ} (dep : Vector ℕ n) (ans : Vector Bool n) (flip : Bool)
    (verts : List (Fin n)) : TimeM ℕ (Vector Bool n) :=
  listFoldM verts ans fun col v => do
    let dv ← vget dep v
    let d := dv % 2 == 1
    vset col v (if flip then !d else d)

section BlockPrimitiveSpecs

private theorem scanBoundsStep_time_le {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (b : BlockBounds) (v : Fin n) :
    (scanBoundsStep dep pidx fixed b v).time ≤ 3 := by
  simp only [scanBoundsStep, vget_bind]
  cases fixed[v] with
  | none => simp
  | some cv => dsimp only; split_ifs <;> simp

private theorem scanBoundsStep_ret {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (b : BlockBounds) (v : Fin n) :
    (scanBoundsStep dep pidx fixed b v).ret =
      match fixed[v] with
      | none => b
      | some cv =>
        let j := (pidx[v]).getD 0
        if cv == (dep[v] % 2 == 1) then
          { b with minT := minOpt b.minT (some j), maxT := maxOpt b.maxT (some j) }
        else
          { b with minF := minOpt b.minF (some j), maxF := maxOpt b.maxF (some j) } := by
  simp only [scanBoundsStep, vget_bind]
  cases fixed[v] with
  | none => simp
  | some cv =>
    by_cases h : (cv == (dep[v] % 2 == 1)) = true
    · simp only [h, ↓reduceIte, TimeM.ret_pure]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]

/-- Specification of `scanBlockBounds`: computes exact `minT`/`maxT`/`minF`/`maxF` bounds over
fixed vertices in `verts` in `≤ 4 * verts.length + 1` ticks. -/
theorem scanBlockBounds_spec {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (verts : List (Fin n)) :
    let b := (scanBlockBounds dep pidx fixed verts).ret
    (∀ v ∈ verts, ∀ cv, fixed[v] = some cv →
      let j := (pidx[v]).getD 0
      let d := dep[v] % 2 == 1
      if (cv == d) = true then
        (∃ m, b.minT = some m ∧ m ≤ j) ∧ (∃ M, b.maxT = some M ∧ j ≤ M)
      else
        (∃ m, b.minF = some m ∧ m ≤ j) ∧ (∃ M, b.maxF = some M ∧ j ≤ M)) ∧
    (∀ m, b.minT = some m → ∃ v ∈ verts, ∃ cv, fixed[v] = some cv ∧
      (cv == (dep[v] % 2 == 1)) = true ∧ (pidx[v]).getD 0 = m) ∧
    (∀ M, b.maxT = some M → ∃ v ∈ verts, ∃ cv, fixed[v] = some cv ∧
      (cv == (dep[v] % 2 == 1)) = true ∧ (pidx[v]).getD 0 = M) ∧
    (∀ m, b.minF = some m → ∃ v ∈ verts, ∃ cv, fixed[v] = some cv ∧
      (cv == (dep[v] % 2 == 1)) = false ∧ (pidx[v]).getD 0 = m) ∧
    (∀ M, b.maxF = some M → ∃ v ∈ verts, ∃ cv, fixed[v] = some cv ∧
      (cv == (dep[v] % 2 == 1)) = false ∧ (pidx[v]).getD 0 = M) ∧
    (scanBlockBounds dep pidx fixed verts).time ≤ 4 * verts.length + 1 := by
  have hfold : ∀ (L : List (Fin n)) (b0 : BlockBounds),
      let b := (listFoldM L b0 (scanBoundsStep dep pidx fixed)).ret
      (∀ m0, b0.minT = some m0 → ∃ m, b.minT = some m ∧ m ≤ m0) ∧
      (∀ M0, b0.maxT = some M0 → ∃ M, b.maxT = some M ∧ M0 ≤ M) ∧
      (∀ m0, b0.minF = some m0 → ∃ m, b.minF = some m ∧ m ≤ m0) ∧
      (∀ M0, b0.maxF = some M0 → ∃ M, b.maxF = some M ∧ M0 ≤ M) ∧
      (∀ v ∈ L, ∀ cv, fixed[v] = some cv →
        let j := (pidx[v]).getD 0
        let d := dep[v] % 2 == 1
        if (cv == d) = true then
          (∃ m, b.minT = some m ∧ m ≤ j) ∧ (∃ M, b.maxT = some M ∧ j ≤ M)
        else
          (∃ m, b.minF = some m ∧ m ≤ j) ∧ (∃ M, b.maxF = some M ∧ j ≤ M)) ∧
      (∀ m, b.minT = some m → b0.minT = some m ∨ ∃ v ∈ L, ∃ cv, fixed[v] = some cv ∧
        (cv == (dep[v] % 2 == 1)) = true ∧ (pidx[v]).getD 0 = m) ∧
      (∀ M, b.maxT = some M → b0.maxT = some M ∨ ∃ v ∈ L, ∃ cv, fixed[v] = some cv ∧
        (cv == (dep[v] % 2 == 1)) = true ∧ (pidx[v]).getD 0 = M) ∧
      (∀ m, b.minF = some m → b0.minF = some m ∨ ∃ v ∈ L, ∃ cv, fixed[v] = some cv ∧
        (cv == (dep[v] % 2 == 1)) = false ∧ (pidx[v]).getD 0 = m) ∧
      (∀ M, b.maxF = some M → b0.maxF = some M ∨ ∃ v ∈ L, ∃ cv, fixed[v] = some cv ∧
        (cv == (dep[v] % 2 == 1)) = false ∧ (pidx[v]).getD 0 = M) := by
    intro L
    induction L with
    | nil =>
      intro b0
      dsimp only; rw [listFoldM_nil_ret]
      exact ⟨fun m0 h => ⟨m0, h, le_rfl⟩, fun M0 h => ⟨M0, h, le_rfl⟩,
        fun m0 h => ⟨m0, h, le_rfl⟩, fun M0 h => ⟨M0, h, le_rfl⟩,
        (fun _ h => by cases h), fun _ h => Or.inl h, fun _ h => Or.inl h,
        fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons u us ih =>
      intro b0
      have hcons : (listFoldM (u :: us) b0 (scanBoundsStep dep pidx fixed)).ret =
          (listFoldM us (scanBoundsStep dep pidx fixed b0 u).ret
            (scanBoundsStep dep pidx fixed)).ret := by simp
      dsimp only
      rw [hcons, scanBoundsStep_ret]
      cases hfu : fixed[u] with
      | none =>
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih b0
        refine ⟨h1, h2, h3, h4, fun v hv cv hfv => ?_,
          fun m hm => (h6 m hm).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩),
          fun M hM => (h7 M hM).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩),
          fun m hm => (h8 m hm).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩),
          fun M hM => (h9 M hM).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩)⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · rw [hfu] at hfv; cases hfv
        · exact h5 v hv' cv hfv
      | some cu =>
        by_cases hpar : (cu == (dep[u] % 2 == 1)) = true
        · simp only [hpar, ↓reduceIte]
          let ju := (pidx[u]).getD 0
          let b1 : BlockBounds :=
            { b0 with minT := minOpt b0.minT (some ju), maxT := maxOpt b0.maxT (some ju) }
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih b1
          refine ⟨fun m0 hm0 => ?_, fun M0 hM0 => ?_, h3, h4, fun v hv cv hfv => ?_,
            fun m hm => ?_, fun M hM => ?_,
            fun m hm => (h8 m hm).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩),
            fun M hM => (h9 M hM).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩)⟩
          · obtain ⟨d, hd, hdle⟩ := minOpt_le_left (b := some ju) hm0
            obtain ⟨m, hm, hmle⟩ := h1 d hd
            exact ⟨m, hm, hmle.trans hdle⟩
          · obtain ⟨d, hd, hdge⟩ := maxOpt_ge_left (b := some ju) hM0
            obtain ⟨M, hM, hMge⟩ := h2 d hd
            exact ⟨M, hM, hdge.trans hMge⟩
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [hfu] at hfv; cases hfv
              simp only [hpar, ↓reduceIte]
              obtain ⟨d1, hd1, hle1⟩ := minOpt_le_right (a := b0.minT) (rfl : some ju = some ju)
              obtain ⟨m, hm, hmle⟩ := h1 d1 hd1
              obtain ⟨d2, hd2, hge2⟩ := maxOpt_ge_right (a := b0.maxT) (rfl : some ju = some ju)
              obtain ⟨M, hM, hMge⟩ := h2 d2 hd2
              exact ⟨⟨m, hm, hmle.trans hle1⟩, ⟨M, hM, hge2.trans hMge⟩⟩
            · exact h5 v hv' cv hfv
          · rcases h6 m hm with hb1 | ⟨v, hv, r⟩
            · rcases (minOpt_eq_some_iff hb1).1 with hb0 | hju_eq
              · exact Or.inl hb0
              · cases hju_eq
                exact Or.inr ⟨u, List.mem_cons_self, cu, hfu, hpar, rfl⟩
            · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, r⟩
          · rcases h7 M hM with hb1 | ⟨v, hv, r⟩
            · rcases (maxOpt_eq_some_iff hb1).1 with hb0 | hju_eq
              · exact Or.inl hb0
              · cases hju_eq
                exact Or.inr ⟨u, List.mem_cons_self, cu, hfu, hpar, rfl⟩
            · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, r⟩
        · have hparF : (cu == (dep[u] % 2 == 1)) = false := Bool.eq_false_iff.mpr hpar
          simp only [hparF, Bool.false_eq_true, ↓reduceIte]
          let ju := (pidx[u]).getD 0
          let b1 : BlockBounds :=
            { b0 with minF := minOpt b0.minF (some ju), maxF := maxOpt b0.maxF (some ju) }
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih b1
          refine ⟨h1, h2, fun m0 hm0 => ?_, fun M0 hM0 => ?_, fun v hv cv hfv => ?_,
            fun m hm => (h6 m hm).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩),
            fun M hM => (h7 M hM).imp id (fun ⟨v, hv, r⟩ => ⟨v, List.mem_cons_of_mem u hv, r⟩),
            fun m hm => ?_, fun M hM => ?_⟩
          · obtain ⟨d, hd, hdle⟩ := minOpt_le_left (b := some ju) hm0
            obtain ⟨m, hm, hmle⟩ := h3 d hd
            exact ⟨m, hm, hmle.trans hdle⟩
          · obtain ⟨d, hd, hdge⟩ := maxOpt_ge_left (b := some ju) hM0
            obtain ⟨M, hM, hMge⟩ := h4 d hd
            exact ⟨M, hM, hdge.trans hMge⟩
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [hfu] at hfv; cases hfv
              simp only [hparF, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨d1, hd1, hle1⟩ := minOpt_le_right (a := b0.minF) (rfl : some ju = some ju)
              obtain ⟨m, hm, hmle⟩ := h3 d1 hd1
              obtain ⟨d2, hd2, hge2⟩ := maxOpt_ge_right (a := b0.maxF) (rfl : some ju = some ju)
              obtain ⟨M, hM, hMge⟩ := h4 d2 hd2
              exact ⟨⟨m, hm, hmle.trans hle1⟩, ⟨M, hM, hge2.trans hMge⟩⟩
            · exact h5 v hv' cv hfv
          · rcases h8 m hm with hb1 | ⟨v, hv, r⟩
            · rcases (minOpt_eq_some_iff hb1).1 with hb0 | hju_eq
              · exact Or.inl hb0
              · cases hju_eq
                exact Or.inr ⟨u, List.mem_cons_self, cu, hfu, hparF, rfl⟩
            · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, r⟩
          · rcases h9 M hM with hb1 | ⟨v, hv, r⟩
            · rcases (maxOpt_eq_some_iff hb1).1 with hb0 | hju_eq
              · exact Or.inl hb0
              · cases hju_eq
                exact Or.inr ⟨u, List.mem_cons_self, cu, hfu, hparF, rfl⟩
            · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, r⟩
  obtain ⟨_, _, _, _, h5, h6, h7, h8, h9⟩ := hfold verts ⟨none, none, none, none⟩
  have ht : (scanBlockBounds dep pidx fixed verts).time ≤ 4 * verts.length + 1 := by
    unfold scanBlockBounds
    have hle := listFoldM_time_le verts ⟨none, none, none, none⟩
      (scanBoundsStep dep pidx fixed) 3
      (fun b a _ => scanBoundsStep_time_le dep pidx fixed b a)
    omega
  exact ⟨h5,
    fun m hm => (h6 m hm).resolve_left (by simp),
    fun M hM => (h7 M hM).resolve_left (by simp),
    fun m hm => (h8 m hm).resolve_left (by simp),
    fun M hM => (h9 M hM).resolve_left (by simp), ht⟩

/-- Specification of `colorBlockVerts`: writes the step-function coloring for every `v ∈ rec.verts`,
preserves all vertices outside `rec.verts`, and runs in `≤ 4 * rec.verts.length + 2` ticks. -/
theorem colorBlockVerts_spec {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (ans : Vector Bool n) (rec : BlockRec n) :
    let b := ans[rec.root]
    let s := if b then rec.sTrue else rec.sFalse
    let res := (colorBlockVerts dep pidx ans rec).ret
    (∀ v : Fin n, v ∉ rec.verts → res[v] = ans[v]) ∧
    (∀ v ∈ rec.verts,
      let p := if (pidx[v]).getD 0 < s then b else !b
      let d := dep[v] % 2 == 1
      res[v] = if p then d else !d) ∧
    (colorBlockVerts dep pidx ans rec).time ≤ 4 * rec.verts.length + 2 := by
  let b := ans[rec.root]
  let s := if b then rec.sTrue else rec.sFalse
  let step : Vector Bool n → Fin n → TimeM ℕ (Vector Bool n) := fun col v => do
    let dv ← vget dep v
    let iv ← vget pidx v
    let j := iv.getD 0
    let p := if j < s then b else !b
    let d := dv % 2 == 1
    let cv := if p then d else !d
    vset col v cv
  have hfold : ∀ (L : List (Fin n)) (col : Vector Bool n),
      let r := (listFoldM L col step).ret
      (∀ v : Fin n, v ∉ L → r[v] = col[v]) ∧
      (∀ v ∈ L,
        let p := if (pidx[v]).getD 0 < s then b else !b
        let d := dep[v] % 2 == 1
        r[v] = if p then d else !d) := by
    intro L
    induction L with
    | nil =>
      intro col; exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
    | cons u us ih =>
      intro col
      have hcons : (listFoldM (u :: us) col step).ret =
          (listFoldM us (col.set u
            (if (if (pidx[u]).getD 0 < s then b else !b) then (dep[u] % 2 == 1)
             else !(dep[u] % 2 == 1))) step).ret := by
        simp [step]
      dsimp only
      rw [hcons]
      obtain ⟨i1, i2⟩ := ih _
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hne : v ≠ u := fun h => hv (h ▸ List.mem_cons_self)
        have hnot : v ∉ us := fun h => hv (List.mem_cons_of_mem u h)
        rw [i1 v hnot, vec_get_set_ne _ hne]
      · by_cases hv_us : v ∈ us
        · exact i2 v hv_us
        · rcases List.mem_cons.mp hv with rfl | h
          · rw [i1 v hv_us, vec_get_set_eq]
          · exact absurd h hv_us
  have hret : (colorBlockVerts dep pidx ans rec).ret = (listFoldM rec.verts ans step).ret := by
    simp [colorBlockVerts, step, b, s]
  have ht : (colorBlockVerts dep pidx ans rec).time ≤ 4 * rec.verts.length + 2 := by
    unfold colorBlockVerts
    rw [TimeM.time_bind]
    have t1 : (vget ans rec.root).time = 1 := rfl
    have t2 := listFoldM_time_le rec.verts ans step 3 (fun _ _ _ => by
      simp [step])
    change (vget ans rec.root).time + (listFoldM rec.verts ans step).time ≤ _
    omega
  obtain ⟨h1, h2⟩ := hfold rec.verts ans
  exact ⟨fun v hv => by rw [hret]; exact h1 v hv,
    fun v hv => by rw [hret]; exact h2 v hv, ht⟩

/-- Specification of `checkLastTree`: decides whether `d` and `!d` agree with `fixed` on `verts`
in `≤ 3 * verts.length + 1` ticks. -/
theorem checkLastTree_spec {n : ℕ} (dep : Vector ℕ n) (fixed : Vector (Option Bool) n)
    (verts : List (Fin n)) :
    let res := (checkLastTree dep fixed verts).ret
    (res.1 = true ↔ ∀ v ∈ verts, ∀ cv, fixed[v] = some cv → cv = (dep[v] % 2 == 1)) ∧
    (res.2 = true ↔ ∀ v ∈ verts, ∀ cv, fixed[v] = some cv → cv = !(dep[v] % 2 == 1)) ∧
    (checkLastTree dep fixed verts).time ≤ 3 * verts.length + 1 := by
  let step : Bool × Bool → Fin n → TimeM ℕ (Bool × Bool) := fun acc v => do
    let fv ← vget fixed v
    match fv with
    | none => pure acc
    | some cv => do
      let dv ← vget dep v
      let d := dv % 2 == 1
      pure (acc.1 && (cv == d), acc.2 && (cv == !d))
  have hfold : ∀ (L : List (Fin n)) (acc : Bool × Bool),
      let r := (listFoldM L acc step).ret
      (r.1 = true ↔
        acc.1 = true ∧ ∀ v ∈ L, ∀ cv, fixed[v] = some cv → cv = (dep[v] % 2 == 1)) ∧
      (r.2 = true ↔
        acc.2 = true ∧ ∀ v ∈ L, ∀ cv, fixed[v] = some cv → cv = !(dep[v] % 2 == 1)) := by
    intro L
    induction L with
    | nil =>
      intro acc
      simp
    | cons u us ih =>
      intro acc
      have hcons : (listFoldM (u :: us) acc step).ret =
          (listFoldM us (step acc u).ret step).ret := by simp
      dsimp only
      rw [hcons]
      have hst : (step acc u).ret = match fixed[u] with
          | none => acc
          | some cv =>
            (acc.1 && (cv == (dep[u] % 2 == 1)), acc.2 && (cv == !(dep[u] % 2 == 1))) := by
        simp only [step, vget_bind]
        cases fixed[u] <;> simp
      rw [hst]
      cases hfu : fixed[u] with
      | none =>
        obtain ⟨i1, i2⟩ := ih acc
        refine ⟨?_, ?_⟩
        · rw [i1]
          exact ⟨fun ⟨ha, h⟩ => ⟨ha, fun v hv cv hfv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · rw [hfu] at hfv; cases hfv
              · exact h v hv' cv hfv⟩,
            fun ⟨ha, h⟩ => ⟨ha, fun v hv => h v (List.mem_cons_of_mem u hv)⟩⟩
        · rw [i2]
          exact ⟨fun ⟨ha, h⟩ => ⟨ha, fun v hv cv hfv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · rw [hfu] at hfv; cases hfv
              · exact h v hv' cv hfv⟩,
            fun ⟨ha, h⟩ => ⟨ha, fun v hv => h v (List.mem_cons_of_mem u hv)⟩⟩
      | some cu =>
        obtain ⟨i1, i2⟩ := ih (acc.1 && (cu == (dep[u] % 2 == 1)),
          acc.2 && (cu == !(dep[u] % 2 == 1)))
        refine ⟨?_, ?_⟩
        · rw [i1, Bool.and_eq_true, beq_iff_eq]
          exact ⟨fun ⟨⟨ha, hcu⟩, h⟩ => ⟨ha, fun v hv cv hfv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · rw [hfu] at hfv; cases hfv; exact hcu
              · exact h v hv' cv hfv⟩,
            fun ⟨ha, h⟩ => ⟨⟨ha, h u List.mem_cons_self cu hfu⟩,
              fun v hv => h v (List.mem_cons_of_mem u hv)⟩⟩
        · rw [i2, Bool.and_eq_true, beq_iff_eq]
          exact ⟨fun ⟨⟨ha, hcu⟩, h⟩ => ⟨ha, fun v hv cv hfv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · rw [hfu] at hfv; cases hfv; exact hcu
              · exact h v hv' cv hfv⟩,
            fun ⟨ha, h⟩ => ⟨⟨ha, h u List.mem_cons_self cu hfu⟩,
              fun v hv => h v (List.mem_cons_of_mem u hv)⟩⟩
  obtain ⟨h1, h2⟩ := hfold verts (true, true)
  have ht : (checkLastTree dep fixed verts).time ≤ 3 * verts.length + 1 := by
    unfold checkLastTree
    have hle := listFoldM_time_le verts (true, true) step 2 (fun acc v _ => by
      simp only [step, vget_bind]
      cases fixed[v] <;> simp)
    change (listFoldM verts (true, true) step).time ≤ _
    omega
  exact ⟨by simpa [checkLastTree, step] using h1, by simpa [checkLastTree, step] using h2, ht⟩

/-- Specification of `writeLastTree`: writes `d` (if `flip = false`) or `!d` (if `flip = true`) on
`verts`, preserves all vertices outside `verts`, and runs in `≤ 3 * verts.length + 1` ticks. -/
theorem writeLastTree_spec {n : ℕ} (dep : Vector ℕ n) (ans : Vector Bool n) (flip : Bool)
    (verts : List (Fin n)) :
    let res := (writeLastTree dep ans flip verts).ret
    (∀ v : Fin n, v ∉ verts → res[v] = ans[v]) ∧
    (∀ v ∈ verts, res[v] = if flip then !(dep[v] % 2 == 1) else (dep[v] % 2 == 1)) ∧
    (writeLastTree dep ans flip verts).time ≤ 3 * verts.length + 1 := by
  let step : Vector Bool n → Fin n → TimeM ℕ (Vector Bool n) := fun col v => do
    let dv ← vget dep v
    let d := dv % 2 == 1
    vset col v (if flip then !d else d)
  have hfold : ∀ (L : List (Fin n)) (col : Vector Bool n),
      let r := (listFoldM L col step).ret
      (∀ v : Fin n, v ∉ L → r[v] = col[v]) ∧
      (∀ v ∈ L, r[v] = if flip then !(dep[v] % 2 == 1) else (dep[v] % 2 == 1)) := by
    intro L
    induction L with
    | nil => intro col; exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
    | cons u us ih =>
      intro col
      have hcons : (listFoldM (u :: us) col step).ret =
          (listFoldM us (col.set u
            (if flip then !(dep[u] % 2 == 1) else (dep[u] % 2 == 1))) step).ret := by
        simp [step]
      dsimp only
      rw [hcons]
      obtain ⟨i1, i2⟩ := ih _
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hne : v ≠ u := fun h => hv (h ▸ List.mem_cons_self)
        have hnot : v ∉ us := fun h => hv (List.mem_cons_of_mem u h)
        rw [i1 v hnot, vec_get_set_ne _ hne]
      · by_cases hv_us : v ∈ us
        · exact i2 v hv_us
        · rcases List.mem_cons.mp hv with rfl | h
          · rw [i1 v hv_us, vec_get_set_eq]
          · exact absurd h hv_us
  have ht : (writeLastTree dep ans flip verts).time ≤ 3 * verts.length + 1 := by
    unfold writeLastTree
    have hle := listFoldM_time_le verts ans step 2 (fun _ _ _ => by simp [step])
    change (listFoldM verts ans step).time ≤ _
    omega
  obtain ⟨h1, h2⟩ := hfold verts ans
  exact ⟨by simpa [writeLastTree, step] using h1, by simpa [writeLastTree, step] using h2, ht⟩

end BlockPrimitiveSpecs

section SingleBlockTheory

/-- Edges of `G` belonging to an IOC block `(S, r)`: all edges inside `S` plus all edges between
`S` and its root `r`. -/
def blockEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (r : Fin n) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e =>
    e.lift ⟨fun x y =>
        ((decide (x ∈ S) && decide (y ∈ S)) ||
         (decide (x ∈ S) && decide (y = r)) ||
         (decide (x = r) && decide (y ∈ S))),
      fun x y => by
        dsimp only
        cases decide (x ∈ S) <;> cases decide (y ∈ S) <;>
          cases decide (x = r) <;> cases decide (y = r) <;> rfl⟩ = true

/-- Edges of `blockEdges G S r` that are monochromatic under coloring `c`. -/
def uncutBlockEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (r : Fin n) (c : Fin n → Bool) : Finset (Sym2 (Fin n)) :=
  (blockEdges G S r).filter fun e =>
    e.lift ⟨fun x y => c x == c y, fun x y => by dsimp only; cases c x <;> cases c y <;> rfl⟩ = true

/-- Membership characterization for `blockEdges`. -/
theorem mem_blockEdges_mk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {r x y : Fin n} :
    s(x, y) ∈ blockEdges G S r ↔
      G.Adj x y ∧ ((x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ y = r) ∨ (x = r ∧ y ∈ S)) := by
  simp [blockEdges, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

/-- Membership characterization for `uncutBlockEdges`. -/
theorem mem_uncutBlockEdges_mk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {r x y : Fin n} {c : Fin n → Bool} :
    s(x, y) ∈ uncutBlockEdges G S r c ↔
      s(x, y) ∈ blockEdges G S r ∧ c x = c y := by
  simp [uncutBlockEdges]

/-- Set of undirected edges along the prefix `[P[0], ..., P[L]]` of `P`. -/
def pathEdgeSet {n : ℕ} (P : List (Fin n)) (L : ℕ) (hL : L < P.length) : Set (Sym2 (Fin n)) :=
  { e | ∃ (j : ℕ) (hj : j < L), e = s(P[j]'(by omega), P[j + 1]'(by omega)) }

/-- Membership characterization for `pathEdgeSet`. -/
theorem mem_pathEdgeSet {n : ℕ} {P : List (Fin n)} {L : ℕ} {hL : L < P.length} {e : Sym2 (Fin n)} :
    e ∈ pathEdgeSet P L hL ↔
      ∃ (j : ℕ) (hj : j < L), e = s(P[j]'(by omega), P[j + 1]'(by omega)) := Iff.rfl

/-- Builds a depth-monotone simple path in `G.induce S` from `r0` to `w` of length `dep[w]`. -/
theorem exists_treePath_to_root {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {r0 : Fin n} (hr0S : r0 ∈ S) {dep : Vector ℕ n} {par : Vector (Fin n) n}
    (htree : ∀ w ∈ S,
      (w = r0 ∧ dep[w] = 0 ∧ par[w] = r0) ∨
      (w ≠ r0 ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1)) :
    ∀ (d : ℕ) (w : Fin n) (hwS : w ∈ S), dep[w] = d →
      ∃ p : (G.induce (S : Set (Fin n))).Walk ⟨r0, hr0S⟩ ⟨w, hwS⟩,
        p.IsPath ∧ p.length = d ∧ ∀ z ∈ p.support, dep[z.1] ≤ d := by
  intro d
  induction d with
  | zero =>
    intro w hwS hd0
    have hwr : w = r0 := by
      rcases htree w hwS with ⟨h, _, _⟩ | ⟨_, _, _, hd⟩
      · exact h
      · omega
    subst hwr
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl,
      fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; dsimp only; omega⟩
  | succ d ih =>
    intro w hwS hds
    have hpar : par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[par[w]] = d := by
      rcases htree w hwS with ⟨_, hd0, _⟩ | ⟨_, hpS, hadj, hd⟩
      · omega
      · exact ⟨hpS, hadj, by omega⟩
    obtain ⟨p, hp_path, hp_len, hp_dep⟩ := ih par[w] hpar.1 hpar.2.2
    have hw_not : (⟨w, hwS⟩ : (S : Set (Fin n))) ∉ p.support := fun hmem => by
      have hle := hp_dep ⟨w, hwS⟩ hmem; dsimp only at hle; omega
    have hadj_ind : (G.induce (S : Set (Fin n))).Adj ⟨par[w], hpar.1⟩ ⟨w, hwS⟩ := hpar.2.1
    refine ⟨p.concat hadj_ind, hp_path.concat hw_not hadj_ind, by simp [hp_len], fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · have := hp_dep z hz; omega
    · dsimp only; omega

/-- In an acyclic induced subgraph `G[S]`, any edge `x ~ y` satisfies `|dep[x] - dep[y]| = 1`. -/
theorem dep_adj_eq_succ_or {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r0 : Fin n} (hr0S : r0 ∈ S) {dep : Vector ℕ n} {par : Vector (Fin n) n}
    (htree : ∀ w ∈ S,
      (w = r0 ∧ dep[w] = 0 ∧ par[w] = r0) ∨
      (w ≠ r0 ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1))
    {x y : Fin n} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : G.Adj x y) :
    dep[x] = dep[y] + 1 ∨ dep[y] = dep[x] + 1 := by
  classical
  obtain ⟨px, hpx_path, hpx_len, _⟩ := exists_treePath_to_root hr0S htree dep[x] x hxS rfl
  obtain ⟨py, hpy_path, hpy_len, _⟩ := exists_treePath_to_root hr0S htree dep[y] y hyS rfl
  have hxy_ind : (G.induce (S : Set (Fin n))).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
  by_cases hy_mem : (⟨y, hyS⟩ : (S : Set (Fin n))) ∈ px.support
  · left
    let px1 := px.takeUntil ⟨y, hyS⟩ hy_mem
    let px2 := px.dropUntil ⟨y, hyS⟩ hy_mem
    have hspec : px1.append px2 = px := SimpleGraph.Walk.take_spec px hy_mem
    have hpx1_path : px1.IsPath := hpx_path.takeUntil hy_mem
    have hpx2_path : px2.IsPath := hpx_path.dropUntil hy_mem
    have h1 : (⟨px1, hpx1_path⟩ : (G.induce (S : Set (Fin n))).Path _ _) = ⟨py, hpy_path⟩ :=
      (hacyc.subsingleton_path _ _).elim _ _
    have hxy_ne : (⟨y, hyS⟩ : (S : Set (Fin n))) ≠ ⟨x, hxS⟩ := fun h =>
      G.ne_of_adj hxy (Subtype.ext_iff.mp h).symm
    have hedge_path : (SimpleGraph.Walk.cons hxy_ind.symm SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hxy_ne])
    have h2 : (⟨px2, hpx2_path⟩ : (G.induce (S : Set (Fin n))).Path _ _) =
        ⟨SimpleGraph.Walk.cons hxy_ind.symm SimpleGraph.Walk.nil, hedge_path⟩ :=
      (hacyc.subsingleton_path _ _).elim _ _
    have hl1 : px1.length = dep[y] := by
      have := congrArg (fun p : (G.induce (S : Set (Fin n))).Path _ _ => p.1.length) h1
      simpa [hpy_len] using this
    have hl2 : px2.length = 1 := by
      have := congrArg (fun p : (G.induce (S : Set (Fin n))).Path _ _ => p.1.length) h2
      simpa using this
    have hlen : px1.length + px2.length = px.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    omega
  · right
    have hcat_path : (px.concat hxy_ind).IsPath := hpx_path.concat hy_mem hxy_ind
    have hEq : (⟨px.concat hxy_ind, hcat_path⟩ : (G.induce (S : Set (Fin n))).Path _ _) =
        ⟨py, hpy_path⟩ := (hacyc.subsingleton_path _ _).elim _ _
    have hl := congrArg (fun p : (G.induce (S : Set (Fin n))).Path _ _ => p.1.length) hEq
    simp only [SimpleGraph.Walk.length_concat, hpx_len, hpy_len] at hl
    omega

/-- Opposite depth parities across every edge of an acyclic component `G[S]`. -/
theorem dep_adj_parity_ne {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r0 : Fin n} (hr0S : r0 ∈ S) {dep : Vector ℕ n} {par : Vector (Fin n) n}
    (htree : ∀ w ∈ S,
      (w = r0 ∧ dep[w] = 0 ∧ par[w] = r0) ∨
      (w ≠ r0 ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1))
    {x y : Fin n} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : G.Adj x y) :
    (dep[x] % 2 == 1) ≠ (dep[y] % 2 == 1) := by
  intro heq
  have hiff : dep[x] % 2 = 1 ↔ dep[y] % 2 = 1 :=
    iff_of_eq (by simpa only [beq_iff_eq] using congrArg (· = true) heq)
  rcases dep_adj_eq_succ_or hacyc hr0S htree hxS hyS hxy with h | h <;> omega

private def liftWalkSub {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} :
    ∀ {a b : (T : Set (Fin n))} (w : (G.induce (T : Set (Fin n))).Walk a b)
      (hall : ∀ z ∈ w.support, z.1 ∈ S),
      (G.induce (S : Set (Fin n))).Walk
        ⟨a.1, hall a w.start_mem_support⟩ ⟨b.1, hall b w.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ a v _ h p, hall =>
    .cons (show (G.induce (S : Set (Fin n))).Adj
        ⟨a.1, hall a List.mem_cons_self⟩
        ⟨v.1, hall v (List.mem_cons_of_mem _ p.start_mem_support)⟩ from h)
      (liftWalkSub p (fun z hz => hall z (List.mem_cons_of_mem _ hz)))

private theorem liftWalkSub_length {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {a b : (T : Set (Fin n))} (w : (G.induce (T : Set (Fin n))).Walk a b)
    (hall : ∀ z ∈ w.support, z.1 ∈ S) :
    (liftWalkSub w hall).length = w.length := by
  induction w with
  | nil => rfl
  | cons h p ih => simp [liftWalkSub, ih]

private theorem liftWalkSub_support_map {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {a b : (T : Set (Fin n))} (w : (G.induce (T : Set (Fin n))).Walk a b)
    (hall : ∀ z ∈ w.support, z.1 ∈ S) :
    (liftWalkSub w hall).support.map Subtype.val = w.support.map Subtype.val := by
  induction w with
  | nil => rfl
  | cons h p ih => simp [liftWalkSub, ih]

private theorem liftWalkSub_edges_map {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {a b : (T : Set (Fin n))} (w : (G.induce (T : Set (Fin n))).Walk a b)
    (hall : ∀ z ∈ w.support, z.1 ∈ S) :
    (liftWalkSub w hall).edges.map (Sym2.map Subtype.val) =
      w.edges.map (Sym2.map Subtype.val) := by
  induction w with
  | nil => rfl
  | cons h p ih => simp [liftWalkSub, ih]

/-- For an acyclic component `S` attached to `r ∉ S` by only the two vertices `u₁, u₂ ∈ S`, if
`G[insert r S]` contains an odd cycle then `u₁ ≠ u₂` and `dep[u₂]` (the tree distance from `u₁`
to `u₂` in `G[S]`) is odd. -/
theorem odd_dep_of_ioc_two_cross {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r u₁ u₂ : Fin n} (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (honly : ∀ v ∈ S, G.Adj v r → v = u₁ ∨ v = u₂)
    (hodd : HasOddCycle (G.induce ((insert r S : Finset (Fin n)) : Set (Fin n))))
    {dep : Vector ℕ n} {par : Vector (Fin n) n}
    (htree : ∀ w ∈ S,
      (w = u₁ ∧ dep[w] = 0 ∧ par[w] = u₁) ∨
      (w ≠ u₁ ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1)) :
    u₁ ≠ u₂ ∧ Odd dep[u₂] := by
  classical
  let T : Finset (Fin n) := insert r S
  have hrT : r ∈ T := Finset.mem_insert_self r S
  obtain ⟨v₀, C, hC_cyc, hC_odd⟩ := hasOddCycle_iff.mp hodd
  have hr_mem : (⟨r, hrT⟩ : (T : Set (Fin n))) ∈ C.support := by
    by_contra hnot
    have hall : ∀ z ∈ C.support, z.1 ∈ S := fun z hz => by
      rcases Finset.mem_insert.mp z.2 with hzr | hzS
      · have hzr' : z = ⟨r, hrT⟩ := Subtype.ext hzr
        exact absurd (hzr' ▸ hz) hnot
      · exact hzS
    let C' := liftWalkSub C hall
    have hC'_ne : C' ≠ SimpleGraph.Walk.nil := fun h => by
      have hl := congrArg SimpleGraph.Walk.length h
      rw [liftWalkSub_length, SimpleGraph.Walk.length_nil] at hl
      have := hC_cyc.three_le_length
      omega
    have hC'_tail : C'.support.tail.Nodup := by
      have hmap : C'.support.tail.map Subtype.val = C.support.tail.map Subtype.val := by
        have := congrArg List.tail (liftWalkSub_support_map C hall)
        simpa [List.map_tail] using this
      have hnd : (C.support.tail.map Subtype.val).Nodup :=
        hC_cyc.support_nodup.map Subtype.val_injective
      rw [← hmap] at hnd
      exact List.Nodup.of_map Subtype.val hnd
    have hC'_trail : C'.IsTrail := by
      refine ⟨?_⟩
      have hmap : C'.edges.map (Sym2.map Subtype.val) = C.edges.map (Sym2.map Subtype.val) :=
        liftWalkSub_edges_map C hall
      have hnd : (C.edges.map (Sym2.map Subtype.val)).Nodup :=
        hC_cyc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      rw [← hmap] at hnd
      exact List.Nodup.of_map (Sym2.map Subtype.val) hnd
    have hC'_cyc : C'.IsCycle := ⟨⟨hC'_trail, hC'_ne⟩, hC'_tail⟩
    exact hacyc C' hC'_cyc
  let C' := C.rotate ⟨r, hrT⟩ hr_mem
  have hC'_cyc : C'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hr_mem).mpr hC_cyc
  have hC'_len_eq : C'.length = C.length := by
    rw [← C'.length_edges, ← C.length_edges]
    exact (SimpleGraph.Walk.rotate_edges C ⟨r, hrT⟩ hr_mem).perm.length_eq
  have hC'_odd : Odd C'.length := hC'_len_eq ▸ hC_odd
  have hC'_len3 : 3 ≤ C'.length := hC'_cyc.three_le_length
  cases hC'_eq : C' with
  | nil => simp [hC'_eq] at hC'_len3
  | cons h1 p1 =>
    rename_i a
    cases hp1_rev : p1.reverse with
    | nil =>
      have : p1.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hp1_rev; simpa using this
      simp [hC'_eq] at hC'_len3; omega
    | cons h2 p2 =>
      rename_i b
      let p : (G.induce (T : Set (Fin n))).Walk a b := p2.reverse
      have hp1_eq : p1 = p.concat h2.symm := by
        have := congrArg SimpleGraph.Walk.reverse hp1_rev
        simpa [p, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append] using this
      have hlen_eq : C'.length = p.length + 2 := by
        rw [hC'_eq, hp1_eq, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
      have hsupp_tail : C'.support.tail = p.support ++ [(⟨r, hrT⟩ : (T : Set (Fin n)))] := by
        rw [hC'_eq, hp1_eq, SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.support_concat]
      have hnd_tail : (p.support ++ [(⟨r, hrT⟩ : (T : Set (Fin n)))]).Nodup := by
        rw [← hsupp_tail]; exact hC'_cyc.support_nodup
      have hp_nd : p.support.Nodup := (List.nodup_append.mp hnd_tail).1
      have hr_not_p : (⟨r, hrT⟩ : (T : Set (Fin n))) ∉ p.support := fun hmem =>
        (List.nodup_append.mp hnd_tail).2.2 ⟨r, hrT⟩ hmem ⟨r, hrT⟩ List.mem_cons_self rfl
      have hall_p : ∀ z ∈ p.support, z.1 ∈ S := fun z hz => by
        rcases Finset.mem_insert.mp z.2 with hzr | hzS
        · have hzr' : z = ⟨r, hrT⟩ := Subtype.ext hzr
          exact absurd (hzr' ▸ hz) hr_not_p
        · exact hzS
      have haS : a.1 ∈ S := hall_p a p.start_mem_support
      have hbS : b.1 ∈ S := hall_p b p.end_mem_support
      have hab_ne : a.1 ≠ b.1 := fun h => by
        have hab : a = b := Subtype.ext h
        cases hab
        have hp_len0 : p.length = 0 := by
          cases hp_eq : p with
          | nil => rfl
          | cons _ q =>
            rw [hp_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
            exact absurd q.end_mem_support hp_nd.1
        omega
      have ha_adj : G.Adj a.1 r := h1.symm
      have hb_adj : G.Adj b.1 r := h2.symm
      have ha_or : a.1 = u₁ ∨ a.1 = u₂ := honly a.1 haS ha_adj
      have hb_or : b.1 = u₁ ∨ b.1 = u₂ := honly b.1 hbS hb_adj
      have hu_ne : u₁ ≠ u₂ := by
        rcases ha_or with ha1 | ha2 <;> rcases hb_or with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hab_ne
        · exact ha1 ▸ hb2 ▸ hab_ne
        · exact Ne.symm (ha2 ▸ hb1 ▸ hab_ne)
        · exact absurd (ha2.trans hb2.symm) hab_ne
      let pS := liftWalkSub p hall_p
      have hpS_nd : pS.support.Nodup := by
        have hmap : pS.support.map Subtype.val = p.support.map Subtype.val :=
          liftWalkSub_support_map p hall_p
        have hnd : (p.support.map Subtype.val).Nodup := hp_nd.map Subtype.val_injective
        rw [← hmap] at hnd
        exact List.Nodup.of_map Subtype.val hnd
      have hpS_path : pS.IsPath := SimpleGraph.Walk.IsPath.mk' hpS_nd
      obtain ⟨pu₂, hpu₂_path, hpu₂_len, _⟩ := exists_treePath_to_root hu₁S htree dep[u₂] u₂ hu₂S rfl
      have hplen_eq : pS.length = dep[u₂] := by
        rcases ha_or with ha1 | ha2 <;> rcases hb_or with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hab_ne
        · have heq_a : (⟨a.1, haS⟩ : (S : Set (Fin n))) = ⟨u₁, hu₁S⟩ := Subtype.ext ha1
          have heq_b : (⟨b.1, hbS⟩ : (S : Set (Fin n))) = ⟨u₂, hu₂S⟩ := Subtype.ext hb2
          let pS' := pS.copy heq_a heq_b
          have hpS'_path : pS'.IsPath := by simpa [pS'] using hpS_path
          have huniq : (⟨pS', hpS'_path⟩ : (G.induce (S : Set (Fin n))).Path _ _) =
              ⟨pu₂, hpu₂_path⟩ := (hacyc.subsingleton_path _ _).elim _ _
          have hl := congrArg (fun q : (G.induce (S : Set (Fin n))).Path _ _ => q.1.length) huniq
          simpa [pS', hpu₂_len] using hl
        · have heq_b : (⟨b.1, hbS⟩ : (S : Set (Fin n))) = ⟨u₁, hu₁S⟩ := Subtype.ext hb1
          have heq_a : (⟨a.1, haS⟩ : (S : Set (Fin n))) = ⟨u₂, hu₂S⟩ := Subtype.ext ha2
          let pS' := pS.reverse.copy heq_b heq_a
          have hpS'_path : pS'.IsPath := by simpa [pS'] using hpS_path.reverse
          have huniq : (⟨pS', hpS'_path⟩ : (G.induce (S : Set (Fin n))).Path _ _) =
              ⟨pu₂, hpu₂_path⟩ := (hacyc.subsingleton_path _ _).elim _ _
          have hl := congrArg (fun q : (G.induce (S : Set (Fin n))).Path _ _ => q.1.length) huniq
          simpa [pS', hpu₂_len] using hl
        · exact absurd (ha2.trans hb2.symm) hab_ne
      rw [liftWalkSub_length] at hplen_eq
      refine ⟨hu_ne, ?_⟩
      obtain ⟨k, hk⟩ := hC'_odd
      exact ⟨k - 1, by omega⟩

/-- Constructs the subpath `P[j₁..j₂]` inside `G.induce S` with all vertices having depths in
`[j₁, j₂]`. -/
private theorem exists_pathSegment {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {r0 cur : Fin n} {dep : Vector ℕ n} {L : ℕ} {P : List (Fin n)}
    (hP : IsTreePath G S r0 dep L cur P) :
    ∀ (d : ℕ) (j₁ : ℕ) (h12 : j₁ + d ≤ L),
      let hP' := isTreePath_iff.mp hP
      let hlen := hP'.1
      ∃ q : (G.induce (S : Set (Fin n))).Walk
          ⟨P[j₁]'(by omega), (hP'.2.1 j₁ (by omega)).1⟩
          ⟨P[j₁ + d]'(by omega), (hP'.2.1 (j₁ + d) h12).1⟩,
        q.IsPath ∧
        (∀ z ∈ q.support, j₁ ≤ dep[z.1]) ∧
        (∀ (_ : 0 < d),
          s(P[j₁]'(by omega), P[j₁ + 1]'(by omega)) ∈
            q.edges.map (Sym2.map Subtype.val)) := by
  intro d
  induction d with
  | zero =>
    intro j₁ h12
    have hP' := isTreePath_iff.mp hP
    have hlen := hP'.1
    refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, ?_, fun h => by omega⟩
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    have hdj := (hP'.2.1 j₁ (by omega)).2
    dsimp only; omega
  | succ d ih =>
    intro j₁ h12
    have hP' := isTreePath_iff.mp hP
    have hlen := hP'.1
    obtain ⟨q, hq_path, hq_dep, _⟩ := ih (j₁ + 1) (by omega)
    have hadj : (G.induce (S : Set (Fin n))).Adj
        ⟨P[j₁]'(by omega), (hP'.2.1 j₁ (by omega)).1⟩
        ⟨P[j₁ + 1]'(by omega), (hP'.2.1 (j₁ + 1) (by omega)).1⟩ :=
      hP'.2.2.2.2 j₁ (by omega)
    have hnot_mem : (⟨P[j₁]'(by omega), (hP'.2.1 j₁ (by omega)).1⟩ : (S : Set (Fin n))) ∉
        q.support := fun hmem => by
      have hge := hq_dep _ hmem
      have hdj := (hP'.2.1 j₁ (by omega)).2
      dsimp only at hge; omega
    have hcons_path : (SimpleGraph.Walk.cons hadj q).IsPath := hq_path.cons hnot_mem
    have hEq_end : (⟨P[j₁ + 1 + d]'(by omega), (hP'.2.1 (j₁ + 1 + d) (by omega)).1⟩ :
        (S : Set (Fin n))) =
        ⟨P[j₁ + (d + 1)]'(by omega), (hP'.2.1 (j₁ + (d + 1)) h12).1⟩ :=
      Subtype.ext (list_get_congr P _ _ (by omega))
    refine ⟨(SimpleGraph.Walk.cons hadj q).copy rfl hEq_end, by simpa using hcons_path, ?_, ?_⟩
    · intro z hz
      simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · have hdj := (hP'.2.1 j₁ (by omega)).2; dsimp only; omega
      · have := hq_dep z hz'; omega
    · intro _
      simp only [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.map_cons,
        List.mem_cons]
      exact Or.inl rfl

/-- Bridge lemma: if `x, y ∈ S` are joined by an edge NOT in `pathEdgeSet P L` and are linked to
`P[j₁]` and `P[j₂]` by `P`-edge-free walks in the acyclic component `G[S]`, then `j₁ = j₂`. -/
theorem pidx_eq_of_adj_not_on_path {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r0 cur : Fin n} {dep : Vector ℕ n} {L : ℕ} {P : List (Fin n)}
    (hP : IsTreePath G S r0 dep L cur P)
    {x y : Fin n} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : G.Adj x y)
    (hnotP : s(x, y) ∉ pathEdgeSet P L (isTreePath_iff.mp hP).1)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ L) (hj₂ : j₂ ≤ L)
    (q₁ : (G.induce (S : Set (Fin n))).Walk
      ⟨P[j₁]'(by have := (isTreePath_iff.mp hP).1; omega),
        ((isTreePath_iff.mp hP).2.1 j₁ hj₁).1⟩ ⟨x, hxS⟩)
    (q₂ : (G.induce (S : Set (Fin n))).Walk
      ⟨P[j₂]'(by have := (isTreePath_iff.mp hP).1; omega),
        ((isTreePath_iff.mp hP).2.1 j₂ hj₂).1⟩ ⟨y, hyS⟩)
    (hq₁ : ∀ e ∈ q₁.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L (isTreePath_iff.mp hP).1)
    (hq₂ : ∀ e ∈ q₂.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L (isTreePath_iff.mp hP).1) :
    j₁ = j₂ := by
  classical
  have hP' := isTreePath_iff.mp hP
  have hlen := hP'.1
  have hno_bridge : ∀ (a b : ℕ) (ha : a ≤ L) (hb : b ≤ L), a < b →
      ∀ (w : (G.induce (S : Set (Fin n))).Walk
        ⟨P[a]'(by omega), (hP'.2.1 a ha).1⟩ ⟨P[b]'(by omega), (hP'.2.1 b hb).1⟩),
        (∀ e ∈ w.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L hlen) → False := by
    intro a b ha hb hab w hw
    let wp := w.toPath
    have hwp_avoid : ∀ e ∈ wp.1.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L hlen :=
      fun e he => hw e (SimpleGraph.Walk.edges_toPath_subset_edges w he)
    obtain ⟨seg, hseg_path, _, hseg_edge⟩ := exists_pathSegment hP (b - a) a (by omega)
    have hEq_b : (⟨P[a + (b - a)]'(by omega), (hP'.2.1 (a + (b - a)) (by omega)).1⟩ :
        (S : Set (Fin n))) = ⟨P[b]'(by omega), (hP'.2.1 b hb).1⟩ :=
      Subtype.ext (list_get_congr P _ _ (by omega))
    let seg' := seg.copy rfl hEq_b
    have hseg'_path : seg'.IsPath := by simpa [seg'] using hseg_path
    have huniq : wp = ⟨seg', hseg'_path⟩ := (hacyc.subsingleton_path _ _).elim _ _
    have hmem_map : s(P[a]'(by omega), P[a + 1]'(by omega)) ∈
        wp.1.edges.map (Sym2.map Subtype.val) := by
      rw [huniq]
      simpa [seg'] using hseg_edge (by omega)
    rcases List.mem_map.mp hmem_map with ⟨e, he_edges, he_eq⟩
    exact hwp_avoid e he_edges (by rw [he_eq]; exact ⟨a, by omega, rfl⟩)
  have hxy_ind : (G.induce (S : Set (Fin n))).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
  let w : (G.induce (S : Set (Fin n))).Walk
      ⟨P[j₁]'(by omega), (hP'.2.1 j₁ hj₁).1⟩ ⟨P[j₂]'(by omega), (hP'.2.1 j₂ hj₂).1⟩ :=
    q₁.append (SimpleGraph.Walk.cons hxy_ind q₂.reverse)
  have hw_avoid : ∀ e ∈ w.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L hlen := by
    intro e he
    simp only [w, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_cons, List.mem_reverse] at he
    rcases he with h1 | rfl | h2
    · exact hq₁ e h1
    · exact hnotP
    · exact hq₂ e h2
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact (hno_bridge j₁ j₂ hj₁ hj₂ hlt w hw_avoid).elim
  · rfl
  · exact (hno_bridge j₂ j₁ hj₂ hj₁ hgt w.reverse (fun e he =>
      hw_avoid e (by simpa [SimpleGraph.Walk.edges_reverse] using he))).elim

private theorem rel_parity_ne_iff_eq {c1 c2 d1 d2 : Bool} (hd : d1 ≠ d2) :
    ((c1 == d1) ≠ (c2 == d2)) ↔ c1 = c2 := by
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> simp_all

/-- Soundness of the single-block step coloring: for any `b : Bool` and split point `s ≤ L + 1`,
any coloring `c` with `c r = b` following the step function leaves at most one edge of
`blockEdges G S r` monochromatic. -/
theorem step_coloring_uncut_le_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r u₁ u₂ : Fin n} (hr_not : r ∉ S) (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (honly : ∀ v ∈ S, G.Adj v r → v = u₁ ∨ v = u₂)
    {dep : Vector ℕ n} {par : Vector (Fin n) n}
    (hodd_L : Odd dep[u₂])
    (htree : ∀ w ∈ S,
      (w = u₁ ∧ dep[w] = 0 ∧ par[w] = u₁) ∨
      (w ≠ u₁ ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1))
    {P : List (Fin n)} (hP : IsTreePath G S u₁ dep dep[u₂] u₂ P)
    {pidx : Vector (Option ℕ) n}
    (hpidx_path : ∀ (j : ℕ) (hj : j ≤ dep[u₂]),
      pidx[P[j]'(by have := (isTreePath_iff.mp hP).1; omega)] = some j)
    (hpidx_eq : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      s(x, y) ∉ pathEdgeSet P dep[u₂] (isTreePath_iff.mp hP).1 →
      (pidx[x]).getD 0 = (pidx[y]).getD 0)
    (b : Bool) (s : ℕ) (hs : s ≤ dep[u₂] + 1)
    (c : Fin n → Bool) (hcr : c r = b)
    (hcS : ∀ v ∈ S,
      c v = if (if (pidx[v]).getD 0 < s then b else !b) then (dep[v] % 2 == 1)
            else !(dep[v] % 2 == 1)) :
    (uncutBlockEdges G S r c).card ≤ 1 := by
  let L := dep[u₂]
  have hP' := isTreePath_iff.mp hP
  have hlen := hP'.1
  have hphi : ∀ v ∈ S, (c v == (dep[v] % 2 == 1)) = if (pidx[v]).getD 0 < s then b else !b := by
    intro v hvS
    rw [hcS v hvS]
    cases (if (pidx[v]).getD 0 < s then b else !b) <;> cases (dep[v] % 2 == 1) <;> rfl
  have hdu₁ : (dep[u₁] % 2 == 1) = false := by
    have h0 : dep[u₁] = 0 :=
      (vec_get_congr dep hP'.2.2.1.symm).trans (hP'.2.1 0 (Nat.zero_le L)).2
    simp [h0]
  have hdu₂ : (dep[u₂] % 2 == 1) = true :=
    beq_iff_eq.mpr (by obtain ⟨k, hk⟩ := hodd_L; omega)
  have hpidx_u₁ : (pidx[u₁]).getD 0 = 0 := by
    have h0 : pidx[u₁] = some 0 :=
      (vec_get_congr pidx hP'.2.2.1.symm).trans (hpidx_path 0 (Nat.zero_le L))
    simp [h0]
  have hpidx_u₂ : (pidx[u₂]).getD 0 = L := by
    have hL : pidx[u₂] = some L :=
      (vec_get_congr pidx hP'.2.2.2.1.symm).trans (hpidx_path L le_rfl)
    simp [hL]
  have hbad_edge : ∃ e₀ : Sym2 (Fin n), ∀ e ∈ uncutBlockEdges G S r c, e = e₀ := by
    by_cases hs0 : s = 0
    · refine ⟨s(u₁, r), fun e he => ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk] at he
        obtain ⟨⟨hxy, hcase⟩, hcxy⟩ := he
        rcases hcase with ⟨hxS, hyS⟩ | ⟨hxS, rfl⟩ | ⟨rfl, hyS⟩
        · have hne_d := dep_adj_parity_ne hacyc hu₁S htree hxS hyS hxy
          have hne_phi := (rel_parity_ne_iff_eq hne_d).mpr hcxy
          rw [hphi x hxS, hphi y hyS, hs0] at hne_phi
          simp at hne_phi
        · rcases honly x hxS hxy with hx1 | hx2
          · rw [hx1]
          · rw [hx2] at hcxy
            have h2 := hphi u₂ hu₂S
            rw [hcxy, hcr, hdu₂, hs0] at h2
            cases b <;> simp at h2
        · rcases honly y hyS hxy.symm with hy1 | hy2
          · rw [hy1]; exact Sym2.eq_swap
          · rw [hy2] at hcxy
            have h2 := hphi u₂ hu₂S
            rw [← hcxy, hcr, hdu₂, hs0] at h2
            cases b <;> simp at h2
    · by_cases hsL : s = L + 1
      · refine ⟨s(u₂, r), fun e he => ?_⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk] at he
          obtain ⟨⟨hxy, hcase⟩, hcxy⟩ := he
          rcases hcase with ⟨hxS, hyS⟩ | ⟨hxS, rfl⟩ | ⟨rfl, hyS⟩
          · have hne_d := dep_adj_parity_ne hacyc hu₁S htree hxS hyS hxy
            have hne_phi := (rel_parity_ne_iff_eq hne_d).mpr hcxy
            rw [hphi x hxS, hphi y hyS] at hne_phi
            by_cases hmemP : s(x, y) ∈ pathEdgeSet P L hlen
            · rcases hmemP with ⟨j, hj, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hpidx_path j (by omega), hpidx_path (j + 1) (by omega)] at hne_phi
                simp only [Option.getD_some, show j < s by omega, show j + 1 < s by omega,
                  ↓reduceIte] at hne_phi
                exact absurd rfl hne_phi
              · rw [hpidx_path j (by omega), hpidx_path (j + 1) (by omega)] at hne_phi
                simp only [Option.getD_some, show j < s by omega, show j + 1 < s by omega,
                  ↓reduceIte] at hne_phi
                exact absurd rfl hne_phi
            · rw [hpidx_eq x hxS y hyS hxy hmemP] at hne_phi
              exact absurd rfl hne_phi
          · rcases honly x hxS hxy with hx1 | hx2
            · rw [hx1] at hcxy
              have h1 := hphi u₁ hu₁S
              rw [hcxy, hcr, hdu₁, hpidx_u₁] at h1
              simp only [show 0 < s by omega, ↓reduceIte] at h1
              cases b <;> simp at h1
            · rw [hx2]
          · rcases honly y hyS hxy.symm with hy1 | hy2
            · rw [hy1] at hcxy
              have h1 := hphi u₁ hu₁S
              rw [← hcxy, hcr, hdu₁, hpidx_u₁] at h1
              simp only [show 0 < s by omega, ↓reduceIte] at h1
              cases b <;> simp at h1
            · rw [hy2]; exact Sym2.eq_swap
      · refine ⟨s(P[s - 1]'(by omega), P[s]'(by omega)), fun e he => ?_⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk] at he
          obtain ⟨⟨hxy, hcase⟩, hcxy⟩ := he
          rcases hcase with ⟨hxS, hyS⟩ | ⟨hxS, rfl⟩ | ⟨rfl, hyS⟩
          · have hne_d := dep_adj_parity_ne hacyc hu₁S htree hxS hyS hxy
            have hne_phi := (rel_parity_ne_iff_eq hne_d).mpr hcxy
            rw [hphi x hxS, hphi y hyS] at hne_phi
            by_cases hmemP : s(x, y) ∈ pathEdgeSet P L hlen
            · rcases hmemP with ⟨j, hj, heq⟩
              have hjs : j = s - 1 := by
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [hpidx_path j (by omega), hpidx_path (j + 1) (by omega)] at hne_phi
                  simp only [Option.getD_some] at hne_phi
                  by_contra hne
                  by_cases hlt : j < s
                  · have hlt2 : j + 1 < s := by omega
                    simp [hlt, hlt2] at hne_phi
                  · have hge2 : ¬ (j + 1 < s) := by omega
                    simp [hlt, hge2] at hne_phi
                · rw [hpidx_path j (by omega), hpidx_path (j + 1) (by omega)] at hne_phi
                  simp only [Option.getD_some] at hne_phi
                  by_contra hne
                  by_cases hlt : j < s
                  · have hlt2 : j + 1 < s := by omega
                    simp [hlt, hlt2] at hne_phi
                  · have hge2 : ¬ (j + 1 < s) := by omega
                    simp [hlt, hge2] at hne_phi
              rw [heq]
              congr 1
              · exact list_get_congr P _ _ hjs
              · exact list_get_congr P _ _ (by omega)
            · rw [hpidx_eq x hxS y hyS hxy hmemP] at hne_phi
              exact absurd rfl hne_phi
          · rcases honly x hxS hxy with hx1 | hx2
            · rw [hx1] at hcxy
              have h1 := hphi u₁ hu₁S
              rw [hcxy, hcr, hdu₁, hpidx_u₁] at h1
              simp only [show 0 < s by omega, ↓reduceIte] at h1
              cases b <;> simp at h1
            · rw [hx2] at hcxy
              have h2 := hphi u₂ hu₂S
              rw [hcxy, hcr, hdu₂, hpidx_u₂] at h2
              simp only [show ¬ (L < s) by omega, ↓reduceIte] at h2
              cases b <;> simp at h2
          · rcases honly y hyS hxy.symm with hy1 | hy2
            · rw [hy1] at hcxy
              have h1 := hphi u₁ hu₁S
              rw [← hcxy, hcr, hdu₁, hpidx_u₁] at h1
              simp only [show 0 < s by omega, ↓reduceIte] at h1
              cases b <;> simp at h1
            · rw [hy2] at hcxy
              have h2 := hphi u₂ hu₂S
              rw [← hcxy, hcr, hdu₂, hpidx_u₂] at h2
              simp only [show ¬ (L < s) by omega, ↓reduceIte] at h2
              cases b <;> simp at h2
  obtain ⟨e₀, he₀⟩ := hbad_edge
  have hsub : uncutBlockEdges G S r c ⊆ {e₀} := fun e he => Finset.mem_singleton.mpr (he₀ e he)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Agreement of the `b = true` step coloring with `fixed` on `verts` whenever
`optLt bounds.maxT bounds.minF = true`. -/
theorem step_coloring_agrees_fixed_true {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (verts : List (Fin n)) (L : ℕ)
    (hpidx_le : ∀ v ∈ verts, (pidx[v]).getD 0 ≤ L)
    (hopt : optLt (scanBlockBounds dep pidx fixed verts).ret.maxT
      (scanBlockBounds dep pidx fixed verts).ret.minF = true) :
    let s := (scanBlockBounds dep pidx fixed verts).ret.minF.getD (L + 1)
    s ≤ L + 1 ∧
    ∀ v ∈ verts, ∀ cv, fixed[v] = some cv →
      (if (if (pidx[v]).getD 0 < s then true else false) then (dep[v] % 2 == 1)
       else !(dep[v] % 2 == 1)) = cv := by
  obtain ⟨hscan, _, _, hminF_wit, _, _⟩ := scanBlockBounds_spec dep pidx fixed verts
  set b := (scanBlockBounds dep pidx fixed verts).ret
  have hopt' := (optLt_iff b.maxT b.minF).mp hopt
  have hs_le : b.minF.getD (L + 1) ≤ L + 1 := by
    cases hm : b.minF with
    | none => simp
    | some m =>
      obtain ⟨v, hv, _, _, _, hvj⟩ := hminF_wit m hm
      have := hpidx_le v hv
      simp only [Option.getD_some]
      omega
  refine ⟨hs_le, fun v hv cv hfv => ?_⟩
  have hvv := hscan v hv cv hfv
  by_cases hpar : (cv == (dep[v] % 2 == 1)) = true
  · simp only [hpar, ↓reduceIte] at hvv
    obtain ⟨_, ⟨M, hM, hleM⟩⟩ := hvv
    have hlt : (pidx[v]).getD 0 < b.minF.getD (L + 1) := by
      cases hm : b.minF with
      | none =>
        have := hpidx_le v hv; simp only [Option.getD_none]; omega
      | some m =>
        have hMm := hopt' M m hM hm
        simp only [Option.getD_some]; omega
    simp only [hlt, ↓reduceIte]
    exact (beq_iff_eq.mp hpar).symm
  · have hparF : (cv == (dep[v] % 2 == 1)) = false := Bool.eq_false_iff.mpr hpar
    simp only [hparF, Bool.false_eq_true, ↓reduceIte] at hvv
    obtain ⟨⟨m, hm, hlem⟩, _⟩ := hvv
    have hge : ¬ ((pidx[v]).getD 0 < b.minF.getD (L + 1)) := by
      rw [hm]; simp only [Option.getD_some]; omega
    simp only [hge, ↓reduceIte, Bool.false_eq_true]
    generalize hd : (dep[v] % 2 == 1) = d at hparF ⊢
    cases cv <;> cases d <;> simp_all

/-- Agreement of the `b = false` step coloring with `fixed` on `verts` whenever
`optLt bounds.maxF bounds.minT = true`. -/
theorem step_coloring_agrees_fixed_false {n : ℕ} (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (verts : List (Fin n)) (L : ℕ)
    (hpidx_le : ∀ v ∈ verts, (pidx[v]).getD 0 ≤ L)
    (hopt : optLt (scanBlockBounds dep pidx fixed verts).ret.maxF
      (scanBlockBounds dep pidx fixed verts).ret.minT = true) :
    let s := (scanBlockBounds dep pidx fixed verts).ret.minT.getD (L + 1)
    s ≤ L + 1 ∧
    ∀ v ∈ verts, ∀ cv, fixed[v] = some cv →
      (if (if (pidx[v]).getD 0 < s then false else true) then (dep[v] % 2 == 1)
       else !(dep[v] % 2 == 1)) = cv := by
  obtain ⟨hscan, hminT_wit, _, _, _, _⟩ := scanBlockBounds_spec dep pidx fixed verts
  set b := (scanBlockBounds dep pidx fixed verts).ret
  have hopt' := (optLt_iff b.maxF b.minT).mp hopt
  have hs_le : b.minT.getD (L + 1) ≤ L + 1 := by
    cases hm : b.minT with
    | none => simp
    | some m =>
      obtain ⟨v, hv, _, _, _, hvj⟩ := hminT_wit m hm
      have := hpidx_le v hv
      simp only [Option.getD_some]
      omega
  refine ⟨hs_le, fun v hv cv hfv => ?_⟩
  have hvv := hscan v hv cv hfv
  by_cases hpar : (cv == (dep[v] % 2 == 1)) = true
  · simp only [hpar, ↓reduceIte] at hvv
    obtain ⟨⟨m, hm, hlem⟩, _⟩ := hvv
    have hge : ¬ ((pidx[v]).getD 0 < b.minT.getD (L + 1)) := by
      rw [hm]; simp only [Option.getD_some]; omega
    simp only [hge, ↓reduceIte]
    exact (beq_iff_eq.mp hpar).symm
  · have hparF : (cv == (dep[v] % 2 == 1)) = false := Bool.eq_false_iff.mpr hpar
    simp only [hparF, Bool.false_eq_true, ↓reduceIte] at hvv
    obtain ⟨_, ⟨M, hM, hleM⟩⟩ := hvv
    have hlt : (pidx[v]).getD 0 < b.minT.getD (L + 1) := by
      cases hm : b.minT with
      | none =>
        have := hpidx_le v hv; simp only [Option.getD_none]; omega
      | some m =>
        have hMm := hopt' M m hM hm
        simp only [Option.getD_some]; omega
    simp only [hlt, ↓reduceIte, Bool.false_eq_true]
    generalize hd : (dep[v] % 2 == 1) = d at hparF ⊢
    cases cv <;> cases d <;> simp_all

private theorem exists_transition_of_ne (f : ℕ → Bool) :
    ∀ m : ℕ, f 0 ≠ f m → ∃ k < m, f k ≠ f (k + 1) := by
  intro m
  induction m with
  | zero => intro h; exact absurd rfl h
  | succ m ih =>
    intro hne
    by_cases hlast : f m = f (m + 1)
    · obtain ⟨k, hk, hfk⟩ := ih (by rw [hlast]; exact hne)
      exact ⟨k, by omega, hfk⟩
    · exact ⟨m, Nat.lt_succ_self m, hlast⟩

private theorem eq_of_no_transition (f : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ k, a ≤ k → k < b → f k = f (k + 1)) : f a = f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (fun k h1 h2 => hno k h1 (by omega))
    have h2 := hno (a + d) (by omega) (by omega)
    exact h1.trans h2

/-- Completeness of the single-block step characterization: if ANY coloring `c` leaves at most one
edge of `blockEdges G S r` monochromatic and agrees with `fixed` on `verts` (`verts.toFinset = S`),
then the interval bound `optLt maxT minF` (when `c r = true`) or `optLt maxF minT` (when
`c r = false`) holds. -/
theorem optLt_of_uncut_le_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r u₁ u₂ : Fin n} (hr_not : r ∉ S) (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (hadj₁ : G.Adj u₁ r) (hadj₂ : G.Adj u₂ r) (hu_ne : u₁ ≠ u₂)
    {dep : Vector ℕ n} {par : Vector (Fin n) n}
    (hodd_L : Odd dep[u₂])
    (htree : ∀ w ∈ S,
      (w = u₁ ∧ dep[w] = 0 ∧ par[w] = u₁) ∨
      (w ≠ u₁ ∧ par[w] ∈ S ∧ G.Adj par[w] w ∧ dep[w] = dep[par[w]] + 1))
    {P : List (Fin n)} (hP : IsTreePath G S u₁ dep dep[u₂] u₂ P)
    {pidx : Vector (Option ℕ) n}
    (hpidx_walk : ∀ (w : Fin n) (hwS : w ∈ S), ∃ (j : ℕ) (hj : j ≤ dep[u₂]),
      pidx[w] = some j ∧
      ∃ q : (G.induce (S : Set (Fin n))).Walk
          ⟨P[j]'(by have := (isTreePath_iff.mp hP).1; omega),
            ((isTreePath_iff.mp hP).2.1 j hj).1⟩ ⟨w, hwS⟩,
        ∀ e ∈ q.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P dep[u₂] (isTreePath_iff.mp hP).1)
    {verts : List (Fin n)} (hverts : ∀ v, v ∈ verts ↔ v ∈ S)
    (fixed : Vector (Option Bool) n) (c : Fin n → Bool)
    (huncut : (uncutBlockEdges G S r c).card ≤ 1)
    (hfix : ∀ v ∈ S, ∀ cv, fixed[v] = some cv → c v = cv) :
    (c r = true → optLt (scanBlockBounds dep pidx fixed verts).ret.maxT
      (scanBlockBounds dep pidx fixed verts).ret.minF = true) ∧
    (c r = false → optLt (scanBlockBounds dep pidx fixed verts).ret.maxF
      (scanBlockBounds dep pidx fixed verts).ret.minT = true) := by
  let L := dep[u₂]
  have hP' := isTreePath_iff.mp hP
  have hlen := hP'.1
  let b := c r
  let phi : Fin n → Bool := fun v => c v == (dep[v] % 2 == 1)
  have hdu₁ : (dep[u₁] % 2 == 1) = false := by
    have h0 : dep[u₁] = 0 :=
      (vec_get_congr dep hP'.2.2.1.symm).trans (hP'.2.1 0 (Nat.zero_le L)).2
    simp [h0]
  have hdu₂ : (dep[u₂] % 2 == 1) = true :=
    beq_iff_eq.mpr (by obtain ⟨k, hk⟩ := hodd_L; omega)
  let seq : ℕ → Bool := fun i =>
    if i = 0 then b
    else if h : i ≤ L + 1 then phi (P[i - 1]'(by omega))
    else !b
  let cycEdge : ℕ → Sym2 (Fin n) := fun k =>
    if k = 0 then s(u₁, r)
    else if h : k ≤ L then s(P[k - 1]'(by omega), P[k]'(by omega))
    else s(u₂, r)
  have hcyc_uncut : ∀ k ≤ L + 1, seq k ≠ seq (k + 1) → cycEdge k ∈ uncutBlockEdges G S r c := by
    intro k hk hne
    by_cases hk0 : k = 0
    · subst hk0
      simp only [seq, cycEdge, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.sub_self, ↓reduceDIte, hP'.2.2.1] at hne ⊢
      rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk]
      refine ⟨⟨hadj₁, Or.inr (Or.inl ⟨hu₁S, rfl⟩)⟩, ?_⟩
      simp only [phi, hdu₁] at hne
      cases hc1 : c u₁ <;> cases hb : b <;> simp_all [b]
    · by_cases hkL : k ≤ L
      · simp only [cycEdge, hk0, hkL, ↓reduceIte, ↓reduceDIte]
        have hne' : phi (P[k - 1]'(by omega)) ≠ phi (P[k]'(by omega)) := by
          simpa [seq, hk0, show k ≤ L + 1 by omega, show k + 1 ≠ 0 by omega,
            show k + 1 ≤ L + 1 by omega] using hne
        have hadj_k : G.Adj (P[k - 1]'(by omega)) (P[k]'(by omega)) := by
          have := hP'.2.2.2.2 (k - 1) (by omega)
          have hsub : k - 1 + 1 = k := by omega
          simpa [hsub] using this
        have hxS := (hP'.2.1 (k - 1) (by omega)).1
        have hyS := (hP'.2.1 k hkL).1
        rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk]
        refine ⟨⟨hadj_k, Or.inl ⟨hxS, hyS⟩⟩, ?_⟩
        exact (rel_parity_ne_iff_eq (dep_adj_parity_ne hacyc hu₁S htree hxS hyS hadj_k)).mp hne'
      · have hk_eq : k = L + 1 := by omega
        subst hk_eq
        simp only [cycEdge, show L + 1 ≠ 0 by omega, show ¬ (L + 1 ≤ L) by omega, ↓reduceIte,
          ↓reduceDIte]
        have hne' : phi u₂ ≠ !b := by
          have h1 : seq (L + 1) = phi u₂ := by
            simp only [seq, show L + 1 ≠ 0 by omega, le_rfl, ↓reduceIte, ↓reduceDIte,
              Nat.add_sub_cancel]
            exact congrArg phi hP'.2.2.2.1
          have h2 : seq (L + 2) = !b := by
            simp [seq]
          rwa [h1, h2] at hne
        rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk]
        refine ⟨⟨hadj₂, Or.inr (Or.inl ⟨hu₂S, rfl⟩)⟩, ?_⟩
        simp only [phi, hdu₂] at hne'
        cases hc2 : c u₂ <;> cases hb : b <;> simp_all [b]
  have hcyc_inj : ∀ k₁ ≤ L + 1, ∀ k₂ ≤ L + 1, cycEdge k₁ = cycEdge k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hr_not_P : ∀ j (hj : j ≤ L), P[j]'(by omega) ≠ r := fun j hj h =>
      hr_not (h ▸ (hP'.2.1 j hj).1)
    by_cases h10 : k₁ = 0 <;> by_cases h20 : k₂ = 0
    · omega
    · subst h10
      by_cases h2L : k₂ ≤ L
      · simp only [cycEdge, h20, h2L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2.symm (hr_not_P k₂ h2L)
        · exact absurd h2.symm (hr_not_P (k₂ - 1) (by omega))
      · simp only [cycEdge, h20, h2L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hu_ne
        · exact absurd h1 (fun h => hr_not (h ▸ hu₁S))
    · subst h20
      by_cases h1L : k₁ ≤ L
      · simp only [cycEdge, h10, h1L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd h2 (hr_not_P k₁ h1L)
        · exact absurd h1 (hr_not_P (k₁ - 1) (by omega))
      · simp only [cycEdge, h10, h1L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1.symm hu_ne
        · exact absurd h1 (fun h => hr_not (h ▸ hu₂S))
    · by_cases h1L : k₁ ≤ L <;> by_cases h2L : k₂ ≤ L
      · simp only [cycEdge, h10, h20, h1L, h2L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hd1 := (hP'.2.1 k₁ h1L).2
          have hd2 := (hP'.2.1 k₂ h2L).2
          have : dep[P[k₁]'(by omega)] = dep[P[k₂]'(by omega)] := congrArg (fun z => dep[z]) h2
          omega
        · have hd1 := (hP'.2.1 (k₁ - 1) (by omega)).2
          have hd2 := (hP'.2.1 k₂ h2L).2
          have hd3 := (hP'.2.1 k₁ h1L).2
          have hd4 := (hP'.2.1 (k₂ - 1) (by omega)).2
          have e1 : dep[P[k₁ - 1]'(by omega)] = dep[P[k₂]'(by omega)] :=
            congrArg (fun z => dep[z]) h1
          have e2 : dep[P[k₁]'(by omega)] = dep[P[k₂ - 1]'(by omega)] :=
            congrArg (fun z => dep[z]) h2
          omega
      · simp only [cycEdge, h10, h20, h1L, h2L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd h2 (hr_not_P k₁ h1L)
        · exact absurd h1 (hr_not_P (k₁ - 1) (by omega))
      · simp only [cycEdge, h10, h20, h1L, h2L, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h2.symm (hr_not_P k₂ h2L)
        · exact absurd h2.symm (hr_not_P (k₂ - 1) (by omega))
      · omega
  have hseq_end : seq 0 ≠ seq (L + 2) := by
    simp only [seq, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      show ¬ (L + 2 ≤ L + 1) by omega, ↓reduceDIte]
    cases b <;> decide
  obtain ⟨k0, hk0_lt, hk0_ne⟩ := exists_transition_of_ne seq (L + 2) hseq_end
  have hk0_le : k0 ≤ L + 1 := by omega
  have he0_in : cycEdge k0 ∈ uncutBlockEdges G S r c := hcyc_uncut k0 hk0_le hk0_ne
  have hall_eq_e0 : ∀ e ∈ uncutBlockEdges G S r c, e = cycEdge k0 := fun e he => by
    by_contra hne
    have h2 : 2 ≤ (uncutBlockEdges G S r c).card := by
      have hpair : ({e, cycEdge k0} : Finset (Sym2 (Fin n))) ⊆ uncutBlockEdges G S r c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at this
      exact this
    omega
  have hno_other : ∀ k ≤ L + 1, k ≠ k0 → seq k = seq (k + 1) := fun k hk hne => by
    by_contra hseq_ne
    exact hne (hcyc_inj k hk k0 hk0_le (hall_eq_e0 _ (hcyc_uncut k hk hseq_ne)))
  have hcyc_ne_off : ∀ x ∈ S, ∀ y ∈ S, s(x, y) ∉ pathEdgeSet P L hlen →
      s(x, y) ≠ cycEdge k0 := by
    intro x hxS y hyS hnotP heq
    by_cases h0 : k0 = 0
    · simp only [cycEdge, h0, ↓reduceIte] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hr_not (h2 ▸ hyS)
      · exact hr_not (h1 ▸ hxS)
    · by_cases hL : k0 ≤ L
      · simp only [cycEdge, h0, hL, ↓reduceIte, ↓reduceDIte] at heq
        have hmem : s(x, y) ∈ pathEdgeSet P L hlen := by
          refine ⟨k0 - 1, by omega, ?_⟩
          have hsub : k0 - 1 + 1 = k0 := by omega
          simpa [hsub] using heq
        exact hnotP hmem
      · simp only [cycEdge, h0, hL, ↓reduceIte, ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hr_not (h2 ▸ hyS)
        · exact hr_not (h1 ▸ hxS)
  have hphi_walk : ∀ {a b_v : (S : Set (Fin n))} (q : (G.induce (S : Set (Fin n))).Walk a b_v),
      (∀ e ∈ q.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L hlen) →
      phi a.1 = phi b_v.1 := by
    intro a b_v q hq
    induction q with
    | nil => rfl
    | cons hadj p ih =>
      rename_i x y z
      have hnotP : s(x.1, y.1) ∉ pathEdgeSet P L hlen :=
        hq s(x, y) (SimpleGraph.Walk.edges_cons hadj p ▸ List.mem_cons_self)
      have hnot_uncut : s(x.1, y.1) ∉ uncutBlockEdges G S r c := fun hm =>
        hcyc_ne_off x.1 x.2 y.1 y.2 hnotP (hall_eq_e0 _ hm)
      have hcut : c x.1 ≠ c y.1 := fun h =>
        hnot_uncut (mem_uncutBlockEdges_mk.mpr ⟨mem_blockEdges_mk.mpr
          ⟨hadj, Or.inl ⟨x.2, y.2⟩⟩, h⟩)
      have hphi_xy : phi x.1 = phi y.1 := by
        by_contra hne
        exact hcut ((rel_parity_ne_iff_eq (dep_adj_parity_ne hacyc hu₁S htree x.2 y.2 hadj)).mp hne)
      exact hphi_xy.trans (ih (fun e he => hq e (by simp [he])))
  have hphi_step : ∀ v ∈ S, phi v = if (pidx[v]).getD 0 < k0 then b else !b := by
    intro v hvS
    obtain ⟨j, hj, hpv, q, hq⟩ := hpidx_walk v hvS
    have hidx : (pidx[v]).getD 0 = j := by simp [hpv]
    rw [hidx, ← hphi_walk q hq]
    have hseq_j : seq (j + 1) = phi (P[j]'(by omega)) := by
      simp [seq, show j + 1 ≤ L + 1 by omega]
    rw [← hseq_j]
    by_cases hlt : j < k0
    · simp only [hlt, ↓reduceIte]
      have hEq := eq_of_no_transition seq (Nat.zero_le (j + 1)) (fun k _ hk =>
        hno_other k (by omega) (by omega))
      simpa [seq] using hEq.symm
    · simp only [hlt, ↓reduceIte]
      have hEq := eq_of_no_transition seq (show j + 1 ≤ L + 2 by omega) (fun k hk1 hk2 =>
        hno_other k (by omega) (by omega))
      simpa [seq, show ¬ (L + 2 ≤ L + 1) by omega] using hEq
  obtain ⟨_, hminT_wit, hmaxT_wit, hminF_wit, hmaxF_wit, _⟩ :=
    scanBlockBounds_spec dep pidx fixed verts
  constructor
  · intro hcr_t
    rw [optLt_iff]
    intro M m hM hm
    obtain ⟨v, hv, cv, hfv, hparv, hvj⟩ := hmaxT_wit M hM
    obtain ⟨w, hw, cw, hfw, hparw, hwj⟩ := hminF_wit m hm
    have hvS := (hverts v).mp hv
    have hwS := (hverts w).mp hw
    have hpv : phi v = true := by rw [← hparv]; simp [phi, hfix v hvS cv hfv]
    have hpw : phi w = false := by rw [← hparw]; simp [phi, hfix w hwS cw hfw]
    have hsv := hphi_step v hvS
    have hsw := hphi_step w hwS
    rw [hpv, hvj] at hsv
    rw [hpw, hwj] at hsw
    have hb_t : b = true := hcr_t
    rw [hb_t] at hsv hsw
    have hMlt : M < k0 := by by_contra h; simp [h] at hsv
    have hmge : ¬ (m < k0) := by intro h; simp [h] at hsw
    omega
  · intro hcr_f
    rw [optLt_iff]
    intro M m hM hm
    obtain ⟨v, hv, cv, hfv, hparv, hvj⟩ := hmaxF_wit M hM
    obtain ⟨w, hw, cw, hfw, hparw, hwj⟩ := hminT_wit m hm
    have hvS := (hverts v).mp hv
    have hwS := (hverts w).mp hw
    have hpv : phi v = false := by rw [← hparv]; simp [phi, hfix v hvS cv hfv]
    have hpw : phi w = true := by rw [← hparw]; simp [phi, hfix w hwS cw hfw]
    have hsv := hphi_step v hvS
    have hsw := hphi_step w hwS
    rw [hpv, hvj] at hsv
    rw [hpw, hwj] at hsw
    have hb_f : b = false := hcr_f
    rw [hb_f] at hsv hsw
    have hMlt : M < k0 := by by_contra h; simp [h] at hsv
    have hmge : ¬ (m < k0) := by intro h; simp [h] at hsw
    omega

end SingleBlockTheory

end Papers.arxiv_2202_13727
