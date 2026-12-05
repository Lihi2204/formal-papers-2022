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

public import Papers.arxiv_2202_13727.EvenCycleFreeCutBlock
import Mathlib.Tactic.Linarith

/-!
# Forward Constraint-Propagation Pass and Edge-Partition Helpers for Lemma 4

This module implements the per-block forward step `ecfBlockStep` of `solveEvenCycleFreeCut`,
proves the block-wise edge-partition characterization `cut_eq_sub_odd_iff_blocks`, and establishes
the per-block forward-pass and backward-reconstruction invariant `ecfBlockStep_spec` underlying
**Lemma 4** (`lem4`, Section 4 of `arXiv:2202.13727`).

## Main definitions

* `ECFState`: working state of the forward pass (`dfs`, `pidx`, `fixed`, `recsRev`, `ok`).
* `ecfBlockStep`: single-block forward propagation step on an IOC tree component.
* `uncutTreeEdges`, `prefixVerts`, `BackInv`.

## Main results

* `two_cross_edges_at_root`: exact 2-edge cross-edge structure of each IOC block.
* `cut_eq_sub_odd_iff_blocks`: telescoping equivalence between `(|E(G)| - y)`-cuts and per-block
  `≤ 1` uncut-edge bounds plus proper 2-coloring of the final tree.
* `ecfBlockStep_spec`: combined soundness, completeness, and linear-time bound for one block step.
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

/-- Working state of the forward constraint-propagation pass of `solveEvenCycleFreeCut`. -/
structure ECFState (n : ℕ) where
  /-- Shared tree-DFS visited, depth, and parent arrays across disjoint components. -/
  dfs : TreeDFSState n
  /-- Shared projection-index array mapping each block vertex to its index on the odd-cycle path. -/
  pidx : Vector (Option ℕ) n
  /-- Active vertex color constraints (initial plus propagated from earlier IOC blocks). -/
  fixed : Vector (Option Bool) n
  /-- Saved per-block reconstruction records accumulated in reverse order. -/
  recsRev : List (BlockRec n)
  /-- Feasibility flag (`false` as soon as a block or constraint becomes inconsistent). -/
  ok : Bool

/-- Pure state transition for the tail of `ecfBlockStep` given `dfs1`, `L`, `pidx2`, `bounds`, and
root `r`. -/
private def ecfBlockFinish {n : ℕ} (st : ECFState n) (comp : TBDComp n)
    (dfs1 : TreeDFSState n) (L : ℕ) (pidx2 : Vector (Option ℕ) n)
    (bounds : BlockBounds) (r : Fin n) : ECFState n :=
  let okT := optLt bounds.maxT bounds.minF
  let okF := optLt bounds.maxF bounds.minT
  let sT := bounds.minF.getD (L + 1)
  let sF := bounds.minT.getD (L + 1)
  let fr := st.fixed[r]
  let canT := okT && (fr != some false)
  let canF := okF && (fr != some true)
  if !canT && !canF then
    { st with dfs := dfs1, pidx := pidx2, ok := false }
  else
    let fixed' :=
      if canT && canF then st.fixed
      else if canT then st.fixed.set r (some true)
      else st.fixed.set r (some false)
    ⟨dfs1, pidx2, fixed', ⟨r, comp.verts, sT, sF⟩ :: st.recsRev, true⟩

/-- Monadic tail of `ecfBlockStep` performing the O(1) root-constraint update. -/
private def ecfBlockFinishM {n : ℕ} (st : ECFState n) (comp : TBDComp n)
    (dfs1 : TreeDFSState n) (L : ℕ) (pidx2 : Vector (Option ℕ) n)
    (bounds : BlockBounds) (r : Fin n) : TimeM ℕ (ECFState n) := do
  let okT := optLt bounds.maxT bounds.minF
  let okF := optLt bounds.maxF bounds.minT
  let sT := bounds.minF.getD (L + 1)
  let sF := bounds.minT.getD (L + 1)
  let fr ← vget st.fixed r
  let canT := okT && (fr != some false)
  let canF := okF && (fr != some true)
  if !canT && !canF then
    pure { st with dfs := dfs1, pidx := pidx2, ok := false }
  else
    let fixed' ←
      if canT && canF then pure st.fixed
      else if canT then vset st.fixed r (some true)
      else vset st.fixed r (some false)
    pure ⟨dfs1, pidx2, fixed', ⟨r, comp.verts, sT, sF⟩ :: st.recsRev, true⟩

/-- Processes one IOC tree block `(comp, k)` during the forward pass of `solveEvenCycleFreeCut`. -/
def ecfBlockStep {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (st : ECFState n) (entry : TBDComp n × ℕ) : TimeM ℕ (ECFState n) := do
  if !st.ok then pure st
  else
    let comp := entry.1
    let k := entry.2
    let cross ← findCrossEdges adj compId k comp.verts
    match cross with
    | (u₁, r) :: (u₂, _) :: _ =>
      let vis0 ← vset st.dfs.vis u₁ true
      let dep0 ← vset st.dfs.dep u₁ 0
      let par0 ← vset st.dfs.par u₁ u₁
      let dfs1 ← treeDFSLoop adj compId k comp.verts.length ⟨vis0, dep0, par0⟩ [u₁]
      let du₂ ← vget dfs1.dep u₂
      let path ← extractPathLoop dfs1.par du₂ u₂ [u₂]
      let pidx1 ← initPathIdx st.pidx path
      let pidx2 ← propagateIdxLoop adj compId k comp.verts.length pidx1 path
      let bounds ← scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts
      ecfBlockFinishM st comp dfs1 du₂ pidx2 bounds r
    | _ => pure { st with ok := false }

section StructuralHelpers

/-- Edges of `G` with both endpoints in `S` that are monochromatic under coloring `c`. -/
def uncutTreeEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (c : Fin n → Bool) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e =>
    e.lift ⟨fun x y => decide (x ∈ S) && decide (y ∈ S) && (c x == c y),
      fun x y => by
        dsimp only
        cases decide (x ∈ S) <;> cases decide (y ∈ S) <;> cases c x <;> cases c y <;> rfl⟩ = true

/-- Membership characterization for `uncutTreeEdges`. -/
theorem mem_uncutTreeEdges_mk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {c : Fin n → Bool} {x y : Fin n} :
    s(x, y) ∈ uncutTreeEdges G S c ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ c x = c y := by
  simp [uncutTreeEdges, Bool.and_eq_true, and_assoc]

/-- Prefix union `⋃_{j < k} H[j]` of the first `k` components. -/
def prefixVerts {V : Type*} [DecidableEq V] (H : List (Finset V)) (k : ℕ) : Finset V :=
  (H.take k).foldr (· ∪ ·) ∅

/-- Membership characterization for `prefixVerts`. -/
theorem mem_prefixVerts {V : Type*} [DecidableEq V] {H : List (Finset V)} {k : ℕ} {v : V} :
    v ∈ prefixVerts H k ↔ ∃ (j : ℕ) (_ : j < k) (hj : j < H.length), v ∈ H[j]'hj := by
  induction H generalizing k with
  | nil => simp [prefixVerts]
  | cons s ss ih =>
    cases k with
    | zero => simp [prefixVerts]
    | succ k =>
      simp only [prefixVerts, List.take_succ_cons, List.foldr_cons, Finset.mem_union]
      rw [show (ss.take k).foldr (· ∪ ·) ∅ = prefixVerts ss k from rfl, ih]
      constructor
      · rintro (hv | ⟨j, hjk, hj, hv⟩)
        · exact ⟨0, Nat.zero_lt_succ k, Nat.zero_lt_succ _, hv⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hjk, Nat.succ_lt_succ hj, hv⟩
      · rintro ⟨j, hjk, hj, hv⟩
        cases j with
        | zero => exact Or.inl hv
        | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hjk, Nat.lt_of_succ_lt_succ hj, hv⟩

/-- Incremental recurrence for `prefixVerts`. -/
theorem prefixVerts_succ {V : Type*} [DecidableEq V] {H : List (Finset V)} {k : ℕ}
    (hk : k < H.length) :
    prefixVerts H (k + 1) = prefixVerts H k ∪ H[k]'hk := by
  ext v
  simp only [mem_prefixVerts, Finset.mem_union]
  constructor
  · rintro ⟨j, hjk, hj, hv⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | rfl
    · exact Or.inl ⟨j, hlt, hj, hv⟩
    · exact Or.inr hv
  · rintro (⟨j, hjk, hj, hv⟩ | hv)
    · exact ⟨j, by omega, hj, hv⟩
    · exact ⟨k, Nat.lt_succ_self k, hk, hv⟩

/-- Disjointness of `prefixVerts H k` and `suffixVerts H k`. -/
theorem disjoint_prefix_suffix {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : List (Finset V)} (hH : IsTreeBipartiteDecomp G H) (k : ℕ) :
    Disjoint (prefixVerts H k) (suffixVerts H k) := by
  rw [Finset.disjoint_left]
  intro v hpre hsuf
  obtain ⟨i, hik, hi, hvi⟩ := mem_prefixVerts.mp hpre
  obtain ⟨j, hkj, hj, hvj⟩ := mem_suffixVerts.mp hsuf
  exact Finset.disjoint_left.mp (hH.disjoint_getElem hi hj (by omega)) hvi hvj

/-- Every vertex in a connected component `S` reached from a visited root is marked visited. -/
theorem all_vis_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hconn : (G.induce (S : Set (Fin n))).Connected) {vis : Vector Bool n}
    (hclosed : ∀ x ∈ S, vis[x] = true → ∀ y ∈ S, G.Adj x y → vis[y] = true)
    {r0 : Fin n} (hr0S : r0 ∈ S) (hr0_vis : vis[r0] = true) :
    ∀ w ∈ S, vis[w] = true := by
  intro w hwS
  obtain ⟨p⟩ := hconn ⟨r0, hr0S⟩ ⟨w, hwS⟩
  have hwalk : ∀ {a b : (S : Set (Fin n))} (q : (G.induce (S : Set (Fin n))).Walk a b),
      vis[a.1] = true → vis[b.1] = true := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj rest ih =>
      rename_i x y z
      intro hx
      exact ih (hclosed x.1 x.2 hx y.1 y.2 hadj)
  exact hwalk p hr0_vis

/-- Every vertex in a connected component `S` reached from an indexed vertex receives `some _`. -/
theorem all_some_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hconn : (G.induce (S : Set (Fin n))).Connected) {pidx : Vector (Option ℕ) n}
    (hclosed : ∀ x ∈ S, (pidx[x]).isSome = true → ∀ y ∈ S, G.Adj x y → (pidx[y]).isSome = true)
    {r0 : Fin n} (hr0S : r0 ∈ S) (hr0_some : (pidx[r0]).isSome = true) :
    ∀ w ∈ S, (pidx[w]).isSome = true := by
  intro w hwS
  obtain ⟨p⟩ := hconn ⟨r0, hr0S⟩ ⟨w, hwS⟩
  have hwalk : ∀ {a b : (S : Set (Fin n))} (q : (G.induce (S : Set (Fin n))).Walk a b),
      (pidx[a.1]).isSome = true → (pidx[b.1]).isSome = true := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj rest ih =>
      rename_i x y z
      intro hx
      exact ih (hclosed x.1 x.2 hx y.1 y.2 hadj)
  exact hwalk p hr0_some

/-- For an IOC tree block `S` with `|(edgesBetween G S T)| = 2` and root `r ∈ T` witnessing an odd
cycle in `G[insert r S]`, every cross-edge between `S` and `T` is incident to `r`, and
`findCrossEdges` returns a 2-element list `[(u₁, r), (u₂, r)]` with `u₁ ≠ u₂`. -/
theorem two_cross_edges_at_root {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (hacyc : (G.induce (S : Set (Fin n))).IsAcyclic)
    {r : Fin n} (hrT : r ∈ T)
    (hodd : HasOddCycle (G.induce ((insert r S : Finset (Fin n)) : Set (Fin n))))
    (hcard2 : (edgesBetween G S T).card = 2)
    {cross : List (Fin n × Fin n)} (hnd : cross.Nodup)
    (hcross : ∀ p : Fin n × Fin n, p ∈ cross ↔ p.1 ∈ S ∧ G.Adj p.1 p.2 ∧ p.2 ∈ T) :
    ∃ u₁ u₂ : Fin n,
      cross = [(u₁, r), (u₂, r)] ∧
      u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧ G.Adj u₁ r ∧ G.Adj u₂ r ∧
      (∀ u ∈ S, ∀ w ∈ T, G.Adj u w → w = r ∧ (u = u₁ ∨ u = u₂)) := by
  classical
  have hr_not_S : r ∉ S := fun h => Finset.disjoint_left.mp hdisj h hrT
  have htwo_nbrs : ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ G.Adj a r ∧ G.Adj b r := by
    obtain ⟨v₀, C, hC_cyc, _⟩ := hasOddCycle_iff.mp hodd
    let U : Finset (Fin n) := insert r S
    have hrU : r ∈ U := Finset.mem_insert_self r S
    have hr_mem : (⟨r, hrU⟩ : (U : Set (Fin n))) ∈ C.support := by
      by_contra hnot
      have hsub : ∀ z ∈ C.support, z.1 ∈ S := fun z hz => by
        rcases Finset.mem_insert.mp z.2 with hzr | hzS
        · have hzr' : z = ⟨r, hrU⟩ := Subtype.ext hzr
          exact absurd (hzr' ▸ hz) hnot
        · exact hzS
      have hwalk_lift : ∀ {x y : (U : Set (Fin n))} (w : (G.induce (U : Set (Fin n))).Walk x y)
          (hall : ∀ z ∈ w.support, z.1 ∈ S),
          ∃ w' : (G.induce (S : Set (Fin n))).Walk
            ⟨x.1, hall x w.start_mem_support⟩ ⟨y.1, hall y w.end_mem_support⟩,
            w'.length = w.length ∧
            w'.support.map Subtype.val = w.support.map Subtype.val ∧
            w'.edges.map (Sym2.map Subtype.val) = w.edges.map (Sym2.map Subtype.val) := by
        intro x y w
        induction w with
        | nil => intro hall; exact ⟨.nil, rfl, rfl, rfl⟩
        | @cons a1 a2 a3 hadj rest ih =>
          intro hall
          obtain ⟨w', hl, hs, he⟩ := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          exact ⟨.cons (show (G.induce (S : Set (Fin n))).Adj
              ⟨a1.1, hall a1 List.mem_cons_self⟩
              ⟨a2.1, hall a2 (List.mem_cons_of_mem _ rest.start_mem_support)⟩ from hadj) w',
            by simp [hl], by simp [hs], by simp [he]⟩
      obtain ⟨C', hl, hs, he⟩ := hwalk_lift C hsub
      have hne : C' ≠ SimpleGraph.Walk.nil := fun h => by
        have := congrArg SimpleGraph.Walk.length h
        rw [hl, SimpleGraph.Walk.length_nil] at this
        have := hC_cyc.three_le_length; omega
      have htail : C'.support.tail.Nodup := by
        have hmap : C'.support.tail.map Subtype.val = C.support.tail.map Subtype.val := by
          rw [List.map_tail, List.map_tail, hs]
        have hnd' : (C.support.tail.map Subtype.val).Nodup :=
          hC_cyc.support_nodup.map Subtype.val_injective
        rw [← hmap] at hnd'
        exact List.Nodup.of_map Subtype.val hnd'
      have htrail : C'.IsTrail := ⟨by
        have hnd' : (C.edges.map (Sym2.map Subtype.val)).Nodup :=
          hC_cyc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← he] at hnd'
        exact List.Nodup.of_map (Sym2.map Subtype.val) hnd'⟩
      exact hacyc C' ⟨⟨htrail, hne⟩, htail⟩
    let C' := C.rotate ⟨r, hrU⟩ hr_mem
    have hC'_cyc : C'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hr_mem).mpr hC_cyc
    have hlen3 : 3 ≤ C'.length := hC'_cyc.three_le_length
    cases hC'_eq : C' with
    | nil => simp [hC'_eq] at hlen3
    | cons h1 p1 =>
      rename_i a
      cases hp1_rev : p1.reverse with
      | nil =>
        have : p1.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hp1_rev; simpa using this
        simp [hC'_eq] at hlen3; omega
      | cons h2 p2 =>
        rename_i b
        let p : (G.induce (U : Set (Fin n))).Walk a b := p2.reverse
        have hp1_eq : p1 = p.concat h2.symm := by
          have := congrArg SimpleGraph.Walk.reverse hp1_rev
          simpa [p, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append] using this
        have hlen_eq : C'.length = p.length + 2 := by
          rw [hC'_eq, hp1_eq, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
        have hnd_tail : (p.support ++ [(⟨r, hrU⟩ : (U : Set (Fin n)))]).Nodup := by
          have hst : C'.support.tail = p.support ++ [(⟨r, hrU⟩ : (U : Set (Fin n)))] := by
            rw [hC'_eq, hp1_eq, SimpleGraph.Walk.support_cons, List.tail_cons,
              SimpleGraph.Walk.support_concat]
          rw [← hst]; exact hC'_cyc.support_nodup
        have hp_nd : p.support.Nodup := (List.nodup_append.mp hnd_tail).1
        have hr_not_p : (⟨r, hrU⟩ : (U : Set (Fin n))) ∉ p.support := fun hm =>
          (List.nodup_append.mp hnd_tail).2.2 ⟨r, hrU⟩ hm ⟨r, hrU⟩ List.mem_cons_self rfl
        have haS : a.1 ∈ S := by
          rcases Finset.mem_insert.mp a.2 with har | haS
          · have ha' : a = ⟨r, hrU⟩ := Subtype.ext har
            exact absurd (ha' ▸ p.start_mem_support) hr_not_p
          · exact haS
        have hbS : b.1 ∈ S := by
          rcases Finset.mem_insert.mp b.2 with hbr | hbS
          · have hb' : b = ⟨r, hrU⟩ := Subtype.ext hbr
            exact absurd (hb' ▸ p.end_mem_support) hr_not_p
          · exact hbS
        have hab_ne : a.1 ≠ b.1 := fun h => by
          have hab : a = b := Subtype.ext h
          cases hab
          have hp0 : p.length = 0 := by
            cases hp_eq : p with
            | nil => rfl
            | cons _ q =>
              rw [hp_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
              exact absurd q.end_mem_support hp_nd.1
          omega
        exact ⟨a.1, b.1, haS, hbS, hab_ne, h1.symm, h2.symm⟩
  obtain ⟨a, b, haS, hbS, hab, har, hbr⟩ := htwo_nbrs
  have he1 : s(a, r) ∈ edgesBetween G S T :=
    mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr har, a, haS, r, hrT, rfl⟩
  have he2 : s(b, r) ∈ edgesBetween G S T :=
    mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hbr, b, hbS, r, hrT, rfl⟩
  have hne_e : s(a, r) ≠ s(b, r) := fun heq => by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hr_not_S (h1 ▸ haS)
  have hE_eq : edgesBetween G S T = {s(a, r), s(b, r)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne_e, hcard2]
  have hcross_eq : ∀ p : Fin n × Fin n, p ∈ cross ↔ p = (a, r) ∨ p = (b, r) := by
    intro p
    rw [hcross]
    constructor
    · rintro ⟨hp1S, hadj, hp2T⟩
      have he : s(p.1, p.2) ∈ edgesBetween G S T :=
        mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1, hp1S, p.2, hp2T, rfl⟩
      rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with heq | heq
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact absurd (h2 ▸ haS) (fun h => Finset.disjoint_left.mp hdisj h hp2T)
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Prod.ext h1 h2)
        · exact absurd (h2 ▸ hbS) (fun h => Finset.disjoint_left.mp hdisj h hp2T)
    · rintro (rfl | rfl)
      · exact ⟨haS, har, hrT⟩
      · exact ⟨hbS, hbr, hrT⟩
  have hlen_cross : cross.length = 2 := by
    have hto : cross.toFinset = {(a, r), (b, r)} := by
      ext p; simp [hcross_eq]
    have hpair_ne : ((a, r) : Fin n × Fin n) ≠ (b, r) := fun h => hab (Prod.mk.inj h).1
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_pair hpair_ne]
  cases hc : cross with
  | nil => simp [hc] at hlen_cross
  | cons p1 rest1 =>
    cases hr1 : rest1 with
    | nil => simp [hc, hr1] at hlen_cross
    | cons p2 rest2 =>
      cases hr2 : rest2 with
      | cons _ _ => simp [hc, hr1, hr2] at hlen_cross
      | nil =>
        subst hc hr1 hr2
        have hp1_mem : p1 = (a, r) ∨ p1 = (b, r) := (hcross_eq p1).mp List.mem_cons_self
        have hp2_mem : p2 = (a, r) ∨ p2 = (b, r) :=
          (hcross_eq p2).mp (List.mem_cons_of_mem _ List.mem_cons_self)
        have hp12_ne : p1 ≠ p2 := fun h => by
          have := (List.nodup_cons.mp hnd).1
          exact this (h ▸ List.mem_cons_self)
        rcases hp1_mem with rfl | rfl <;> rcases hp2_mem with rfl | rfl
        · exact absurd rfl hp12_ne
        · refine ⟨a, b, rfl, haS, hbS, hab, har, hbr, fun u huS w hwT hadj => ?_⟩
          rcases (hcross_eq (u, w)).mp ((hcross (u, w)).mpr ⟨huS, hadj, hwT⟩) with h | h
          · exact ⟨(Prod.mk.inj h).2, Or.inl (Prod.mk.inj h).1⟩
          · exact ⟨(Prod.mk.inj h).2, Or.inr (Prod.mk.inj h).1⟩
        · refine ⟨b, a, rfl, hbS, haS, hab.symm, hbr, har, fun u huS w hwT hadj => ?_⟩
          rcases (hcross_eq (u, w)).mp ((hcross (u, w)).mpr ⟨huS, hadj, hwT⟩) with h | h
          · exact ⟨(Prod.mk.inj h).2, Or.inr (Prod.mk.inj h).1⟩
          · exact ⟨(Prod.mk.inj h).2, Or.inl (Prod.mk.inj h).1⟩
        · exact absurd rfl hp12_ne

/-- Telescoping characterization of maximum cuts in a connected even-cycle-free graph:
`cutSizeBool G c = |E(G)| - (H.length - 1)` iff every IOC block `k < H.length - 1` has at most
one monochromatic edge and the final tree `H[H.length - 1]` has zero monochromatic edges. -/
theorem cut_eq_sub_odd_iff_blocks {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H : List (Finset (Fin n))} (hH : IsTreeBipartiteDecomp G H)
    (rOf : (k : ℕ) → k + 1 < H.length → Fin n)
    (hr_suf : ∀ (k : ℕ) (hk : k + 1 < H.length), rOf k hk ∈ strictSuffixVerts H k)
    (hodd_b : ∀ (k : ℕ) (hk : k + 1 < H.length),
      HasOddCycle (G.induce ((insert (rOf k hk) (H[k]'(Nat.lt_of_succ_lt hk)) : Finset (Fin n)) :
        Set (Fin n))))
    (honly_b : ∀ (k : ℕ) (hk : k + 1 < H.length),
      ∀ u ∈ H[k]'(Nat.lt_of_succ_lt hk), ∀ w ∈ strictSuffixVerts H k, G.Adj u w → w = rOf k hk)
    (c : Fin n → Bool) :
    cutSizeBool G c = G.edgeFinset.card - (H.length - 1) ↔
      (∀ (k : ℕ) (hk : k + 1 < H.length),
        (uncutBlockEdges G (H[k]'(Nat.lt_of_succ_lt hk)) (rOf k hk) c).card ≤ 1) ∧
      uncutTreeEdges G
        (H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil) Nat.one_pos)) c = ∅ := by
  classical
  have hpos : 0 < H.length := List.length_pos_of_ne_nil hH.ne_nil
  let t := H.length - 1
  have ht_lt : t < H.length := Nat.sub_lt hpos Nat.one_pos
  let uncutAll : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter fun e =>
      e.lift ⟨fun x y => c x == c y, fun x y => by dsimp only; cases c x <;> cases c y <;> rfl⟩ =
        true
  have hcut_add : cutSizeBool G c + uncutAll.card = G.edgeFinset.card := by
    rw [cutSizeBool_eq_card_filter]
    have hdisj : Disjoint
        (G.edgeFinset.filter fun e =>
          e.lift ⟨fun u v => decide (c u ≠ c v), fun u v => by simp [ne_comm]⟩)
        uncutAll := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at h1
        simp only [uncutAll, Finset.mem_filter, Sym2.lift_mk, beq_iff_eq] at h2
        exact h1.2 h2.2
    have hunion :
        (G.edgeFinset.filter fun e =>
          e.lift ⟨fun u v => decide (c u ≠ c v), fun u v => by simp [ne_comm]⟩) ∪
        uncutAll = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [uncutAll, Finset.mem_union, Finset.mem_filter, Sym2.lift_mk,
          decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hxy : c x = c y
          · exact Or.inr ⟨h, hxy⟩
          · exact Or.inl ⟨h, hxy⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let blockFn : Fin t → Finset (Sym2 (Fin n)) := fun k =>
    uncutBlockEdges G (H[k.1]'(by omega)) (rOf k.1 (by omega)) c
  have hpair_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) blockFn := by
    intro k₁ _ k₂ _ hne
    change Disjoint (blockFn k₁) (blockFn k₂)
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk] at h1 h2
      have hmin : ∀ (a b : Fin t), a.1 < b.1 →
          ((x ∈ H[a.1]'(by omega) ∧ y ∈ H[a.1]'(by omega)) ∨
           (x ∈ H[a.1]'(by omega) ∧ y = rOf a.1 (by omega)) ∨
           (x = rOf a.1 (by omega) ∧ y ∈ H[a.1]'(by omega))) →
          ((x ∈ H[b.1]'(by omega) ∧ y ∈ H[b.1]'(by omega)) ∨
           (x ∈ H[b.1]'(by omega) ∧ y = rOf b.1 (by omega)) ∨
           (x = rOf b.1 (by omega) ∧ y ∈ H[b.1]'(by omega))) → False := by
        intro a b hab ha hb
        have hdisj_a : Disjoint (H[a.1]'(by omega)) (suffixVerts H b.1) := by
          rw [Finset.disjoint_left]
          intro v hva hvb
          obtain ⟨j, hbj, hj, hvj⟩ := mem_suffixVerts.mp hvb
          exact Finset.disjoint_left.mp (hH.disjoint_getElem (by omega) hj (by omega)) hva hvj
        have hx_sb : x ∈ suffixVerts H b.1 := by
          rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩
          · exact mem_suffixVerts.mpr ⟨b.1, le_rfl, by omega, h⟩
          · exact mem_suffixVerts.mpr ⟨b.1, le_rfl, by omega, h⟩
          · obtain ⟨j, hbj, hj, hvj⟩ := mem_strictSuffixVerts.mp (hr_suf b.1 (by omega))
            exact mem_suffixVerts.mpr ⟨j, by omega, hj, hvj⟩
        have hy_sb : y ∈ suffixVerts H b.1 := by
          rcases hb with ⟨_, h⟩ | ⟨_, rfl⟩ | ⟨_, h⟩
          · exact mem_suffixVerts.mpr ⟨b.1, le_rfl, by omega, h⟩
          · obtain ⟨j, hbj, hj, hvj⟩ := mem_strictSuffixVerts.mp (hr_suf b.1 (by omega))
            exact mem_suffixVerts.mpr ⟨j, by omega, hj, hvj⟩
          · exact mem_suffixVerts.mpr ⟨b.1, le_rfl, by omega, h⟩
        rcases ha with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy⟩
        · exact Finset.disjoint_left.mp hdisj_a hx hx_sb
        · exact Finset.disjoint_left.mp hdisj_a hx hx_sb
        · exact Finset.disjoint_left.mp hdisj_a hy hy_sb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hmin k₁ k₂ hlt h1.1.2 h2.1.2
      · exact hmin k₂ k₁ hgt h2.1.2 h1.1.2
  have hdisj_last : Disjoint (Finset.univ.biUnion blockFn) (uncutTreeEdges G (H[t]'ht_lt) c) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_biUnion] at h1
    obtain ⟨k, _, hk⟩ := h1
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk] at hk
      rw [mem_uncutTreeEdges_mk] at h2
      have hdisj_kt : Disjoint (H[k.1]'(by omega)) (H[t]'ht_lt) :=
        hH.disjoint_getElem (by omega) ht_lt (by omega)
      rcases hk.1.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy⟩
      · exact Finset.disjoint_left.mp hdisj_kt hx h2.2.1
      · exact Finset.disjoint_left.mp hdisj_kt hx h2.2.1
      · exact Finset.disjoint_left.mp hdisj_kt hy h2.2.2.1
  have hunion_uncut :
      Finset.univ.biUnion blockFn ∪ uncutTreeEdges G (H[t]'ht_lt) c = uncutAll := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mem_uncutTreeEdges_mk, uncutAll, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.lift_mk, beq_iff_eq]
      constructor
      · rintro (⟨k, hk⟩ | ⟨hadj, _, _, hcxy⟩)
        · rw [mem_uncutBlockEdges_mk, mem_blockEdges_mk] at hk
          exact ⟨hk.1.1, hk.2⟩
        · exact ⟨hadj, hcxy⟩
      · rintro ⟨hadj, hcxy⟩
        obtain ⟨Sx, hSx, hxSx⟩ := hH.cover x
        obtain ⟨Sy, hSy, hySy⟩ := hH.cover y
        obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hSx
        obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hSy
        rcases lt_trichotomy ix iy with hlt | heq | hgt
        · left
          have hix_t : ix < t := by omega
          have hy_suf : y ∈ strictSuffixVerts H ix :=
            mem_strictSuffixVerts.mpr ⟨iy, hlt, hiy, hySy⟩
          have hy_eq : y = rOf ix (by omega) := honly_b ix (by omega) x hxSx y hy_suf hadj
          exact ⟨⟨ix, hix_t⟩, mem_uncutBlockEdges_mk.mpr
            ⟨mem_blockEdges_mk.mpr ⟨hadj, Or.inr (Or.inl ⟨hxSx, hy_eq⟩)⟩, hcxy⟩⟩
        · subst heq
          by_cases hix_t : ix < t
          · left
            exact ⟨⟨ix, hix_t⟩, mem_uncutBlockEdges_mk.mpr
              ⟨mem_blockEdges_mk.mpr ⟨hadj, Or.inl ⟨hxSx, hySy⟩⟩, hcxy⟩⟩
          · right
            have hix_eq : ix = t := by omega
            subst hix_eq
            exact ⟨hadj, hxSx, hySy, hcxy⟩
        · left
          have hiy_t : iy < t := by omega
          have hx_suf : x ∈ strictSuffixVerts H iy :=
            mem_strictSuffixVerts.mpr ⟨ix, hgt, hix, hxSx⟩
          have hx_eq : x = rOf iy (by omega) := honly_b iy (by omega) y hySy x hx_suf hadj.symm
          exact ⟨⟨iy, hiy_t⟩, mem_uncutBlockEdges_mk.mpr
            ⟨mem_blockEdges_mk.mpr ⟨hadj, Or.inr (Or.inr ⟨hx_eq, hySy⟩)⟩, hcxy⟩⟩
  have hsum_card :
      uncutAll.card =
        (∑ k : Fin t, (blockFn k).card) + (uncutTreeEdges G (H[t]'ht_lt) c).card := by
    rw [← hunion_uncut, Finset.card_union_of_disjoint hdisj_last,
      Finset.card_biUnion hpair_disj]
  have hge_one : ∀ k : Fin t, 1 ≤ (blockFn k).card := by
    intro k
    obtain ⟨v₀, C, _, hC_odd⟩ := hasOddCycle_iff.mp (hodd_b k.1 (by omega))
    obtain ⟨a, b, _, hab_adj, hab_col⟩ :=
      exists_uncut_edge_of_odd_walk C hC_odd (fun z => c z.1)
    have hnot_both_r : ¬ (a.1 = rOf k.1 (by omega) ∧ b.1 = rOf k.1 (by omega)) := fun ⟨h1, h2⟩ =>
      G.ne_of_adj hab_adj (h1.trans h2.symm)
    have hcase : (a.1 ∈ H[k.1]'(by omega) ∧ b.1 ∈ H[k.1]'(by omega)) ∨
        (a.1 ∈ H[k.1]'(by omega) ∧ b.1 = rOf k.1 (by omega)) ∨
        (a.1 = rOf k.1 (by omega) ∧ b.1 ∈ H[k.1]'(by omega)) := by
      rcases Finset.mem_insert.mp a.2 with ha | ha <;>
        rcases Finset.mem_insert.mp b.2 with hb | hb
      · exact (hnot_both_r ⟨ha, hb⟩).elim
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inl ⟨ha, hb⟩
    have hmem : s(a.1, b.1) ∈ blockFn k :=
      mem_uncutBlockEdges_mk.mpr ⟨mem_blockEdges_mk.mpr ⟨hab_adj, hcase⟩, hab_col⟩
    exact Finset.card_pos.mpr ⟨s(a.1, b.1), hmem⟩
  have hsum_ge : t ≤ ∑ k : Fin t, (blockFn k).card := by
    calc t = ∑ _k : Fin t, 1 := by simp
      _ ≤ ∑ k : Fin t, (blockFn k).card := Finset.sum_le_sum fun k _ => hge_one k
  constructor
  · intro hcut
    have huncut_le : uncutAll.card ≤ t := by omega
    have hlast_zero : (uncutTreeEdges G (H[t]'ht_lt) c).card = 0 := by omega
    have hsum_eq : ∑ k : Fin t, (blockFn k).card = ∑ _k : Fin t, 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    refine ⟨fun k hk => ?_, Finset.card_eq_zero.mp hlast_zero⟩
    have hle1 : (blockFn ⟨k, by omega⟩).card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (blockFn ⟨k, by omega⟩).card := by omega
      have hrest : t - 1 ≤ ∑ j ∈ Finset.univ.erase (⟨k, by omega⟩ : Fin t), (blockFn j).card := by
        calc t - 1 = (Finset.univ.erase (⟨k, by omega⟩ : Fin t)).card := by simp
          _ = ∑ _j ∈ Finset.univ.erase (⟨k, by omega⟩ : Fin t), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun j _ => hge_one j
      have htot := Finset.add_sum_erase Finset.univ (fun j => (blockFn j).card)
        (Finset.mem_univ (⟨k, by omega⟩ : Fin t))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hsum_eq
      omega
    exact hle1
  · rintro ⟨hblocks, hlast_emp⟩
    have hsum_le : ∑ k : Fin t, (blockFn k).card ≤ t := by
      calc ∑ k : Fin t, (blockFn k).card ≤ ∑ _k : Fin t, 1 :=
            Finset.sum_le_sum fun k _ => hblocks k.1 (by omega)
        _ = t := by simp
    have huncut_eq : uncutAll.card = t := by
      rw [hsum_card, hlast_emp, Finset.card_empty]
      omega
    omega

end StructuralHelpers

section ForwardBackwardSpecs

/-- Soundness invariant carried by the forward pass for backward reconstruction on the first `k`
blocks. -/
def BackInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : List (Finset (Fin n))) (rOf : (i : ℕ) → i + 1 < H.length → Fin n)
    (fixed0 : Vector (Option Bool) n) (k : ℕ)
    (dep : Vector ℕ n) (pidx : Vector (Option ℕ) n)
    (fixed : Vector (Option Bool) n) (recsRev : List (BlockRec n)) : Prop :=
  ∀ (depF : Vector ℕ n) (pidxF : Vector (Option ℕ) n),
    (∀ v ∈ prefixVerts H k, depF[v] = dep[v] ∧ pidxF[v] = pidx[v]) →
    ∀ ans : Vector Bool n,
      (∀ v ∈ suffixVerts H k, ∀ cv, fixed[v] = some cv → ans[v] = cv) →
      let ans' := (listFoldM recsRev ans (colorBlockVerts depF pidxF)).ret
      (∀ v ∈ suffixVerts H k, ans'[v] = ans[v]) ∧
      (∀ (i : ℕ) (_ : i < k) (hii : i + 1 < H.length),
        (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii)
          (fun v => ans'[v])).card ≤ 1) ∧
      (∀ v ∈ prefixVerts H k, ∀ cv, fixed0[v] = some cv → ans'[v] = cv)

/-- Semantic unfolding of `BackInv`. -/
theorem backInv_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H : List (Finset (Fin n))} {rOf : (i : ℕ) → i + 1 < H.length → Fin n}
    {fixed0 : Vector (Option Bool) n} {k : ℕ}
    {dep : Vector ℕ n} {pidx : Vector (Option ℕ) n}
    {fixed : Vector (Option Bool) n} {recsRev : List (BlockRec n)} :
    BackInv G H rOf fixed0 k dep pidx fixed recsRev ↔
      ∀ (depF : Vector ℕ n) (pidxF : Vector (Option ℕ) n),
        (∀ v ∈ prefixVerts H k, depF[v] = dep[v] ∧ pidxF[v] = pidx[v]) →
        ∀ ans : Vector Bool n,
          (∀ v ∈ suffixVerts H k, ∀ cv, fixed[v] = some cv → ans[v] = cv) →
          let ans' := (listFoldM recsRev ans (colorBlockVerts depF pidxF)).ret
          (∀ v ∈ suffixVerts H k, ans'[v] = ans[v]) ∧
          (∀ (i : ℕ) (_ : i < k) (hii : i + 1 < H.length),
            (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii)
              (fun v => ans'[v])).card ≤ 1) ∧
          (∀ v ∈ prefixVerts H k, ∀ cv, fixed0[v] = some cv → ans'[v] = cv) :=
  Iff.rfl

private theorem ecfBlockFinishM_spec {n : ℕ} (st : ECFState n) (comp : TBDComp n)
    (dfs1 : TreeDFSState n) (L : ℕ) (pidx2 : Vector (Option ℕ) n)
    (bounds : BlockBounds) (r : Fin n) :
    (ecfBlockFinishM st comp dfs1 L pidx2 bounds r).ret =
      ecfBlockFinish st comp dfs1 L pidx2 bounds r ∧
    (ecfBlockFinishM st comp dfs1 L pidx2 bounds r).time ≤ 2 := by
  unfold ecfBlockFinishM ecfBlockFinish
  simp only [vget_bind]
  constructor
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem add_time_assoc (t0 t1 t2 t3 t4 t5 t6 : ℕ) (h6 : t6 ≤ 2) :
    t0 + (1 + (1 + (1 + (t1 + (1 + (t2 + (t3 + (t4 + (t5 + t6))))))))) ≤
    t0 + t1 + t2 + t3 + t4 + t5 + 6 := by
  omega

private theorem combine_step_time {t_tot t_cr t_d t_p t_i t_pr t_sc deg sum_c : ℕ}
    (hraw : t_tot ≤ t_cr + t_d + t_p + t_i + t_pr + t_sc + 6)
    (hcr : t_cr ≤ 2 * deg + 3 * sum_c + 1)
    (hgeom : t_d + t_p + t_i + t_pr ≤ 10 * deg + 12 * sum_c + 1)
    (hsc : t_sc ≤ 4 * sum_c + 1) (hpos : 1 ≤ sum_c) :
    t_tot ≤ 12 * deg + 34 * sum_c := by
  omega

private theorem ecfBlockStep_ret_time_when_ok {n : ℕ} (adj : Vector (List (Fin n)) n)
    (compId : Vector ℕ n) (st : ECFState n) (comp : TBDComp n) (k : ℕ) (u₁ u₂ r : Fin n)
    (hok : st.ok = true)
    (hcross : (findCrossEdges adj compId k comp.verts).ret = [(u₁, r), (u₂, r)]) :
    let dfs0 : TreeDFSState n :=
      ⟨st.dfs.vis.set u₁ true, st.dfs.dep.set u₁ 0, st.dfs.par.set u₁ u₁⟩
    let dfs1 := (treeDFSLoop adj compId k comp.verts.length dfs0 [u₁]).ret
    let L := dfs1.dep[u₂]
    let P := (extractPathLoop dfs1.par L u₂ [u₂]).ret
    let pidx1 := (initPathIdx st.pidx P).ret
    let pidx2 := (propagateIdxLoop adj compId k comp.verts.length pidx1 P).ret
    let bounds := (scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts).ret
    (ecfBlockStep adj compId st (comp, k)).ret =
      ecfBlockFinish st comp dfs1 L pidx2 bounds r ∧
    (ecfBlockStep adj compId st (comp, k)).time ≤
      (findCrossEdges adj compId k comp.verts).time +
      (treeDFSLoop adj compId k comp.verts.length dfs0 [u₁]).time +
      (extractPathLoop dfs1.par L u₂ [u₂]).time +
      (initPathIdx st.pidx P).time +
      (propagateIdxLoop adj compId k comp.verts.length pidx1 P).time +
      (scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts).time + 6 := by
  unfold ecfBlockStep
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
  have hmatch :
      (match (findCrossEdges adj compId k comp.verts).ret with
       | (a, c) :: (b, _) :: _ => do
         let vis0 ← vset st.dfs.vis a true
         let dep0 ← vset st.dfs.dep a 0
         let par0 ← vset st.dfs.par a a
         let dfs1 ← treeDFSLoop adj compId k comp.verts.length ⟨vis0, dep0, par0⟩ [a]
         let du₂ ← vget dfs1.dep b
         let path ← extractPathLoop dfs1.par du₂ b [b]
         let pidx1 ← initPathIdx st.pidx path
         let pidx2 ← propagateIdxLoop adj compId k comp.verts.length pidx1 path
         let bounds ← scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts
         ecfBlockFinishM st comp dfs1 du₂ pidx2 bounds c
       | _ => pure { st with ok := false }) =
      (do
        let vis0 ← vset st.dfs.vis u₁ true
        let dep0 ← vset st.dfs.dep u₁ 0
        let par0 ← vset st.dfs.par u₁ u₁
        let dfs1 ← treeDFSLoop adj compId k comp.verts.length ⟨vis0, dep0, par0⟩ [u₁]
        let du₂ ← vget dfs1.dep u₂
        let path ← extractPathLoop dfs1.par du₂ u₂ [u₂]
        let pidx1 ← initPathIdx st.pidx path
        let pidx2 ← propagateIdxLoop adj compId k comp.verts.length pidx1 path
        let bounds ← scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts
        ecfBlockFinishM st comp dfs1 du₂ pidx2 bounds r) := by
    rw [hcross]
  rw [hmatch]
  simp only [TimeM.ret_bind, TimeM.time_bind, vset_ret, vset_time, vget_bind]
  exact ⟨(ecfBlockFinishM_spec _ _ _ _ _ _ _).1,
    add_time_assoc _ _ _ _ _ _ _ (ecfBlockFinishM_spec _ _ _ _ _ _ _).2⟩

/-- Phase 1 of `ecfBlockStep`: runs `treeDFSLoop`, `extractPathLoop`, `initPathIdx`, and
`propagateIdxLoop` on block `k` and returns all geometric invariants on `dfs1`, `P`, and `pidx2`. -/
private theorem ecfBlockStep_geom {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjList G) (compId : Vector ℕ n) (k : ℕ) (S : Finset (Fin n)) (verts : List (Fin n))
    (hS_eq : S = verts.toFinset) (hnd_c : verts.Nodup)
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ S)
    (htreeS : (G.induce (S : Set (Fin n))).IsTree)
    (r u₁ u₂ : Fin n) (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (honly_r : ∀ v ∈ S, G.Adj v r → v = u₁ ∨ v = u₂)
    (hodd_r : HasOddCycle (G.induce ((insert r S : Finset (Fin n)) : Set (Fin n))))
    (dfs_in : TreeDFSState n) (pidx_in : Vector (Option ℕ) n)
    (hvis_clean : ∀ v ∈ S, dfs_in.vis[v] = false)
    (hpidx_clean : ∀ v ∈ S, pidx_in[v] = none) :
    let dfs0 : TreeDFSState n :=
      ⟨dfs_in.vis.set u₁ true, dfs_in.dep.set u₁ 0, dfs_in.par.set u₁ u₁⟩
    let dfs1 := (treeDFSLoop A.adj compId k verts.length dfs0 [u₁]).ret
    let L := dfs1.dep[u₂]
    let P := (extractPathLoop dfs1.par L u₂ [u₂]).ret
    let pidx1 := (initPathIdx pidx_in P).ret
    let pidx2 := (propagateIdxLoop A.adj compId k verts.length pidx1 P).ret
    (∀ v : Fin n, v ∉ S →
      dfs1.vis[v] = dfs_in.vis[v] ∧ dfs1.dep[v] = dfs_in.dep[v] ∧ pidx2[v] = pidx_in[v]) ∧
    (∀ w ∈ S,
      (w = u₁ ∧ dfs1.dep[w] = 0 ∧ dfs1.par[w] = u₁) ∨
      (w ≠ u₁ ∧ dfs1.par[w] ∈ S ∧ G.Adj dfs1.par[w] w ∧
        dfs1.dep[w] = dfs1.dep[dfs1.par[w]] + 1)) ∧
    Odd L ∧
    L + 1 ≤ S.card ∧
    ∃ hP : IsTreePath G S u₁ dfs1.dep L u₂ P,
      (∀ (j : ℕ) (hj : j ≤ L),
        pidx2[P[j]'(Nat.lt_of_le_of_lt hj (isTreePath_iff.mp hP).1)] = some j) ∧
      (∀ (w : Fin n) (hwS : w ∈ S), ∃ (j : ℕ) (hj : j ≤ L),
        pidx2[w] = some j ∧
        ∃ q : (G.induce (S : Set (Fin n))).Walk
            ⟨P[j]'(Nat.lt_of_le_of_lt hj (isTreePath_iff.mp hP).1),
              ((isTreePath_iff.mp hP).2.1 j hj).1⟩ ⟨w, hwS⟩,
          ∀ e ∈ q.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L (isTreePath_iff.mp hP).1) ∧
      (∀ v ∈ verts, (pidx2[v]).getD 0 ≤ L) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
        s(x, y) ∉ pathEdgeSet P L (isTreePath_iff.mp hP).1 →
        (pidx2[x]).getD 0 = (pidx2[y]).getD 0) ∧
      (treeDFSLoop A.adj compId k verts.length dfs0 [u₁]).time +
        (extractPathLoop dfs1.par L u₂ [u₂]).time +
        (initPathIdx pidx_in P).time +
        (propagateIdxLoop A.adj compId k verts.length pidx1 P).time ≤
        10 * (∑ v ∈ S, (A.adj[v]).length) + 12 * S.card + 1 := by
  classical
  have hcard_S : verts.length = S.card := by rw [hS_eq, List.toFinset_card_of_nodup hnd_c]
  have hv_mem : ∀ v, v ∈ verts ↔ v ∈ S := fun v => by rw [hS_eq, List.mem_toFinset]
  let dfs0 : TreeDFSState n :=
    ⟨dfs_in.vis.set u₁ true, dfs_in.dep.set u₁ 0, dfs_in.par.set u₁ u₁⟩
  have hrem_dfs0 : (treeRemSet S dfs0.vis [u₁]).card ≤ verts.length := by
    rw [hcard_S]; exact Finset.card_le_card fun w hw => (mem_treeRemSet.mp hw).1
  have hpar_dfs0 : TreeParInv G S u₁ dfs0 := by
    rw [treeParInv_iff]
    intro w hwS hwv
    by_cases hwu : w = u₁
    · subst hwu
      exact Or.inl ⟨rfl, vec_get_set_eq dfs_in.dep w 0, vec_get_set_eq dfs_in.par w w⟩
    · rw [vec_get_set_ne _ hwu, hvis_clean w hwS] at hwv; cases hwv
  have hfront_dfs0 : ∀ x ∈ S, dfs0.vis[x] = true → x ∉ [u₁] →
      ∀ y ∈ S, G.Adj x y → dfs0.vis[y] = true := by
    intro x hxS hxv hx_not
    have hne : x ≠ u₁ := fun h => hx_not (h ▸ List.mem_cons_self)
    rw [vec_get_set_ne _ hne, hvis_clean x hxS] at hxv; cases hxv
  obtain ⟨hd1_out, hd1_mon, hd1_par, hd1_closed, hd1_t⟩ :=
    treeDFSLoop_spec A compId k S u₁ hcid verts.length dfs0 [u₁]
      hrem_dfs0 (vec_get_set_eq dfs_in.vis u₁ true) (List.nodup_singleton u₁)
      (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact ⟨hu₁S, vec_get_set_eq _ _ _⟩)
      hpar_dfs0 hfront_dfs0
  set dfs1 := (treeDFSLoop A.adj compId k verts.length dfs0 [u₁]).ret
  have hd1_all_vis : ∀ w ∈ S, dfs1.vis[w] = true :=
    all_vis_of_connected htreeS.1 hd1_closed hu₁S
      (hd1_mon u₁ (vec_get_set_eq dfs_in.vis u₁ true)).1
  have htree_d1 : ∀ w ∈ S,
      (w = u₁ ∧ dfs1.dep[w] = 0 ∧ dfs1.par[w] = u₁) ∨
      (w ≠ u₁ ∧ dfs1.par[w] ∈ S ∧ G.Adj dfs1.par[w] w ∧ dfs1.dep[w] = dfs1.dep[dfs1.par[w]] + 1) :=
    fun w hwS => by
      rcases (treeParInv_iff.mp hd1_par) w hwS (hd1_all_vis w hwS) with h | ⟨h1, h2, _, h4, h5⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h4, h5⟩
  have hodd_L : Odd dfs1.dep[u₂] :=
    (odd_dep_of_ioc_two_cross htreeS.2 hu₁S hu₂S honly_r hodd_r htree_d1).2
  let L := dfs1.dep[u₂]
  obtain ⟨hP_tree, hP_t⟩ := extractPathLoop_spec S u₁ dfs1.dep dfs1.par htree_d1 L u₂ [] hu₂S rfl
  set P := (extractPathLoop dfs1.par L u₂ [u₂]).ret
  have hP_len : P.length = L + 1 := by
    simpa [P] using extractPathLoop_length dfs1.par L u₂ [u₂]
  have hP' := isTreePath_iff.mp hP_tree
  have hP_nd : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hdi := (hP'.2.1 i.1 (by omega)).2
    have hdj := (hP'.2.1 j.1 (by omega)).2
    have hdeq : dfs1.dep[P[i.1]'i.2] = dfs1.dep[P[j.1]'j.2] := vec_get_congr dfs1.dep heq
    exact Fin.ext (by omega)
  have hP_sub_S : ∀ v ∈ P, v ∈ S := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (hP'.2.1 j (by omega)).1
  have hL_lt_S : L + 1 ≤ S.card := by
    have hsub : P.toFinset ⊆ S := fun v hv => hP_sub_S v (List.mem_toFinset.mp hv)
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hP_nd, hP_len] at this
  obtain ⟨hi1_out, hi1_P, hi1_t⟩ := initPathIdx_spec pidx_in P hP_nd
  set pidx1 := (initPathIdx pidx_in P).ret
  let R_walk : Fin n → ℕ → Prop := fun w j =>
    ∃ (hj : j ≤ L) (hwS : w ∈ S),
      ∃ q : (G.induce (S : Set (Fin n))).Walk
          ⟨P[j]'(by omega), (hP'.2.1 j hj).1⟩ ⟨w, hwS⟩,
        ∀ e ∈ q.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L hP'.1
  have hR_step : ∀ u w j, u ∈ S → w ∈ S → G.Adj u w → pidx1[w] = none → R_walk u j →
      R_walk w j := by
    rintro u w j huS hwS huw hpw ⟨hj, huS', q, hq⟩
    have hw_not_P : w ∉ P := fun hmem => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [hi1_P idx hidx] at hpw; cases hpw
    have hnot_pe : s(u, w) ∉ pathEdgeSet P L hP'.1 := by
      intro hmem
      obtain ⟨m, hm, heq⟩ := mem_pathEdgeSet.mp hmem
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hw_not_P (by rw [h2]; exact List.getElem_mem _)
      · exact hw_not_P (by rw [h2]; exact List.getElem_mem _)
    refine ⟨hj, hwS, q.concat (show (G.induce (S : Set (Fin n))).Adj ⟨u, huS'⟩ ⟨w, hwS⟩ from huw),
      fun e he => ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · exact hq e he
    · exact hnot_pe
  have hrem_pidx1 : (propRemSet S pidx1 P).card ≤ verts.length := by
    rw [hcard_S]; exact Finset.card_le_card fun w hw => (mem_propRemSet.mp hw).1
  have hstk_pidx1 : ∀ w ∈ P, w ∈ S ∧ (pidx1[w]).isSome = true := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨(hP'.2.1 j (by omega)).1, by rw [hi1_P j hj]; rfl⟩
  have hR_pidx1 : ∀ w ∈ S, ∀ j, pidx1[w] = some j → R_walk w j := by
    intro w hwS j hwj
    by_cases hwP : w ∈ P
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hwP
      have hjeq : some idx = some j := (hi1_P idx hidx).symm.trans hwj
      cases hjeq
      exact ⟨by omega, hwS, .nil, fun _ h => by simp at h⟩
    · rw [hi1_out w hwP, hpidx_clean w hwS] at hwj; cases hwj
  have hfront_pidx1 : ∀ x ∈ S, (pidx1[x]).isSome = true → x ∉ P →
      ∀ y ∈ S, G.Adj x y → (pidx1[y]).isSome = true := by
    intro x hxS hxs hx_not
    rw [hi1_out x hx_not, hpidx_clean x hxS] at hxs; cases hxs
  obtain ⟨hp2_out, hp2_mon, hp2_R, hp2_closed, hp2_t⟩ :=
    propagateIdxLoop_spec A compId k S hcid R_walk pidx1 hR_step
      verts.length pidx1 P hrem_pidx1 (fun _ _ => rfl) (fun _ _ h => h) hP_nd
      hstk_pidx1 hR_pidx1 hfront_pidx1
  set pidx2 := (propagateIdxLoop A.adj compId k verts.length pidx1 P).ret
  have hp2_all_some : ∀ w ∈ S, (pidx2[w]).isSome = true :=
    all_some_of_connected htreeS.1 hp2_closed hu₁S
      (by
        have h0 : pidx1[u₁] = some 0 :=
          (vec_get_congr pidx1 hP'.2.2.1.symm).trans (hi1_P 0 (by omega))
        rw [hp2_mon u₁ 0 h0]; rfl)
  have hp2_walk : ∀ (w : Fin n) (hwS : w ∈ S), ∃ (j : ℕ) (hj : j ≤ L),
      pidx2[w] = some j ∧
      ∃ q : (G.induce (S : Set (Fin n))).Walk
          ⟨P[j]'(by omega), (hP'.2.1 j hj).1⟩ ⟨w, hwS⟩,
        ∀ e ∈ q.edges, Sym2.map Subtype.val e ∉ pathEdgeSet P L hP'.1 := by
    intro w hwS
    obtain ⟨j, hj_eq⟩ := Option.isSome_iff_exists.mp (hp2_all_some w hwS)
    obtain ⟨hj_le, _, q, hq⟩ := hp2_R w hwS j hj_eq
    exact ⟨j, hj_le, hj_eq, q, hq⟩
  have htime_sum :
      (treeDFSLoop A.adj compId k verts.length dfs0 [u₁]).time +
        (extractPathLoop dfs1.par L u₂ [u₂]).time +
        (initPathIdx pidx_in P).time +
        (propagateIdxLoop A.adj compId k verts.length pidx1 P).time ≤
      10 * (∑ v ∈ S, (A.adj[v]).length) + 12 * S.card + 1 := by
    have ht1 : (treeDFSLoop A.adj compId k verts.length dfs0 [u₁]).time ≤
        6 * (∑ v ∈ S, (A.adj[v]).length) + 4 * S.card := by
      have h1 := hd1_t.trans (treeDFSPot_le A.adj S dfs0.vis [u₁])
      have h2 : ∑ v ∈ S, (6 * (A.adj[v]).length + 4) =
          6 * (∑ v ∈ S, (A.adj[v]).length) + 4 * S.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
      omega
    have ht4 : (propagateIdxLoop A.adj compId k verts.length pidx1 P).time ≤
        4 * (∑ v ∈ S, (A.adj[v]).length) + 4 * S.card := by
      have h1 := hp2_t.trans (propIdxPot_le A.adj S pidx1 P)
      have h2 : ∑ v ∈ S, (4 * (A.adj[v]).length + 4) =
          4 * (∑ v ∈ S, (A.adj[v]).length) + 4 * S.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
      omega
    omega
  refine ⟨fun v hv_not => ?_, htree_d1, hodd_L, hL_lt_S, hP_tree,
    fun j hj => hp2_mon _ j (hi1_P j (by rw [hP_len]; exact Nat.lt_succ_of_le hj)),
    hp2_walk, fun v hv => ?_, fun x hxS y hyS hxy hnotP => ?_, htime_sum⟩
  · have hvu₁ : v ≠ u₁ := fun h => hv_not (h ▸ hu₁S)
    have hvP : v ∉ P := fun h => hv_not (hP_sub_S v h)
    exact ⟨(hd1_out v hv_not).1.trans (vec_get_set_ne _ hvu₁ _),
      (hd1_out v hv_not).2.1.trans (vec_get_set_ne _ hvu₁ _),
      (hp2_out v hv_not).trans (hi1_out v hvP)⟩
  · obtain ⟨j, hj, hpw, _, _⟩ := hp2_walk v ((hv_mem v).mp hv)
    change (pidx2[v]).getD 0 ≤ L
    simp [hpw, hj]
  · obtain ⟨j₁, hj₁, hpx, q₁, hq₁⟩ := hp2_walk x hxS
    obtain ⟨j₂, hj₂, hpy, q₂, hq₂⟩ := hp2_walk y hyS
    have hgx : (pidx2[x]).getD 0 = j₁ := by simp [hpx]
    have hgy : (pidx2[y]).getD 0 = j₂ := by simp [hpy]
    rw [hgx, hgy]
    exact pidx_eq_of_adj_not_on_path htreeS.2 hP_tree hxS hyS hxy hnotP hj₁ hj₂ q₁ q₂ hq₁ hq₂

/-- Phase 2 of `ecfBlockStep`: updates `fixed` and `recsRev` via `ecfBlockFinish` on plain
abstract state variables (`dfs1`, `P`, `pidx2`), avoiding deep `let` expansion. -/
private theorem ecfBlockStep_finish_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {comps : List (TBDComp n)}
    (rOf : (i : ℕ) → i + 1 < (tbdFinsets comps).length → Fin n)
    (fixed0 : Vector (Option Bool) n) (k : ℕ)
    (st : ECFState n) (hok : st.ok = true)
    (comp : TBDComp n)
    (S : Finset (Fin n)) (hkH : k < (tbdFinsets comps).length)
    (hS : S = (tbdFinsets comps)[k]'hkH) (hcard_S : comp.verts.length = S.card)
    (hv_mem : ∀ v, v ∈ comp.verts ↔ v ∈ S)
    (hS_sub_suf : S ⊆ suffixVerts (tbdFinsets comps) k)
    (hsuf1_sub : suffixVerts (tbdFinsets comps) (k + 1) ⊆ suffixVerts (tbdFinsets comps) k)
    (hdisj_S_suf1 : Disjoint S (suffixVerts (tbdFinsets comps) (k + 1)))
    (hdisj_S_pre : Disjoint S (prefixVerts (tbdFinsets comps) k))
    (htreeS : (G.induce (S : Set (Fin n))).IsTree)
    (r u₁ u₂ : Fin n) (hk1H : k + 1 < (tbdFinsets comps).length) (hr_eq : r = rOf k hk1H)
    (hr_suf1 : r ∈ suffixVerts (tbdFinsets comps) (k + 1)) (hr_not_S : r ∉ S)
    (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S) (hu_ne : u₁ ≠ u₂)
    (hadj₁ : G.Adj u₁ r) (hadj₂ : G.Adj u₂ r)
    (honly_r : ∀ v ∈ S, G.Adj v r → v = u₁ ∨ v = u₂)
    (dfs1 : TreeDFSState n) (pidx2 : Vector (Option ℕ) n) (P : List (Fin n))
    (hg_out : ∀ v : Fin n, v ∉ S →
      dfs1.vis[v.val]'v.isLt = st.dfs.vis[v.val]'v.isLt ∧
      dfs1.dep[v.val]'v.isLt = st.dfs.dep[v.val]'v.isLt ∧
      pidx2[v.val]'v.isLt = st.pidx[v.val]'v.isLt)
    (htree_d1 : ∀ w ∈ S,
      (w = u₁ ∧ dfs1.dep[w.val]'w.isLt = 0 ∧ dfs1.par[w.val]'w.isLt = u₁) ∨
      (w ≠ u₁ ∧ dfs1.par[w.val]'w.isLt ∈ S ∧ G.Adj (dfs1.par[w.val]'w.isLt) w ∧
        dfs1.dep[w.val]'w.isLt =
          dfs1.dep[(dfs1.par[w.val]'w.isLt).val]'(dfs1.par[w.val]'w.isLt).isLt + 1))
    (hodd_L : Odd (dfs1.dep[u₂.val]'u₂.isLt))
    (hP_tree : IsTreePath G S u₁ dfs1.dep (dfs1.dep[u₂.val]'u₂.isLt) u₂ P)
    (hp2_path : ∀ (j : ℕ) (hj : j ≤ dfs1.dep[u₂.val]'u₂.isLt),
      let pj := P[j]'(Nat.lt_of_le_of_lt hj (isTreePath_iff.mp hP_tree).1)
      pidx2[pj.val]'pj.isLt = some j)
    (hp2_walk : ∀ (w : Fin n) (hwS : w ∈ S), ∃ (j : ℕ) (hj : j ≤ dfs1.dep[u₂.val]'u₂.isLt),
      pidx2[w.val]'w.isLt = some j ∧
      ∃ q : (G.induce (S : Set (Fin n))).Walk
          ⟨P[j]'(Nat.lt_of_le_of_lt hj (isTreePath_iff.mp hP_tree).1),
            ((isTreePath_iff.mp hP_tree).2.1 j hj).1⟩ ⟨w, hwS⟩,
        ∀ e ∈ q.edges,
          Sym2.map Subtype.val e ∉
            pathEdgeSet P (dfs1.dep[u₂.val]'u₂.isLt) (isTreePath_iff.mp hP_tree).1)
    (hp2_le : ∀ v ∈ comp.verts, (pidx2[v.val]'v.isLt).getD 0 ≤ dfs1.dep[u₂.val]'u₂.isLt)
    (hp2_eq_off : ∀ (x : Fin n), x ∈ S → ∀ (y : Fin n), y ∈ S → G.Adj x y →
      s(x, y) ∉ pathEdgeSet P (dfs1.dep[u₂.val]'u₂.isLt) (isTreePath_iff.mp hP_tree).1 →
      (pidx2[x.val]'x.isLt).getD 0 = (pidx2[y.val]'y.isLt).getD 0)
    (hvis_clean : ∀ v ∈ suffixVerts (tbdFinsets comps) k, st.dfs.vis[v.val]'v.isLt = false)
    (hpidx_clean : ∀ v ∈ suffixVerts (tbdFinsets comps) k, st.pidx[v.val]'v.isLt = none)
    (hfix_mono : ∀ v ∈ suffixVerts (tbdFinsets comps) k, ∀ cv,
      fixed0[v.val]'v.isLt = some cv → st.fixed[v.val]'v.isLt = some cv)
    (hcomp_inv : ∀ c : Fin n → Bool,
      (∀ (i : ℕ) (_ : i < k) (hii : i + 1 < (tbdFinsets comps).length),
        (uncutBlockEdges G ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤
          1) →
      (∀ v : Fin n, ∀ cv, fixed0[v.val]'v.isLt = some cv → c v = cv) →
      st.ok = true ∧ ∀ v ∈ suffixVerts (tbdFinsets comps) k, ∀ cv,
        st.fixed[v.val]'v.isLt = some cv → c v = cv)
    (hback_inv : st.ok = true →
      BackInv G (tbdFinsets comps) rOf fixed0 k st.dfs.dep st.pidx st.fixed st.recsRev)
    (st' : ECFState n)
    (hst' : st' = ecfBlockFinish st comp dfs1 (dfs1.dep[u₂.val]'u₂.isLt) pidx2
      (scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts).ret r) :
    let H := tbdFinsets comps
    (∀ v ∈ prefixVerts H k,
      st'.dfs.dep[v.val]'v.isLt = st.dfs.dep[v.val]'v.isLt ∧
      st'.pidx[v.val]'v.isLt = st.pidx[v.val]'v.isLt) ∧
    (∀ v ∈ suffixVerts H (k + 1), st'.dfs.vis[v.val]'v.isLt = false) ∧
    (∀ v ∈ suffixVerts H (k + 1), st'.pidx[v.val]'v.isLt = none) ∧
    (∀ v ∈ suffixVerts H (k + 1), ∀ cv,
      fixed0[v.val]'v.isLt = some cv → st'.fixed[v.val]'v.isLt = some cv) ∧
    (∀ c : Fin n → Bool,
      (∀ (i : ℕ) (_ : i < k + 1) (hii : i + 1 < H.length),
        (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤ 1) →
      (∀ v : Fin n, ∀ cv, fixed0[v.val]'v.isLt = some cv → c v = cv) →
      st'.ok = true ∧ ∀ v ∈ suffixVerts H (k + 1), ∀ cv,
        st'.fixed[v.val]'v.isLt = some cv → c v = cv) ∧
    (st'.ok = true → BackInv G H rOf fixed0 (k + 1) st'.dfs.dep st'.pidx st'.fixed st'.recsRev) ∧
    (st'.recsRev.map (fun r => r.verts.length)).sum ≤
      (st.recsRev.map (fun r => r.verts.length)).sum + S.card ∧
    st'.recsRev.length ≤ st.recsRev.length + 1 := by
  subst hst'
  let H := tbdFinsets comps
  let L := dfs1.dep[u₂.val]'u₂.isLt
  set bounds := (scanBlockBounds dfs1.dep pidx2 st.fixed comp.verts).ret
  let okT := optLt bounds.maxT bounds.minF
  let okF := optLt bounds.maxF bounds.minT
  let sT := bounds.minF.getD (L + 1)
  let sF := bounds.minT.getD (L + 1)
  let fr := st.fixed[r.val]'r.isLt
  let canT := okT && (fr != some false)
  let canF := okF && (fr != some true)
  have hpre_pres : ∀ v ∈ prefixVerts H k, dfs1.dep[v] = st.dfs.dep[v] ∧ pidx2[v] = st.pidx[v] :=
    fun v hvp =>
      let h := hg_out v fun hS' => Finset.disjoint_left.mp hdisj_S_pre hS' hvp
      ⟨h.2.1, h.2.2⟩
  have hsuf_vis : ∀ v ∈ suffixVerts H (k + 1), dfs1.vis[v] = false := fun v hv =>
    (hg_out v fun hS' => Finset.disjoint_left.mp hdisj_S_suf1 hS' hv).1.trans
      (hvis_clean v (hsuf1_sub hv))
  have hsuf_pidx : ∀ v ∈ suffixVerts H (k + 1), pidx2[v] = none := fun v hv =>
    (hg_out v fun hS' => Finset.disjoint_left.mp hdisj_S_suf1 hS' hv).2.2.trans
      (hpidx_clean v (hsuf1_sub hv))
  have hcan_of_valid : ∀ c : Fin n → Bool,
      (∀ (i : ℕ) (_ : i < k + 1) (hii : i + 1 < H.length),
        (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤ 1) →
      (∀ v : Fin n, ∀ cv, fixed0[v] = some cv → c v = cv) →
      (c r = true → canT = true) ∧ (c r = false → canF = true) ∧
      (∀ v ∈ suffixVerts H k, ∀ cv, st.fixed[v] = some cv → c v = cv) := by
    intro c hc hcf
    have hfix_k := (hcomp_inv c (fun i hi hii => hc i (Nat.lt_succ_of_lt hi) hii) hcf).2
    have hfix_S : ∀ v ∈ S, ∀ cv, st.fixed[v] = some cv → c v = cv :=
      fun v hvS => hfix_k v (hS_sub_suf hvS)
    have hck : (uncutBlockEdges G S r c).card ≤ 1 := by
      have := hc k (Nat.lt_succ_self k) hk1H; rwa [← hS, ← hr_eq] at this
    have hopt := optLt_of_uncut_le_one htreeS.2 hr_not_S hu₁S hu₂S hadj₁ hadj₂ hu_ne
      hodd_L htree_d1 hP_tree hp2_walk hv_mem st.fixed c hck hfix_S
    refine ⟨fun hcr_t => ?_, fun hcr_f => ?_, hfix_k⟩
    · have hfr : fr ≠ some false := fun h => by
        have := hfix_k r (hsuf1_sub hr_suf1) false h; rw [hcr_t] at this; cases this
      have hokT : okT = true := hopt.1 hcr_t
      have hne : (fr != some false) = true := bne_iff_ne.mpr hfr
      simp [canT, hokT, hne]
    · have hfr : fr ≠ some true := fun h => by
        have := hfix_k r (hsuf1_sub hr_suf1) true h; rw [hcr_f] at this; cases this
      have hokF : okF = true := hopt.2 hcr_f
      have hne : (fr != some true) = true := bne_iff_ne.mpr hfr
      simp [canF, hokF, hne]
  dsimp only
  by_cases hbad : (!canT && !canF) = true
  · have hfin_eq : ecfBlockFinish st comp dfs1 L pidx2 bounds r =
        { st with dfs := dfs1, pidx := pidx2, ok := false } := by
      unfold ecfBlockFinish; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hbad h
    rw [hfin_eq]
    have hnotT : canT = false := by cases h1 : canT <;> simp [h1] at hbad ⊢
    have hnotF : canF = false := by cases h2 : canF <;> simp [h2] at hbad ⊢
    refine ⟨hpre_pres, hsuf_vis, hsuf_pidx, fun v hv => hfix_mono v (hsuf1_sub hv),
      fun c hc hcf => ?_, (fun h => by cases h), Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    obtain ⟨hT, hF, _⟩ := hcan_of_valid c hc hcf
    cases hcr : c r with
    | true => have := hT hcr; rw [hnotT] at this; cases this
    | false => have := hF hcr; rw [hnotF] at this; cases this
  · let fixed' :=
      if (canT && canF) = true then st.fixed
      else if canT = true then st.fixed.set r.val (some true) r.isLt
      else st.fixed.set r.val (some false) r.isLt
    have hfin_eq : ecfBlockFinish st comp dfs1 L pidx2 bounds r =
        ⟨dfs1, pidx2, fixed', ⟨r, comp.verts, sT, sF⟩ :: st.recsRev, true⟩ := by
      unfold ecfBlockFinish; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hbad
    rw [hfin_eq]
    have hfix'_ne : ∀ v : Fin n, v ≠ r → fixed'[v.val]'v.isLt = st.fixed[v.val]'v.isLt :=
      fun v hvr => by
        dsimp only [fixed']
        split_ifs
        · rfl
        · exact vec_get_set_ne st.fixed hvr _
        · exact vec_get_set_ne st.fixed hvr _
    have hfix'_r : ∀ b : Bool, (∀ cv, fixed'[r.val]'r.isLt = some cv → b = cv) →
        (∀ cv, st.fixed[r.val]'r.isLt = some cv → b = cv) ∧
        (if b then okT = true else okF = true) := by
      intro b hb
      dsimp only [fixed'] at hb
      cases hT : canT <;> cases hF : canF
      · simp [hT, hF] at hbad
      · simp only [hT, hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Vector.getElem_set_self] at hb
        have hbf : b = false := hb false rfl
        subst hbf
        have hF_and := (Bool.and_eq_true _ _).mp hF
        refine ⟨fun cv hcv => ?_, hF_and.1⟩
        cases cv with
        | false => rfl
        | true => exact absurd hcv (bne_iff_ne.mp hF_and.2)
      · simp only [hT, hF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Vector.getElem_set_self] at hb
        have hbt : b = true := hb true rfl
        subst hbt
        have hT_and := (Bool.and_eq_true _ _).mp hT
        refine ⟨fun cv hcv => ?_, hT_and.1⟩
        cases cv with
        | true => rfl
        | false => exact absurd hcv (bne_iff_ne.mp hT_and.2)
      · simp only [hT, hF, Bool.and_self, ↓reduceIte] at hb
        refine ⟨hb, ?_⟩
        cases b
        · exact (Bool.and_eq_true _ _).mp hF |>.1
        · exact (Bool.and_eq_true _ _).mp hT |>.1
    have hfix'_mono_suf1 : ∀ v ∈ suffixVerts H (k + 1), ∀ cv,
        fixed0[v.val]'v.isLt = some cv → fixed'[v.val]'v.isLt = some cv := by
      intro v hv cv hfv
      have hst_v := hfix_mono v (hsuf1_sub hv) cv hfv
      by_cases hvr : v = r
      · subst hvr
        dsimp only [fixed']
        cases hT : canT <;> cases hF : canF
        · simp [hT, hF] at hbad
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Vector.getElem_set_self]
          have hne : fr ≠ some true := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hF).2
          cases cv with
          | false => rfl
          | true => exact absurd hst_v hne
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Vector.getElem_set_self]
          have hne : fr ≠ some false := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hT).2
          cases cv with
          | true => rfl
          | false => exact absurd hst_v hne
        · simp only [Bool.and_self, ↓reduceIte]; exact hst_v
      · rw [hfix'_ne v hvr]; exact hst_v
    refine ⟨hpre_pres, hsuf_vis, hsuf_pidx, hfix'_mono_suf1, fun c hc hcf => ?_,
      fun _ => ?_, by simp [hcard_S]; omega, by simp⟩
    · obtain ⟨hT_c, hF_c, hfix_k⟩ := hcan_of_valid c hc hcf
      refine ⟨rfl, fun v hv cv hfv => ?_⟩
      by_cases hvr : v = r
      · subst hvr
        dsimp only [fixed'] at hfv
        cases hT : canT <;> cases hF : canF
        · simp [hT, hF] at hbad
        · simp only [hT, hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Vector.getElem_set_self, Option.some.injEq] at hfv
          subst hfv
          cases hcr : c v with
          | false => rfl
          | true => have := hT_c hcr; rw [hT] at this; cases this
        · simp only [hT, hF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Vector.getElem_set_self, Option.some.injEq] at hfv
          subst hfv
          cases hcr : c v with
          | true => rfl
          | false => have := hF_c hcr; rw [hF] at this; cases this
        · simp only [hT, hF, Bool.and_self, ↓reduceIte] at hfv
          exact hfix_k v (hsuf1_sub hv) cv hfv
      · rw [hfix'_ne v hvr] at hfv
        exact hfix_k v (hsuf1_sub hv) cv hfv
    · rw [backInv_iff]
      intro depF pidxF hF_pre ans hans_suf1
      let rec_k : BlockRec n := ⟨r, comp.verts, sT, sF⟩
      have hF_S : ∀ v ∈ S,
          depF[v.val]'v.isLt = dfs1.dep[v.val]'v.isLt ∧
          pidxF[v.val]'v.isLt = pidx2[v.val]'v.isLt := fun v hvS =>
        hF_pre v (by rw [prefixVerts_succ hkH, ← hS]; exact Finset.mem_union_right _ hvS)
      have hF_prek : ∀ v ∈ prefixVerts H k,
          depF[v.val]'v.isLt = st.dfs.dep[v.val]'v.isLt ∧
          pidxF[v.val]'v.isLt = st.pidx[v.val]'v.isLt :=
        fun v hvp =>
          let h1 := hF_pre v (by rw [prefixVerts_succ hkH]; exact Finset.mem_union_left _ hvp)
          let h2 := hpre_pres v hvp
          ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      have hcons_ret :
          (listFoldM (rec_k :: st.recsRev) ans (colorBlockVerts depF pidxF)).ret =
          (listFoldM st.recsRev (colorBlockVerts depF pidxF ans rec_k).ret
            (colorBlockVerts depF pidxF)).ret := by
        simp
      dsimp only
      rw [hcons_ret]
      obtain ⟨hcb_out, hcb_in, _⟩ := colorBlockVerts_spec depF pidxF ans rec_k
      set ans1 := (colorBlockVerts depF pidxF ans rec_k).ret
      have hans1_suf1 : ∀ v ∈ suffixVerts H (k + 1),
          ans1[v.val]'v.isLt = ans[v.val]'v.isLt := fun v hv =>
        hcb_out v fun hmem => Finset.disjoint_left.mp hdisj_S_suf1 ((hv_mem v).mp hmem) hv
      have hans1_r : ans1[r.val]'r.isLt = ans[r.val]'r.isLt := hans1_suf1 r hr_suf1
      have hok_b := hfix'_r (ans[r.val]'r.isLt) (hans_suf1 r hr_suf1)
      have hans1_S_step : ∀ v ∈ S,
          ans1[v.val]'v.isLt =
            if (if (pidx2[v.val]'v.isLt).getD 0 < (if ans[r.val]'r.isLt then sT else sF)
                then ans[r.val]'r.isLt else !(ans[r.val]'r.isLt))
            then (dfs1.dep[v.val]'v.isLt % 2 == 1) else !(dfs1.dep[v.val]'v.isLt % 2 == 1) := by
        intro v hvS
        have h1 : ans1[v.val]'v.isLt =
            if (if (pidxF[v.val]'v.isLt).getD 0 < (if ans[r.val]'r.isLt then sT else sF)
                then ans[r.val]'r.isLt else !(ans[r.val]'r.isLt))
            then (depF[v.val]'v.isLt % 2 == 1) else !(depF[v.val]'v.isLt % 2 == 1) :=
          hcb_in v ((hv_mem v).mpr hvS)
        rw [(hF_S v hvS).1, (hF_S v hvS).2] at h1
        exact h1
      have hs_and_fix :
          (if ans[r.val]'r.isLt then sT else sF) ≤ L + 1 ∧
          ∀ v ∈ S, ∀ cv, st.fixed[v.val]'v.isLt = some cv → ans1[v.val]'v.isLt = cv := by
        cases hbr : ans[r.val]'r.isLt with
        | true =>
          have hokT : okT = true := by simpa [hbr] using hok_b.2
          obtain ⟨hs_le, hag⟩ :=
            step_coloring_agrees_fixed_true dfs1.dep pidx2 st.fixed comp.verts L hp2_le hokT
          refine ⟨hs_le, fun v hvS cv hfv => ?_⟩
          rw [hans1_S_step v hvS, hbr]
          simpa using hag v ((hv_mem v).mpr hvS) cv hfv
        | false =>
          have hokF : okF = true := by simpa [hbr] using hok_b.2
          obtain ⟨hs_le, hag⟩ :=
            step_coloring_agrees_fixed_false dfs1.dep pidx2 st.fixed comp.verts L hp2_le hokF
          refine ⟨hs_le, fun v hvS cv hfv => ?_⟩
          rw [hans1_S_step v hvS, hbr]
          simpa using hag v ((hv_mem v).mpr hvS) cv hfv
      have hans1_sufk : ∀ v ∈ suffixVerts H k, ∀ cv,
          st.fixed[v.val]'v.isLt = some cv → ans1[v.val]'v.isLt = cv := by
        intro v hv cv hfv
        rw [suffixVerts_eq_union hkH, strictSuffixVerts_eq, ← hS, Finset.mem_union] at hv
        rcases hv with hvS | hv1
        · exact hs_and_fix.2 v hvS cv hfv
        · rw [hans1_suf1 v hv1]
          by_cases hvr : v = r
          · subst hvr; exact hok_b.1 cv hfv
          · exact hans_suf1 v hv1 cv ((hfix'_ne v hvr).trans hfv)
      obtain ⟨hb_suf, hb_blocks, hb_pre⟩ :=
        (backInv_iff.mp (hback_inv hok)) depF pidxF hF_prek ans1 hans1_sufk
      set ansF := (listFoldM st.recsRev ans1 (colorBlockVerts depF pidxF)).ret
      have hansF_S : ∀ v ∈ S, ansF[v.val]'v.isLt = ans1[v.val]'v.isLt :=
        fun v hvS => hb_suf v (hS_sub_suf hvS)
      have hansF_r : ansF[r.val]'r.isLt = ans[r.val]'r.isLt :=
        (hb_suf r (hsuf1_sub hr_suf1)).trans hans1_r
      refine ⟨fun v hv => (hb_suf v (hsuf1_sub hv)).trans (hans1_suf1 v hv),
        fun i hi hii => ?_, fun v hv cv hfv => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact hb_blocks i hlt hii
        · have hstep := step_coloring_uncut_le_one htreeS.2 hr_not_S hu₁S hu₂S honly_r hodd_L
            htree_d1 hP_tree hp2_path hp2_eq_off (ans[r.val]'r.isLt)
            (if ans[r.val]'r.isLt then sT else sF) hs_and_fix.1
            (fun v => ansF[v.val]'v.isLt) hansF_r
            (fun v hvS => (hansF_S v hvS).trans (hans1_S_step v hvS))
          rwa [← hS, ← hr_eq]
      · rw [prefixVerts_succ hkH, ← hS, Finset.mem_union] at hv
        rcases hv with hvp | hvS
        · exact hb_pre v hvp cv hfv
        · exact (hansF_S v hvS).trans
            (hs_and_fix.2 v hvS cv (hfix_mono v (hS_sub_suf hvS) cv hfv))

/-- Single-step specification of `ecfBlockStep` on IOC block `k < comps.length - 1`. -/
theorem ecfBlockStep_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) {comps : List (TBDComp n)} {compId : Vector ℕ n}
    (hH : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hcid : ∀ (i : ℕ) (hi : i < comps.length), ∀ v : Fin n,
      compId[v] = i ↔ v ∈ (tbdFinsets comps)[i]'(by simpa [tbdFinsets_length] using hi))
    (hnd_verts : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (rOf : (i : ℕ) → i + 1 < (tbdFinsets comps).length → Fin n)
    (hr_suf : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      rOf i hi ∈ strictSuffixVerts (tbdFinsets comps) i)
    (hodd_b : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      HasOddCycle (G.induce
        ((insert (rOf i hi) ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hi)) : Finset (Fin n)) :
          Set (Fin n))))
    (htree_b : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      (G.induce ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hi) : Set (Fin n))).IsTree)
    (hcard2_b : ∀ (i : ℕ) (hi : i + 1 < (tbdFinsets comps).length),
      (edgesBetween G ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hi))
        (strictSuffixVerts (tbdFinsets comps) i)).card = 2)
    (fixed0 : Vector (Option Bool) n)
    (k : ℕ) (hk : k + 1 < comps.length) (st : ECFState n)
    (hvis_clean : ∀ v ∈ suffixVerts (tbdFinsets comps) k, st.dfs.vis[v] = false)
    (hpidx_clean : ∀ v ∈ suffixVerts (tbdFinsets comps) k, st.pidx[v] = none)
    (hfix_mono : ∀ v ∈ suffixVerts (tbdFinsets comps) k, ∀ cv,
      fixed0[v] = some cv → st.fixed[v] = some cv)
    (hcomp_inv : ∀ c : Fin n → Bool,
      (∀ (i : ℕ) (_ : i < k) (hii : i + 1 < (tbdFinsets comps).length),
        (uncutBlockEdges G ((tbdFinsets comps)[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤
          1) →
      (∀ v : Fin n, ∀ cv, fixed0[v] = some cv → c v = cv) →
      st.ok = true ∧ ∀ v ∈ suffixVerts (tbdFinsets comps) k, ∀ cv, st.fixed[v] = some cv → c v = cv)
    (hback_inv : st.ok = true →
      BackInv G (tbdFinsets comps) rOf fixed0 k st.dfs.dep st.pidx st.fixed st.recsRev) :
    let H := tbdFinsets comps
    let comp := comps[k]'(Nat.lt_of_succ_lt hk)
    let S := H[k]'(by rw [tbdFinsets_length]; omega)
    let st' := (ecfBlockStep A.adj compId st (comp, k)).ret
    (∀ v ∈ prefixVerts H k, st'.dfs.dep[v] = st.dfs.dep[v] ∧ st'.pidx[v] = st.pidx[v]) ∧
    (∀ v ∈ suffixVerts H (k + 1), st'.dfs.vis[v] = false) ∧
    (∀ v ∈ suffixVerts H (k + 1), st'.pidx[v] = none) ∧
    (∀ v ∈ suffixVerts H (k + 1), ∀ cv, fixed0[v] = some cv → st'.fixed[v] = some cv) ∧
    (∀ c : Fin n → Bool,
      (∀ (i : ℕ) (_ : i < k + 1) (hii : i + 1 < H.length),
        (uncutBlockEdges G (H[i]'(Nat.lt_of_succ_lt hii)) (rOf i hii) c).card ≤ 1) →
      (∀ v : Fin n, ∀ cv, fixed0[v] = some cv → c v = cv) →
      st'.ok = true ∧ ∀ v ∈ suffixVerts H (k + 1), ∀ cv, st'.fixed[v] = some cv → c v = cv) ∧
    (st'.ok = true → BackInv G H rOf fixed0 (k + 1) st'.dfs.dep st'.pidx st'.fixed st'.recsRev) ∧
    (st'.recsRev.map (fun r => r.verts.length)).sum ≤
      (st.recsRev.map (fun r => r.verts.length)).sum + S.card ∧
    st'.recsRev.length ≤ st.recsRev.length + 1 ∧
    (ecfBlockStep A.adj compId st (comp, k)).time ≤
      12 * (∑ v ∈ S, (A.adj[v]).length) + 34 * S.card := by
  let H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hk_lt : k < comps.length := Nat.lt_of_succ_lt hk
  have hkH : k < H.length := by omega
  have hk1H : k + 1 < H.length := by omega
  let comp := comps[k]'hk_lt
  let S := H[k]'hkH
  have hS_eq : S = comp.verts.toFinset := tbdFinsets_getElem comps k hkH
  have hnd_c : comp.verts.Nodup := (hnd_verts comp (List.getElem_mem hk_lt)).1
  have hne_c : comp.verts ≠ [] := (hnd_verts comp (List.getElem_mem hk_lt)).2
  have hcard_S : comp.verts.length = S.card := by
    rw [hS_eq, List.toFinset_card_of_nodup hnd_c]
  have hS_pos : 1 ≤ S.card := by
    rw [← hcard_S]; exact List.length_pos_of_ne_nil hne_c
  have hv_mem : ∀ v, v ∈ comp.verts ↔ v ∈ S := fun v => by rw [hS_eq, List.mem_toFinset]
  have hS_sub_suf : S ⊆ suffixVerts H k := fun v hv => mem_suffixVerts.mpr ⟨k, le_rfl, hkH, hv⟩
  have hsuf1_sub : suffixVerts H (k + 1) ⊆ suffixVerts H k := fun v hv => by
    obtain ⟨j, hj1, hj, hvj⟩ := mem_suffixVerts.mp hv
    exact mem_suffixVerts.mpr ⟨j, by omega, hj, hvj⟩
  have hdisj_S_suf1 : Disjoint S (suffixVerts H (k + 1)) := by
    rw [Finset.disjoint_left]
    intro v hvS hvs
    obtain ⟨j, hj1, hj, hvj⟩ := mem_suffixVerts.mp hvs
    exact Finset.disjoint_left.mp (hH.disjoint_getElem hkH hj (by omega)) hvS hvj
  have hdisj_S_pre : Disjoint S (prefixVerts H k) := by
    rw [Finset.disjoint_left]
    intro v hvS hvp
    obtain ⟨j, hjk, hj, hvj⟩ := mem_prefixVerts.mp hvp
    exact Finset.disjoint_left.mp (hH.disjoint_getElem hkH hj (by omega)) hvS hvj
  have hdisj_S_ssuf : Disjoint S (strictSuffixVerts H k) := by
    rw [strictSuffixVerts_eq]; exact hdisj_S_suf1
  cases hok : st.ok with
  | false =>
    have hret : (ecfBlockStep A.adj compId st (comp, k)).ret = st := by
      simp [ecfBlockStep, hok]
    have htime : (ecfBlockStep A.adj compId st (comp, k)).time = 0 := by
      simp [ecfBlockStep, hok]
    dsimp only
    rw [hret, htime]
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun v hv => hvis_clean v (hsuf1_sub hv),
      fun v hv => hpidx_clean v (hsuf1_sub hv), fun v hv => hfix_mono v (hsuf1_sub hv),
      fun c hc hcf => ?_, (fun h => by rw [hok] at h; cases h), Nat.le_add_right _ _,
      Nat.le_add_right _ _, Nat.zero_le _⟩
    have hbad := (hcomp_inv c (fun i hi hii => hc i (by omega) hii) hcf).1
    rw [hok] at hbad; cases hbad
  | true =>
    have hcid_gt : ∀ w : Fin n, k < compId[w] ↔ w ∈ strictSuffixVerts H k := by
      intro w
      obtain ⟨Sw, hSw, hwSw⟩ := hH.cover w
      obtain ⟨iw, hiw, rfl⟩ := List.mem_iff_getElem.mp hSw
      have hiw_c : iw < comps.length := by rw [← hlenH]; exact hiw
      have hcw : compId[w] = iw := (hcid iw hiw_c w).mpr hwSw
      rw [hcw, mem_strictSuffixVerts]
      constructor
      · intro hlt; exact ⟨iw, hlt, hiw, hwSw⟩
      · rintro ⟨j, hkj, hj, hwj⟩
        have heq : iw = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hH.disjoint_getElem hiw hj hne) hwSw hwj
        omega
    obtain ⟨hcr_nd, hcr_mem, hcr_t⟩ := findCrossEdges_spec A compId k comp.verts hnd_c
    have hcr_mem' : ∀ p : Fin n × Fin n, p ∈ (findCrossEdges A.adj compId k comp.verts).ret ↔
        p.1 ∈ S ∧ G.Adj p.1 p.2 ∧ p.2 ∈ strictSuffixVerts H k := fun p => by
      rw [hcr_mem, hv_mem, hcid_gt]
    let r := rOf k hk1H
    have hr_ssuf : r ∈ strictSuffixVerts H k := hr_suf k hk1H
    have hr_suf1 : r ∈ suffixVerts H (k + 1) := by rwa [← strictSuffixVerts_eq]
    have hr_not_S : r ∉ S := fun h => Finset.disjoint_left.mp hdisj_S_ssuf h hr_ssuf
    have htreeS := htree_b k hk1H
    obtain ⟨u₁, u₂, hcross_eq, hu₁S, hu₂S, hu_ne, hadj₁, hadj₂, honly_all⟩ :=
      two_cross_edges_at_root hdisj_S_ssuf htreeS.2 hr_ssuf (hodd_b k hk1H)
        (hcard2_b k hk1H) hcr_nd hcr_mem'
    have honly_r : ∀ v ∈ S, G.Adj v r → v = u₁ ∨ v = u₂ := fun v hvS hadj =>
      (honly_all v hvS r hr_ssuf hadj).2
    obtain ⟨hstep_ret, hstep_t_raw⟩ :=
      ecfBlockStep_ret_time_when_ok A.adj compId st comp k u₁ u₂ r hok hcross_eq
    obtain ⟨hg_out, htree_d1, hodd_L, _, hP_tree, hp2_path, hp2_walk, hp2_le, hp2_eq_off,
        hgeom_t⟩ :=
      ecfBlockStep_geom A compId k S comp.verts hS_eq hnd_c (hcid k hk_lt) htreeS r u₁ u₂
        hu₁S hu₂S honly_r (hodd_b k hk1H) st.dfs st.pidx
        (fun v hv => hvis_clean v (hS_sub_suf hv)) (fun v hv => hpidx_clean v (hS_sub_suf hv))
    let dfs0 : TreeDFSState n :=
      ⟨st.dfs.vis.set u₁.val true u₁.isLt, st.dfs.dep.set u₁.val 0 u₁.isLt,
       st.dfs.par.set u₁.val u₁ u₁.isLt⟩
    let dfs1 := (treeDFSLoop A.adj compId k comp.verts.length dfs0 [u₁]).ret
    let L := dfs1.dep[u₂.val]'u₂.isLt
    let P := (extractPathLoop dfs1.par L u₂ [u₂]).ret
    let pidx1 := (initPathIdx st.pidx P).ret
    let pidx2 := (propagateIdxLoop A.adj compId k comp.verts.length pidx1 P).ret
    have hscan_t := (scanBlockBounds_spec dfs1.dep pidx2 st.fixed comp.verts).2.2.2.2.2
    have hcr_t' : (findCrossEdges A.adj compId k comp.verts).time ≤
        2 * (∑ v ∈ S, (A.adj[v]).length) + 3 * S.card + 1 := by
      rw [← hS_eq, hcard_S] at hcr_t; exact hcr_t
    have hstep_time : (ecfBlockStep A.adj compId st (comp, k)).time ≤
        12 * (∑ v ∈ S, (A.adj[v]).length) + 34 * S.card :=
      combine_step_time hstep_t_raw hcr_t' hgeom_t (by rw [← hcard_S]; exact hscan_t) hS_pos
    have hfin := ecfBlockStep_finish_spec rOf fixed0 k st hok comp S hkH rfl
      hcard_S hv_mem hS_sub_suf hsuf1_sub hdisj_S_suf1 hdisj_S_pre htreeS r u₁ u₂ hk1H rfl
      hr_suf1 hr_not_S hu₁S hu₂S hu_ne hadj₁ hadj₂ honly_r dfs1 pidx2 P hg_out htree_d1 hodd_L
      hP_tree hp2_path hp2_walk hp2_le hp2_eq_off hvis_clean hpidx_clean hfix_mono hcomp_inv
      hback_inv (ecfBlockStep A.adj compId st (comp, k)).ret hstep_ret
    exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1,
      hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2, hstep_time⟩

end ForwardBackwardSpecs

end Papers.arxiv_2202_13727
