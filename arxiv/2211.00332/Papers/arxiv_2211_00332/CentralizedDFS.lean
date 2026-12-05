module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Inoue, Naoki Kitamura, Taisuke
   Izumi, Toshimitsu Masuzawa, "Computational Power of a Single Oblivious Mobile Agent in
   Two-Edge-Connected Graphs", arXiv:2211.00332, https://arxiv.org/abs/2211.00332. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00332.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Centralized DFS Process, ITC Extraction, and Uniqueness of `(lastin, lastout)`

Formalizes the centralized DFS process of Section 3.4 (lines 619–630) on a finite nontrivial
2-edge-connected port-numbered graph `(G, N)`, proving:

* Stack invariant preservation (`DfsInv`), 2-edge-connectivity non-backtracking past `t`, and
  termination at `s` in `3 ≤ M ≤ 2 * |V|^2` rounds (`dfs_terminates`).
* Characterization of `V_dfs`, `V_ITC`, and the resulting Information Transfer Cycle (ITC) of
  length `≥ 3` oriented consistently by `cld` and `par` (`dfs_final_itc`).
* Monotonicity of `dfsstat`, `par`, and `cld`, yielding Claim 1 (`clm:lastinout`):
  for any `0 < k₁ < k₂ < M` visiting the same node `u`, the `(lastin, lastout)` port pairs at
  steps `k₁` and `k₂` are distinct (`dfs_lastInOut_injective`).
-/

public section

namespace Papers.arxiv_2211_00332

open Cslib.Distributed.LocalGraph

/-- Per-node state tracked during the centralized DFS process. -/
@[ext]
structure DfsNodeState where
  /-- DFS status: `0` unvisited, `1` active on stack, `2` finished. -/
  dfsstat : Fin 3
  /-- Parent port in the DFS tree. -/
  par : ℕ
  /-- Latest probed child port counter. -/
  cld : ℕ
  /-- Latest entry port. -/
  lastin : ℕ
  /-- Latest outgoing port. -/
  lastout : ℕ

/-- Snapshot of the centralized DFS process. -/
@[ext]
structure DfsConfig (V : Type*) where
  /-- Current vertex of the search head. -/
  loc : V
  /-- Entry port at `loc`. -/
  entryPort : ℕ
  /-- Per-node DFS storage. -/
  node : V → DfsNodeState

/-- Initial blank node state before DFS starts. -/
@[expose] def dfsBlankNode : DfsNodeState where
  dfsstat := 0
  par := 0
  cld := 0
  lastin := 0
  lastout := 0

@[simp] theorem dfsBlankNode_dfsstat : dfsBlankNode.dfsstat = 0 := rfl
@[simp] theorem dfsBlankNode_par : dfsBlankNode.par = 0 := rfl
@[simp] theorem dfsBlankNode_cld : dfsBlankNode.cld = 0 := rfl
@[simp] theorem dfsBlankNode_lastin : dfsBlankNode.lastin = 0 := rfl
@[simp] theorem dfsBlankNode_lastout : dfsBlankNode.lastout = 0 := rfl

/-- Initial DFS configuration at root `s` before the first step. -/
@[expose] def dfsInit {V : Type*} (s : V) : DfsConfig V where
  loc := s
  entryPort := 0
  node := fun _ ↦ dfsBlankNode

@[simp] theorem dfsInit_loc {V : Type*} (s : V) : (dfsInit s).loc = s := rfl
@[simp] theorem dfsInit_entryPort {V : Type*} (s : V) : (dfsInit s).entryPort = 0 := rfl
@[simp] theorem dfsInit_node {V : Type*} (s u : V) : (dfsInit s).node u = dfsBlankNode := rfl

section PortUtils

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- If `portTarget N u p = w` and `portTarget N w q = u`, then `revPort N u p` has value `q`. -/
theorem revPort_val_of_targets {N : PortNumbering G} {u w : V}
    {p : Fin (G.degree u)} {q : Fin (G.degree w)}
    (h1 : portTarget N u p = w) (h2 : portTarget N w q = u) :
    (revPort N u p).val = q.val := by
  subst h1
  exact congrArg Fin.val (portTarget_injective N (portTarget N u p) (by
    rw [portTarget_revPort, h2]))

/-- If `portTarget N u p = w` and `(revPort N u p).val = q.val`, then `portTarget N w q = u`. -/
theorem portTarget_of_revPort_val {N : PortNumbering G} {u w : V}
    {p : Fin (G.degree u)} {q : Fin (G.degree w)}
    (h1 : portTarget N u p = w) (h2 : (revPort N u p).val = q.val) :
    portTarget N w q = u := by
  subst h1
  have hq : q = revPort N u p := Fin.ext h2.symm
  rw [hq, portTarget_revPort]

/-- Two ports at the same vertex reach the same neighbor iff their natural values are equal. -/
theorem portTarget_eq_portTarget_iff {N : PortNumbering G} {u : V}
    {p q : Fin (G.degree u)} :
    portTarget N u p = portTarget N u q ↔ p.val = q.val :=
  (portTarget_injective N u).eq_iff.trans Fin.ext_iff

/-- Two ports at `u` reaching the same vertex via `Fin` equality. -/
theorem portTarget_congr_val {N : PortNumbering G} {u : V}
    {p q : Fin (G.degree u)} (h : p.val = q.val) :
    portTarget N u p = portTarget N u q :=
  portTarget_eq_portTarget_iff.mpr h

/-- `revPort` depends only on the natural value of the port. -/
theorem revPort_val_congr {N : PortNumbering G} {u : V}
    {p q : Fin (G.degree u)} (h : p.val = q.val) :
    (revPort N u p).val = (revPort N u q).val := by
  have hpq : p = q := Fin.ext h
  subst hpq
  rfl

/-- Transport `portTarget` across equal vertices and equal port numbers. -/
theorem portTarget_eq_of_eq {N : PortNumbering G} {u₁ u₂ : V} (hu : u₁ = u₂)
    {p₁ p₂ : ℕ} (hp : p₁ = p₂) (h₁ : p₁ < G.degree u₁) (h₂ : p₂ < G.degree u₂) :
    portTarget N u₁ ⟨p₁, h₁⟩ = portTarget N u₂ ⟨p₂, h₂⟩ := by
  subst hu; subst hp; rfl

/-- Transport `(revPort ...).val` across equal vertices and equal port numbers. -/
theorem revPort_val_eq_of_eq {N : PortNumbering G} {u₁ u₂ : V} (hu : u₁ = u₂)
    {p₁ p₂ : ℕ} (hp : p₁ = p₂) (h₁ : p₁ < G.degree u₁) (h₂ : p₂ < G.degree u₂) :
    (revPort N u₁ ⟨p₁, h₁⟩).val = (revPort N u₂ ⟨p₂, h₂⟩).val := by
  subst hu; subst hp; rfl

end PortUtils

section DfsDefs

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Local DFS node update and outgoing port choice at node `u` of degree `d`, entering via `pIn`,
with root `s` and initial root port `p₀`. -/
@[expose] def dfsLocalStep (s : V) (p₀ : Fin (G.degree s)) (u : V) (d pIn : ℕ)
    (nu : DfsNodeState) : ℕ × DfsNodeState :=
  let nu1 := { nu with lastin := pIn }
  if u = s then
    let nu2 := { nu1 with dfsstat := 1, cld := p₀.val, lastout := p₀.val }
    (p₀.val, nu2)
  else if nu1.dfsstat = 0 then
    let nextP := if pIn = 0 then 1 else 0
    let nu2 := { nu1 with dfsstat := 1, par := pIn, cld := nextP, lastout := nextP }
    (nextP, nu2)
  else if nu1.dfsstat = 1 ∧ pIn = nu1.cld then
    let nextCld := if nu1.par = pIn + 1 then pIn + 2 else pIn + 1
    if nextCld < d then
      let nu2 := { nu1 with cld := nextCld, lastout := nextCld }
      (nextCld, nu2)
    else
      let nu2 := { nu1 with cld := nextCld, lastout := nu1.par, dfsstat := 2 }
      (nu1.par, nu2)
  else
    let nu2 := { nu1 with lastout := pIn }
    (pIn, nu2)

/-- One step of the centralized DFS process; remains stationary once `s` is revisited
(`loc = s ∧ dfsstat s ≠ 0`). -/
@[expose] def dfsOneStep (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (st : DfsConfig V) : DfsConfig V :=
  if st.loc = s ∧ (st.node s).dfsstat ≠ 0 then
    st
  else
    let res := dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc) st.entryPort (st.node st.loc)
    if h : res.1 < G.degree st.loc then
      let q : Fin (G.degree st.loc) := ⟨res.1, h⟩
      { loc := portTarget N st.loc q
        entryPort := (revPort N st.loc q).val
        node := Function.update st.node st.loc res.2 }
    else
      st

/-- Configuration of the centralized DFS after `k` steps. -/
@[expose] def dfsRun (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) (k : ℕ) :
    DfsConfig V :=
  (dfsOneStep N s p₀)^[k] (dfsInit s)

/-- Outgoing port chosen at step `k` of the centralized DFS. -/
@[expose] def dfsOutPort (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) (k : ℕ) : ℕ :=
  let st := dfsRun N s p₀ k
  (dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc) st.entryPort (st.node st.loc)).1

@[simp]
theorem dfsRun_zero (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    dfsRun N s p₀ 0 = dfsInit s := rfl

theorem dfsRun_succ (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) (k : ℕ) :
    dfsRun N s p₀ (k + 1) = dfsOneStep N s p₀ (dfsRun N s p₀ k) :=
  Function.iterate_succ_apply' (dfsOneStep N s p₀) k (dfsInit s)

theorem dfsLocalStep_of_root (s : V) (p₀ : Fin (G.degree s)) (d pIn : ℕ) (nu : DfsNodeState) :
    dfsLocalStep (G := G) s p₀ s d pIn nu =
      (p₀.val, { nu with lastin := pIn, dfsstat := 1, cld := p₀.val, lastout := p₀.val }) := by
  unfold dfsLocalStep; simp

theorem dfsLocalStep_of_zero (s : V) (p₀ : Fin (G.degree s)) {u : V} (d pIn : ℕ)
    {nu : DfsNodeState} (hne : u ≠ s) (h0 : nu.dfsstat = 0) :
    let nextP := if pIn = 0 then 1 else 0
    dfsLocalStep (G := G) s p₀ u d pIn nu =
      (nextP,
        { nu with lastin := pIn, dfsstat := 1, par := pIn, cld := nextP, lastout := nextP }) := by
  unfold dfsLocalStep; simp [hne, h0]

theorem dfsLocalStep_of_one_cld_lt (s : V) (p₀ : Fin (G.degree s)) {u : V} (d pIn : ℕ)
    {nu : DfsNodeState} (hne : u ≠ s) (h1 : nu.dfsstat = 1) (hcld : pIn = nu.cld)
    (hlt : (if nu.par = pIn + 1 then pIn + 2 else pIn + 1) < d) :
    let nextCld := if nu.par = pIn + 1 then pIn + 2 else pIn + 1
    dfsLocalStep (G := G) s p₀ u d pIn nu =
      (nextCld, { nu with lastin := pIn, cld := nextCld, lastout := nextCld }) := by
  subst hcld; unfold dfsLocalStep; simp [hne, h1, hlt]

theorem dfsLocalStep_of_one_cld_ge (s : V) (p₀ : Fin (G.degree s)) {u : V} (d pIn : ℕ)
    {nu : DfsNodeState} (hne : u ≠ s) (h1 : nu.dfsstat = 1) (hcld : pIn = nu.cld)
    (hge : ¬ (if nu.par = pIn + 1 then pIn + 2 else pIn + 1) < d) :
    let nextCld := if nu.par = pIn + 1 then pIn + 2 else pIn + 1
    dfsLocalStep (G := G) s p₀ u d pIn nu =
      (nu.par, { nu with lastin := pIn, cld := nextCld, lastout := nu.par, dfsstat := 2 }) := by
  subst hcld; unfold dfsLocalStep; simp [hne, h1, hge]

theorem dfsLocalStep_of_backtrack (s : V) (p₀ : Fin (G.degree s)) {u : V} (d pIn : ℕ)
    {nu : DfsNodeState} (hne : u ≠ s) (h0 : nu.dfsstat ≠ 0)
    (h1 : ¬ (nu.dfsstat = 1 ∧ pIn = nu.cld)) :
    dfsLocalStep (G := G) s p₀ u d pIn nu =
      (pIn, { nu with lastin := pIn, lastout := pIn }) := by
  unfold dfsLocalStep; simp [hne, h0, h1]

theorem dfsOneStep_of_valid (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {st : DfsConfig V} (hnot : ¬ (st.loc = s ∧ (st.node s).dfsstat ≠ 0))
    (hres : (dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc) st.entryPort
      (st.node st.loc)).1 < G.degree st.loc) :
    let res := dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc) st.entryPort (st.node st.loc)
    let q : Fin (G.degree st.loc) := ⟨res.1, hres⟩
    dfsOneStep N s p₀ st =
      { loc := portTarget N st.loc q, entryPort := (revPort N st.loc q).val,
        node := Function.update st.node st.loc res.2 } := by
  unfold dfsOneStep; simp [hnot, hres]

theorem dfsOneStep_node_ne (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (st : DfsConfig V) {w : V} (hw : w ≠ st.loc) :
    (dfsOneStep N s p₀ st).node w = st.node w := by
  unfold dfsOneStep; dsimp only; split_ifs
  · rfl
  · exact Function.update_of_ne hw _ _
  · rfl

theorem dfsOutPort_eq_fst (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) (k : ℕ) :
    dfsOutPort N s p₀ k =
      (dfsLocalStep (G := G) s p₀ (dfsRun N s p₀ k).loc (G.degree (dfsRun N s p₀ k).loc)
        (dfsRun N s p₀ k).entryPort ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc)).1 := rfl

/-- Clean unfolding of `dfsOneStep` given the local step result and port validity. -/
theorem dfsOneStep_eq_of_local {N : PortNumbering G} {s : V} {p₀ : Fin (G.degree s)}
    {st : DfsConfig V} (hnotstop : ¬ (st.loc = s ∧ (st.node s).dfsstat ≠ 0))
    {out : ℕ} {nu' : DfsNodeState}
    (hloc : dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc) st.entryPort (st.node st.loc) =
      (out, nu'))
    (hout : out < G.degree st.loc) :
    dfsOneStep N s p₀ st =
      { loc := portTarget N st.loc ⟨out, hout⟩
        entryPort := (revPort N st.loc ⟨out, hout⟩).val
        node := Function.update st.node st.loc nu' } := by
  unfold dfsOneStep
  simp only [hnotstop, ↓reduceIte]
  generalize hres : dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc)
    st.entryPort (st.node st.loc) = res
  rw [hloc] at hres
  subst hres
  simp only [hout, ↓reduceDIte]

end DfsDefs

/-! ### Core DFS stack invariant -/

section DfsInvariant

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Full state invariant for the centralized DFS process at every step `1 ≤ k ≤ M`,
parameterized by the active DFS stack `stack` (head = top of stack, last = `s`) and the arrival
mode `isModeB` (`false` = forward probe, `true` = return/backtrack to top of stack). -/
structure DfsInv (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (st : DfsConfig V) (stack : List V) (isModeB : Bool) : Prop where
  /-- Current entry port is a valid port of `st.loc`. -/
  entry_lt : st.entryPort < G.degree st.loc
  /-- Active DFS stack is nonempty. -/
  stack_ne : stack ≠ []
  /-- Vertices on the active DFS stack are pairwise distinct. -/
  stack_nodup : stack.Nodup
  /-- Bottom of the active DFS stack is the root `s`. -/
  stack_last : stack.getLast stack_ne = s
  /-- A vertex has `dfsstat = 1` iff it lies on the active DFS stack. -/
  active_iff : ∀ w, (st.node w).dfsstat = 1 ↔ w ∈ stack
  /-- Root `s` keeps `cld s = p₀`. -/
  s_cld : (st.node s).cld = p₀.val
  /-- Adjacent stack entries `(child, parent)` are linked mutually by `par` and `cld`. -/
  stack_links : ∀ (i : ℕ) (hi : i + 1 < stack.length),
    let c := stack[i]'(Nat.lt_of_succ_lt hi)
    let p := stack[i + 1]
    ∃ (hpc : (st.node c).par < G.degree c) (hcp : (st.node p).cld < G.degree p),
      portTarget N c ⟨(st.node c).par, hpc⟩ = p ∧
      portTarget N p ⟨(st.node p).cld, hcp⟩ = c
  /-- Every active non-root vertex has valid distinct `par` and `cld` ports. -/
  active_bounds : ∀ w ∈ stack, w ≠ s →
    (st.node w).par < G.degree w ∧ (st.node w).cld < G.degree w ∧
      (st.node w).cld ≠ (st.node w).par
  /-- Every non-parent port `< cld w` at an active non-root vertex leads to a visited non-`s`
  neighbor. -/
  active_probed : ∀ w ∈ stack, w ≠ s → ∀ (q : Fin (G.degree w)),
    q.val < (st.node w).cld → q.val ≠ (st.node w).par →
    (st.node (portTarget N w q)).dfsstat ≠ 0 ∧ portTarget N w q ≠ s
  /-- Every finished vertex is non-root, has valid `par`, and has `cld = degree`. -/
  finished_bounds : ∀ w, (st.node w).dfsstat = 2 →
    w ≠ s ∧ (st.node w).par < G.degree w ∧ (st.node w).cld = G.degree w
  /-- Every non-parent port at a finished vertex leads to a visited non-`s` neighbor. -/
  finished_probed : ∀ w, (st.node w).dfsstat = 2 → ∀ (q : Fin (G.degree w)),
    q.val ≠ (st.node w).par →
    (st.node (portTarget N w q)).dfsstat ≠ 0 ∧ portTarget N w q ≠ s
  /-- Every finished vertex's parent is either finished, has strictly advanced `cld`, or is the
  current Mode-B target just entered from `w`. -/
  finished_parent : ∀ w, (st.node w).dfsstat = 2 → ∀ (hp : (st.node w).par < G.degree w),
    let p := portTarget N w ⟨(st.node w).par, hp⟩
    (st.node p).dfsstat = 2 ∨
    ((st.node p).dfsstat = 1 ∧ (revPort N w ⟨(st.node w).par, hp⟩).val < (st.node p).cld) ∨
    (isModeB = true ∧ p = st.loc ∧
      w = portTarget N st.loc ⟨st.entryPort, entry_lt⟩ ∧
      (st.node p).dfsstat = 1 ∧ (revPort N w ⟨(st.node w).par, hp⟩).val = (st.node p).cld)
  /-- Only `t = portTarget N s p₀` can have `s` as its DFS parent. -/
  parent_s_eq_t : ∀ w, (st.node w).dfsstat ≠ 0 → w ≠ s → ∀ (hp : (st.node w).par < G.degree w),
    portTarget N w ⟨(st.node w).par, hp⟩ = s → w = portTarget N s p₀
  /-- Arrival mode specification (forward probe from stack head vs return/backtrack to head). -/
  mode_spec :
    let prev := portTarget N st.loc ⟨st.entryPort, entry_lt⟩
    let top := stack.head stack_ne
    if isModeB then
      st.loc = top ∧ st.loc ≠ s ∧ st.entryPort = (st.node st.loc).cld ∧
        prev ≠ s ∧ (st.node prev).dfsstat ≠ 0
    else
      prev = top ∧ (st.node top).cld = (revPort N st.loc ⟨st.entryPort, entry_lt⟩).val

private theorem head_eq_getElem_zero {α : Type*} (l : List α) (hl : l ≠ []) :
    l.head hl = l[0]'(List.length_pos_iff.mpr hl) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

private theorem nodup_getElem_ne {α : Type*} {l : List α} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i] ≠ l[j] := by
  intro heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)

private theorem fin3_eq_two_of_ne {x : Fin 3} (h0 : x ≠ 0) (h1 : x ≠ 1) : x = 2 := by
  have hlt := x.isLt
  have h0' : x.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have h1' : x.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  exact Fin.ext (by omega)

/-- In a 2-edge-connected graph, DFS can never have only `s` active while `t` is finished. -/
private theorem dfsInv_no_t_finished_of_singleton
    (hG : G.IsEdgeConnected 2) {N : PortNumbering G} {s : V} {p₀ : Fin (G.degree s)}
    {st : DfsConfig V}
    (hact : ∀ w, (st.node w).dfsstat = 1 → w = s)
    (hfb : ∀ w, (st.node w).dfsstat = 2 → w ≠ s ∧ (st.node w).par < G.degree w)
    (hfp : ∀ w, (st.node w).dfsstat = 2 → ∀ (q : Fin (G.degree w)),
      q.val ≠ (st.node w).par →
      (st.node (portTarget N w q)).dfsstat ≠ 0 ∧ portTarget N w q ≠ s)
    (hfpar : ∀ w, (st.node w).dfsstat = 2 → ∀ (hp : (st.node w).par < G.degree w),
      (st.node (portTarget N w ⟨(st.node w).par, hp⟩)).dfsstat ≠ 0)
    (hpars : ∀ w, (st.node w).dfsstat ≠ 0 → w ≠ s → ∀ (hp : (st.node w).par < G.degree w),
      portTarget N w ⟨(st.node w).par, hp⟩ = s → w = portTarget N s p₀)
    (ht2 : (st.node (portTarget N s p₀)).dfsstat = 2) : False := by
  set t := portTarget N s p₀
  have hreach : (G.deleteEdges {s(s, t)}).Reachable t s :=
    (SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hG) s(s, t) t s
  obtain ⟨walk⟩ := hreach
  have hclosed : ∀ (u v : V), (G.deleteEdges {s(s, t)}).Adj u v →
      (st.node u).dfsstat = 2 → (st.node v).dfsstat = 2 := by
    intro u v hadj hu2
    rw [SimpleGraph.deleteEdges_adj] at hadj
    obtain ⟨huv, hne_edge⟩ := hadj
    have hpar_lt := (hfb u hu2).2
    have hvs : v ≠ s := by
      rintro rfl
      have hut : u ≠ t := by
        rintro rfl
        exact hne_edge (Set.mem_singleton_iff.mpr Sym2.eq_swap)
      have hne_par : (portOfAdj N huv).val ≠ (st.node u).par := by
        intro hpeq
        have hp_s : portTarget N u ⟨(st.node u).par, hpar_lt⟩ = v := by
          rw [portTarget_congr_val hpeq.symm, portTarget_portOfAdj]
        exact hut (hpars u (by rw [hu2]; decide) (hfb u hu2).1 hpar_lt hp_s)
      have hns := (hfp u hu2 (portOfAdj N huv) hne_par).2
      rw [portTarget_portOfAdj] at hns
      exact hns rfl
    have hv_ne0 : (st.node v).dfsstat ≠ 0 := by
      by_cases hpar_eq : (portOfAdj N huv).val = (st.node u).par
      · have hp_v : portTarget N u ⟨(st.node u).par, hpar_lt⟩ = v := by
          rw [portTarget_congr_val hpar_eq.symm, portTarget_portOfAdj]
        rw [← hp_v]
        exact hfpar u hu2 hpar_lt
      · have hne0 := (hfp u hu2 (portOfAdj N huv) hpar_eq).1
        rwa [portTarget_portOfAdj] at hne0
    have hv_ne1 : (st.node v).dfsstat ≠ 1 := fun h1 ↦ hvs (hact v h1)
    exact fin3_eq_two_of_ne hv_ne0 hv_ne1
  have hwalk : ∀ {a b : V} (w : (G.deleteEdges {s(s, t)}).Walk a b),
      (st.node a).dfsstat = 2 → (st.node b).dfsstat = 2 := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hclosed _ _ hadj ha)
  exact (hfb s (hwalk walk ht2)).1 rfl

/-- In Mode F at a visited non-root vertex `u`, the entry port is neither `par u` nor (when
`dfsstat u = 1`) `cld u`. -/
theorem dfsInv_modeF_old_ports {N : PortNumbering G} {s : V} {p₀ : Fin (G.degree s)}
    {st : DfsConfig V} {stack : List V} (inv : DfsInv N s p₀ st stack false)
    (hne : st.loc ≠ s) (hvis : (st.node st.loc).dfsstat ≠ 0) :
    st.entryPort ≠ (st.node st.loc).par ∧
      ((st.node st.loc).dfsstat = 1 → st.entryPort ≠ (st.node st.loc).cld) := by
  have hmode := inv.mode_spec
  simp only [Bool.false_eq_true, ↓reduceIte] at hmode
  obtain ⟨hprev_eq, htop_cld⟩ := hmode
  have hprev_mem : portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩ ∈ stack :=
    hprev_eq ▸ List.head_mem inv.stack_ne
  have hprev_stat : (st.node (portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩)).dfsstat = 1 :=
    (inv.active_iff _).mpr hprev_mem
  have hprev_ne_u : portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩ ≠ st.loc :=
    portTarget_ne_self N st.loc ⟨st.entryPort, inv.entry_lt⟩
  have hpar_ne : st.entryPort ≠ (st.node st.loc).par := by
    intro hpeq
    by_cases hstat1 : (st.node st.loc).dfsstat = 1
    · have hu_mem : st.loc ∈ stack := (inv.active_iff st.loc).mp hstat1
      obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hu_mem
      have hi1 : i + 1 < stack.length := by
        by_contra hge
        have hilast : i = stack.length - 1 := by omega
        have hus : st.loc = s := by
          rw [← hui, ← inv.stack_last, List.getLast_eq_getElem]
          congr 1
        exact hne hus
      obtain ⟨hpc, _, hpar_tgt, _⟩ := inv.stack_links i hi1
      have hpar_u : portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩ = stack[i + 1] := by
        rw [← hpar_tgt]
        exact portTarget_eq_of_eq hui.symm (by rw [hpeq, hui]) inv.entry_lt hpc
      have htop_zero : stack.head inv.stack_ne = stack[0]'(List.length_pos_iff.mpr inv.stack_ne) :=
        head_eq_getElem_zero stack inv.stack_ne
      exact nodup_getElem_ne inv.stack_nodup (List.length_pos_iff.mpr inv.stack_ne) hi1
        (Nat.zero_ne_add_one i) (by rw [← htop_zero, ← hprev_eq, hpar_u])
    · have hstat2 : (st.node st.loc).dfsstat = 2 := fin3_eq_two_of_ne hvis hstat1
      have hpar_lt : (st.node st.loc).par < G.degree st.loc :=
        (inv.finished_bounds st.loc hstat2).2.1
      have hfp := inv.finished_parent st.loc hstat2 hpar_lt
      simp only [Bool.false_eq_true, false_and, or_false] at hfp
      have hp_eq : portTarget N st.loc ⟨(st.node st.loc).par, hpar_lt⟩ =
          portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩ :=
        portTarget_congr_val hpeq.symm
      have hrev_eq : (revPort N st.loc ⟨(st.node st.loc).par, hpar_lt⟩).val =
          (revPort N st.loc ⟨st.entryPort, inv.entry_lt⟩).val :=
        revPort_val_congr hpeq.symm
      rcases hfp with h2 | ⟨_, hlt⟩
      · rw [hp_eq, hprev_stat] at h2; simp at h2
      · rw [hrev_eq] at hlt
        have hcld_eq : (st.node (portTarget N st.loc ⟨(st.node st.loc).par, hpar_lt⟩)).cld =
            (st.node (stack.head inv.stack_ne)).cld := by rw [hp_eq, hprev_eq]
        omega
  refine ⟨hpar_ne, fun hstat1 hceq ↦ ?_⟩
  have hu_mem : st.loc ∈ stack := (inv.active_iff st.loc).mp hstat1
  obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hu_mem
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hu_top : st.loc = stack.head inv.stack_ne := by
      rw [← hui, head_eq_getElem_zero stack inv.stack_ne]
      congr 1
    exact hprev_ne_u (hprev_eq.trans hu_top.symm)
  have hi_sub : (i - 1) + 1 < stack.length := by omega
  obtain ⟨hpc, hcp, hpar_tgt, hcld_tgt⟩ := inv.stack_links (i - 1) hi_sub
  have hu_idx : stack[(i - 1) + 1]'hi_sub = st.loc := by
    have heq : (i - 1) + 1 = i := by omega
    simpa [heq] using hui
  have hprev_child : portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩ =
      stack[i - 1]'(Nat.lt_of_succ_lt hi_sub) := by
    rw [← hcld_tgt]
    exact portTarget_eq_of_eq hu_idx.symm (by rw [hceq, hu_idx]) inv.entry_lt hcp
  have htop_zero : stack.head inv.stack_ne = stack[0]'(List.length_pos_iff.mpr inv.stack_ne) :=
    head_eq_getElem_zero stack inv.stack_ne
  have hi1 : i - 1 = 0 := by
    by_contra hne0
    exact nodup_getElem_ne inv.stack_nodup (List.length_pos_iff.mpr inv.stack_ne)
      (Nat.lt_of_succ_lt hi_sub) (Ne.symm hne0)
      (by rw [← htop_zero, ← hprev_eq, hprev_child])
  have htop_ne_s : stack.head inv.stack_ne ≠ s := by
    have h0ne : stack[0]'(List.length_pos_iff.mpr inv.stack_ne) ≠
        stack[stack.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr inv.stack_ne) Nat.one_pos) :=
      nodup_getElem_ne inv.stack_nodup (List.length_pos_iff.mpr inv.stack_ne)
        (Nat.sub_lt (List.length_pos_iff.mpr inv.stack_ne) Nat.one_pos) (by omega)
    rw [← List.getLast_eq_getElem inv.stack_ne, inv.stack_last] at h0ne
    rwa [htop_zero]
  have htop_bounds := inv.active_bounds _ (List.head_mem inv.stack_ne) htop_ne_s
  have htop_eq_child : stack[i - 1]'(Nat.lt_of_succ_lt hi_sub) = stack.head inv.stack_ne := by
    rw [← hprev_child, hprev_eq]
  have hpar_top : (st.node (stack.head inv.stack_ne)).par =
      (revPort N st.loc ⟨st.entryPort, inv.entry_lt⟩).val := by
    have h2 : portTarget N (stack.head inv.stack_ne)
        ⟨(st.node (stack.head inv.stack_ne)).par, htop_bounds.1⟩ = st.loc := by
      rw [← hu_idx, ← hpar_tgt]
      exact portTarget_eq_of_eq htop_eq_child.symm (by rw [htop_eq_child]) htop_bounds.1 hpc
    exact (revPort_val_of_targets hprev_eq h2).symm
  exact htop_bounds.2.2 (htop_cld.trans hpar_top.symm)

/-- In Mode F at a visited non-root vertex `u`, the stack head `top` is never `s`. -/
private theorem dfsInv_modeF_old_top_ne_s (hG : G.IsEdgeConnected 2)
    {N : PortNumbering G} {s : V} {p₀ : Fin (G.degree s)}
    {st : DfsConfig V} {stack : List V} (inv : DfsInv N s p₀ st stack false)
    (hne : st.loc ≠ s) (hvis : (st.node st.loc).dfsstat ≠ 0) :
    stack.head inv.stack_ne ≠ s := by
  intro htop_s
  have hmode := inv.mode_spec
  simp only [Bool.false_eq_true, ↓reduceIte] at hmode
  obtain ⟨hprev_eq, htop_cld⟩ := hmode
  have hprev_s : portTarget N st.loc ⟨st.entryPort, inv.entry_lt⟩ = s := hprev_eq.trans htop_s
  have hloc_t : st.loc = portTarget N s p₀ := by
    have hp_eq : (revPort N st.loc ⟨st.entryPort, inv.entry_lt⟩).val = p₀.val := by
      rw [← htop_cld, htop_s, inv.s_cld]
    exact (portTarget_of_revPort_val hprev_s hp_eq).symm
  have hstack_eq : stack = [s] := by
    cases hst : stack with
    | nil => exact absurd hst inv.stack_ne
    | cons a l =>
      have ha : a = s := by simpa [hst] using htop_s
      rcases ha with rfl
      cases l with
      | nil => rfl
      | cons b l' =>
        have hlast : (a :: b :: l').getLast (List.cons_ne_nil _ _) = a := by
          simpa [hst] using inv.stack_last
        have hnd : (a :: b :: l').Nodup := by simpa [hst] using inv.stack_nodup
        have hs_mem : a ∈ b :: l' := by
          rw [← hlast]
          exact List.getLast_mem _
        exact absurd hs_mem (List.nodup_cons.mp hnd).1
  by_cases h1 : (st.node st.loc).dfsstat = 1
  · have hmem : st.loc ∈ stack := (inv.active_iff st.loc).mp h1
    rw [hstack_eq] at hmem
    exact hne (List.mem_singleton.mp hmem)
  · have h2 : (st.node st.loc).dfsstat = 2 := fin3_eq_two_of_ne hvis h1
    refine dfsInv_no_t_finished_of_singleton hG
      (fun w hw ↦ by
        have hm := (inv.active_iff w).mp hw
        rw [hstack_eq] at hm
        exact List.mem_singleton.mp hm)
      (fun w hw ↦ ⟨(inv.finished_bounds w hw).1, (inv.finished_bounds w hw).2.1⟩)
      inv.finished_probed
      (fun w hw hp ↦ ?_)
      inv.parent_s_eq_t
      (hloc_t ▸ h2)
    have hfp := inv.finished_parent w hw hp
    simp only [Bool.false_eq_true, false_and, or_false] at hfp
    rcases hfp with h2p | ⟨h1p, _⟩
    · rw [h2p]; decide
    · rw [h1p]; decide

end DfsInvariant

/-! ### Step-by-step preservation of `DfsInv` and potential function -/

section DfsStep

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- At step `1`, `DfsInv` holds with `stack = [s]` and `isModeB = false`. -/
theorem dfsInv_step1 (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    DfsInv N s p₀ (dfsRun N s p₀ 1) [s] false := by
  have hrun : dfsRun N s p₀ 1 =
      { loc := portTarget N s p₀
        entryPort := (revPort N s p₀).val
        node := Function.update (fun _ ↦ dfsBlankNode) s
          { dfsBlankNode with dfsstat := 1, cld := p₀.val, lastin := 0, lastout := p₀.val } } := by
    rw [dfsRun_succ, dfsRun_zero]
    exact dfsOneStep_eq_of_local (by simp [dfsInit, dfsBlankNode])
      (by simp [dfsInit, dfsLocalStep]) p₀.isLt
  rw [hrun]
  refine
    { entry_lt := (revPort N s p₀).isLt
      stack_ne := List.cons_ne_nil s []
      stack_nodup := List.nodup_singleton s
      stack_last := rfl
      active_iff := fun w ↦ ?_
      s_cld := by simp
      stack_links := fun i hi ↦ by simp at hi
      active_bounds := fun w hw hne ↦ by
        simp only [List.mem_singleton] at hw
        exact absurd hw hne
      active_probed := fun w hw hne ↦ by
        simp only [List.mem_singleton] at hw
        exact absurd hw hne
      finished_bounds := fun w hw ↦ ?_
      finished_probed := fun w hw ↦ ?_
      finished_parent := fun w hw ↦ ?_
      parent_s_eq_t := fun w hw hne ↦ ?_
      mode_spec := ?_ }
  · by_cases hws : w = s
    · subst hws; simp
    · simp [hws, dfsBlankNode]
  · exfalso
    by_cases hws : w = s
    · subst hws; simp at hw
    · simp [hws, dfsBlankNode] at hw
  · exfalso
    by_cases hws : w = s
    · subst hws; simp at hw
    · simp [hws, dfsBlankNode] at hw
  · exfalso
    by_cases hws : w = s
    · subst hws; simp at hw
    · simp [hws, dfsBlankNode] at hw
  · exfalso
    simp [hne, dfsBlankNode] at hw
  · dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, List.head_cons, Function.update_self]
    exact ⟨portTarget_revPort N s p₀, (revPort_revPort_val N s p₀).symm⟩

/-- Per-vertex progress score used to prove termination and the `O(n^2)` DFS step bound. -/
@[expose] def dfsVertexScore (G : SimpleGraph V) [G.LocallyFinite] (st : DfsConfig V) (w : V) : ℕ :=
  if (st.node w).dfsstat = 0 then 0
  else if (st.node w).dfsstat = 1 then 1 + 2 * (st.node w).cld
  else 2 + 2 * G.degree w

/-- Global DFS progress potential `Φ(st, isModeB)`. Strictly increases on every non-terminating
step of the centralized DFS. -/
@[expose] def dfsPotential [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (st : DfsConfig V) (isModeB : Bool) : ℕ :=
  (Finset.univ.sum fun w ↦ dfsVertexScore G st w) + if isModeB then 1 else 0

omit [DecidableEq V] in
/-- Any configuration with an active vertex (`dfsstat = 1`) has potential at least `1`. -/
theorem one_le_dfsPotential_of_active [Fintype V] {st : DfsConfig V} {w : V} {isModeB : Bool}
    (h1 : (st.node w).dfsstat = 1) : 1 ≤ dfsPotential G st isModeB := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hsc : 1 ≤ dfsVertexScore G st w := by unfold dfsVertexScore; simp [h1, h10]
  have hle : dfsVertexScore G st w ≤ Finset.univ.sum fun u ↦ dfsVertexScore G st u :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  unfold dfsPotential; split_ifs <;> omega

private theorem sum_update_vertexScore [Fintype V] (st : DfsConfig V) (u : V)
    (nu' : DfsNodeState) (loc' : V) (ep' : ℕ) :
    let st' : DfsConfig V :=
      { loc := loc', entryPort := ep', node := Function.update st.node u nu' }
    (Finset.univ.sum fun w ↦ dfsVertexScore G st' w) + dfsVertexScore G st u =
      (Finset.univ.sum fun w ↦ dfsVertexScore G st w) + dfsVertexScore G st' u := by
  intro st'
  have h1 := Finset.add_sum_erase Finset.univ (fun w ↦ dfsVertexScore G st' w) (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ (fun w ↦ dfsVertexScore G st w) (Finset.mem_univ u)
  have hrest : (Finset.univ.erase u).sum (fun w ↦ dfsVertexScore G st' w) =
      (Finset.univ.erase u).sum (fun w ↦ dfsVertexScore G st w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    simp only [dfsVertexScore, st', Function.update_of_ne hwu]
  omega

/-- Preservation of `DfsInv` and strict increase of `dfsPotential` across any non-terminating step
(`st.loc ≠ s`) of `dfsOneStep` on a nontrivial 2-edge-connected graph. -/
theorem dfsInv_step [Fintype V] [Nontrivial V] (hG : G.IsEdgeConnected 2)
    {N : PortNumbering G} {s : V} {p₀ : Fin (G.degree s)}
    {st : DfsConfig V} {stack : List V} {isModeB : Bool}
    (inv : DfsInv N s p₀ st stack isModeB) (hne : st.loc ≠ s) :
    ∃ stack' isModeB',
      DfsInv N s p₀ (dfsOneStep N s p₀ st) stack' isModeB' ∧
      dfsPotential G st isModeB < dfsPotential G (dfsOneStep N s p₀ st) isModeB' ∧
      (∀ w, (st.node w).dfsstat.val ≤ ((dfsOneStep N s p₀ st).node w).dfsstat.val) ∧
      (∀ w, (st.node w).dfsstat ≠ 0 → w ≠ s →
        ((dfsOneStep N s p₀ st).node w).par = (st.node w).par) ∧
      (∀ w, (st.node w).dfsstat = 1 →
        (st.node w).cld ≤ ((dfsOneStep N s p₀ st).node w).cld) := by
  rcases st with ⟨u, ep, nd⟩
  dsimp only at hne inv ⊢
  have hdu : 2 ≤ G.degree u := two_le_degree_of_isEdgeConnected hG u
  cases isModeB with
  | false =>
    have hmode := inv.mode_spec
    simp only [Bool.false_eq_true, ↓reduceIte] at hmode
    obtain ⟨hprev_eq, htop_cld⟩ := hmode
    by_cases hstat0 : (nd u).dfsstat = 0
    · -- Case 1: Mode F-new (first visit to unvisited vertex u)
      set nextP : ℕ := if ep = 0 then 1 else 0
      have hnextP_lt : nextP < G.degree u := by
        dsimp only [nextP]; split_ifs <;> omega
      have hnextP_ne : nextP ≠ ep := by
        dsimp only [nextP]; split_ifs <;> omega
      set nu' : DfsNodeState :=
        { dfsstat := 1, par := ep, cld := nextP, lastin := ep, lastout := nextP }
      have hstep_eq : dfsOneStep N s p₀ ⟨u, ep, nd⟩ =
          { loc := portTarget N u ⟨nextP, hnextP_lt⟩
            entryPort := (revPort N u ⟨nextP, hnextP_lt⟩).val
            node := Function.update nd u nu' } :=
        dfsOneStep_eq_of_local (by simp [hne])
          (by unfold dfsLocalStep; simp only [hne, ↓reduceIte, hstat0]; rfl) hnextP_lt
      have hu_nmem : u ∉ stack := by
        intro hm
        have h1 := (inv.active_iff u).mpr hm
        rw [hstat0] at h1; simp at h1
      refine ⟨u :: stack, false, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]
        refine
          { entry_lt := (revPort N u ⟨nextP, hnextP_lt⟩).isLt
            stack_ne := List.cons_ne_nil u stack
            stack_nodup := List.nodup_cons.mpr ⟨hu_nmem, inv.stack_nodup⟩
            stack_last := by
              rw [List.getLast_cons inv.stack_ne]
              exact inv.stack_last
            active_iff := fun w ↦ ?_
            s_cld := by dsimp only; rw [Function.update_of_ne (Ne.symm hne)]; exact inv.s_cld
            stack_links := fun i hi ↦ ?_
            active_bounds := fun w hw hws ↦ ?_
            active_probed := fun w hw hws q hq hqpar ↦ ?_
            finished_bounds := fun w hw ↦ ?_
            finished_probed := fun w hw q hqpar ↦ ?_
            finished_parent := fun w hw hp ↦ ?_
            parent_s_eq_t := fun w hw hws hp hps ↦ ?_
            mode_spec := ?_ }
        · by_cases hwu : w = u
          · rcases hwu with rfl; simp [nu']
          · simp [hwu, inv.active_iff w]
        · cases i with
          | zero =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hlen0 : 0 < stack.length := List.length_pos_iff.mpr inv.stack_ne
            have htop_eq : stack[0]'hlen0 = stack.head inv.stack_ne :=
              (head_eq_getElem_zero stack inv.stack_ne).symm
            have htop_ne_u : stack[0]'hlen0 ≠ u := fun h ↦ hu_nmem (h ▸ List.getElem_mem _)
            have htop_cld_lt : (nd (stack[0]'hlen0)).cld < G.degree (stack[0]'hlen0) := by
              rw [htop_eq, htop_cld]
              have hrev_lt : (revPort N u ⟨ep, inv.entry_lt⟩).val <
                  G.degree (portTarget N u ⟨ep, inv.entry_lt⟩) :=
                (revPort N u ⟨ep, inv.entry_lt⟩).isLt
              exact hprev_eq ▸ hrev_lt
            refine ⟨by simp [nu', inv.entry_lt], by simp [htop_ne_u, htop_cld_lt], ?_, ?_⟩
            · simp only [Function.update_self, nu']
              exact hprev_eq.trans htop_eq.symm
            · simp only [Function.update_of_ne htop_ne_u]
              have hprev_top : portTarget N u ⟨ep, inv.entry_lt⟩ = stack[0]'hlen0 :=
                hprev_eq.trans htop_eq.symm
              have hval_eq : (revPort N u ⟨ep, inv.entry_lt⟩).val =
                  (nd (stack[0]'hlen0)).cld := by
                rw [htop_eq, htop_cld]
              exact portTarget_of_revPort_val hprev_top hval_eq
          | succ j =>
            have hj : j + 1 < stack.length := by simpa using hi
            obtain ⟨hpc, hcp, h1, h2⟩ := inv.stack_links j hj
            have hcj_ne : stack[j]'(Nat.lt_of_succ_lt hj) ≠ u := fun h ↦
              hu_nmem (h ▸ List.getElem_mem _)
            have hpj_ne : stack[j + 1]'hj ≠ u := fun h ↦ hu_nmem (h ▸ List.getElem_mem _)
            refine ⟨by simp [hcj_ne, hpc], by simp [hpj_ne, hcp], ?_, ?_⟩
            · simpa [hcj_ne] using h1
            · simpa [hpj_ne] using h2
        · by_cases hwu : w = u
          · rcases hwu with rfl
            simp only [Function.update_self, nu']
            exact ⟨inv.entry_lt, hnextP_lt, hnextP_ne⟩
          · have hwm : w ∈ stack := (List.mem_cons.mp hw).resolve_left hwu
            simpa [hwu] using inv.active_bounds w hwm hws
        · by_cases hwu : w = u
          · rcases hwu with rfl
            simp only [Function.update_self, nu'] at hq hqpar
            exfalso
            dsimp only [nextP] at hq
            split_ifs at hq <;> omega
          · have hwm : w ∈ stack := (List.mem_cons.mp hw).resolve_left hwu
            simp only [Function.update_of_ne hwu] at hq hqpar
            obtain ⟨hstat_ne, htgt_ne⟩ := inv.active_probed w hwm hws q hq hqpar
            refine ⟨?_, htgt_ne⟩
            by_cases htu : portTarget N w q = u
            · rw [htu]; simp [nu']
            · simp [htu, hstat_ne]
        · by_cases hwu : w = u
          · rcases hwu with rfl; simp [nu'] at hw
          · simpa [hwu] using inv.finished_bounds w (by simpa [hwu] using hw)
        · by_cases hwu : w = u
          · rcases hwu with rfl; simp [nu'] at hw
          · have hw2 : (nd w).dfsstat = 2 := by simpa [hwu] using hw
            simp only [Function.update_of_ne hwu] at hqpar
            obtain ⟨hstat_ne, htgt_ne⟩ := inv.finished_probed w hw2 q hqpar
            refine ⟨?_, htgt_ne⟩
            by_cases htu : portTarget N w q = u
            · rw [htu]; simp [nu']
            · simp [htu, hstat_ne]
        · by_cases hwu : w = u
          · rcases hwu with rfl; simp [nu'] at hw
          · have hw2 : (nd w).dfsstat = 2 := by simpa [hwu] using hw
            have hp' : (nd w).par < G.degree w := by simpa [hwu] using hp
            have hfp := inv.finished_parent w hw2 hp'
            simp only [Bool.false_eq_true, false_and, or_false] at hfp
            have hpu_ne : portTarget N w ⟨(nd w).par, hp'⟩ ≠ u := by
              intro heq
              rcases hfp with h2 | ⟨h1, _⟩
              · rw [heq, hstat0] at h2; simp at h2
              · rw [heq, hstat0] at h1; simp at h1
            have hpar_eq : (Function.update nd u nu' w).par = (nd w).par := by simp [hwu]
            have htgt_eq : portTarget N w ⟨(Function.update nd u nu' w).par, hp⟩ =
                portTarget N w ⟨(nd w).par, hp'⟩ := portTarget_congr_val hpar_eq
            have hrev_eq : (revPort N w ⟨(Function.update nd u nu' w).par, hp⟩).val =
                (revPort N w ⟨(nd w).par, hp'⟩).val := revPort_val_congr hpar_eq
            rw [hrev_eq, htgt_eq]
            simp only [Function.update_of_ne hpu_ne]
            rcases hfp with h2 | ⟨h1, hlt⟩
            · exact Or.inl h2
            · exact Or.inr (Or.inl ⟨h1, hlt⟩)
        · by_cases hwu : w = u
          · rcases hwu with rfl
            simp only [Function.update_self, nu'] at hps
            have hprev_s : portTarget N w ⟨ep, inv.entry_lt⟩ = s := by simpa using hps
            have htop_s : stack.head inv.stack_ne = s := hprev_eq.symm.trans hprev_s
            have hrev_p0 : (revPort N w ⟨ep, inv.entry_lt⟩).val = p₀.val := by
              rw [← htop_cld, htop_s, inv.s_cld]
            exact (portTarget_of_revPort_val hprev_s hrev_p0).symm
          · have hw' : (nd w).dfsstat ≠ 0 := by simpa [hwu] using hw
            have hp' : (nd w).par < G.degree w := by simpa [hwu] using hp
            have hps' : portTarget N w ⟨(nd w).par, hp'⟩ = s := by simpa [hwu] using hps
            exact inv.parent_s_eq_t w hw' hws hp' hps'
        · dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, List.head_cons, Function.update_self, nu']
          exact ⟨portTarget_revPort N u ⟨nextP, hnextP_lt⟩,
            (revPort_revPort_val N u ⟨nextP, hnextP_lt⟩).symm⟩
      · rw [hstep_eq]
        unfold dfsPotential
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hsum := sum_update_vertexScore (G := G) ⟨u, ep, nd⟩ u nu'
          (portTarget N u ⟨nextP, hnextP_lt⟩) (revPort N u ⟨nextP, hnextP_lt⟩).val
        dsimp only at hsum
        have hsc0 : dfsVertexScore G ⟨u, ep, nd⟩ u = 0 := by simp [dfsVertexScore, hstat0]
        have hsc1 : 1 ≤ dfsVertexScore G
            { loc := portTarget N u ⟨nextP, hnextP_lt⟩
              entryPort := (revPort N u ⟨nextP, hnextP_lt⟩).val
              node := Function.update nd u nu' } u := by
          simp [dfsVertexScore, nu']
        omega
      · intro w
        rw [hstep_eq]
        by_cases hwu : w = u
        · subst hwu; simp [hstat0, nu']
        · simp [hwu]
      · intro w hw _
        rw [hstep_eq]
        have hwu : w ≠ u := fun h ↦ hw (h ▸ hstat0)
        simp [hwu]
      · intro w hw
        rw [hstep_eq]
        have hwu : w ≠ u := fun h ↦ by rw [h, hstat0] at hw; simp at hw
        simp [hwu]
    · -- Case 2: Mode F-old (revisit already-visited u ≠ s: bounce back to top)
      obtain ⟨_, hcld_ne⟩ := dfsInv_modeF_old_ports inv hne hstat0
      have htop_ne_s := dfsInv_modeF_old_top_ne_s hG inv hne hstat0
      set nu' : DfsNodeState := { nd u with lastin := ep, lastout := ep }
      have hstep_eq : dfsOneStep N s p₀ ⟨u, ep, nd⟩ =
          { loc := portTarget N u ⟨ep, inv.entry_lt⟩
            entryPort := (revPort N u ⟨ep, inv.entry_lt⟩).val
            node := Function.update nd u nu' } := by
        refine dfsOneStep_eq_of_local (by simp [hne]) ?_ inv.entry_lt
        unfold dfsLocalStep
        have hnot : ¬ ((nd u).dfsstat = 1 ∧ ep = (nd u).cld) := by
          rintro ⟨h1, hc⟩; exact hcld_ne h1 hc
        simp only [hne, ↓reduceIte, hstat0, hnot]
        rfl
      have hfields : ∀ w,
          ((Function.update nd u nu' w).dfsstat = (nd w).dfsstat) ∧
          ((Function.update nd u nu' w).par = (nd w).par) ∧
          ((Function.update nd u nu' w).cld = (nd w).cld) := by
        intro w
        by_cases hwu : w = u
        · subst hwu; simp [nu']
        · simp [hwu]
      refine ⟨stack, true, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]
        refine
          { entry_lt := (revPort N u ⟨ep, inv.entry_lt⟩).isLt
            stack_ne := inv.stack_ne
            stack_nodup := inv.stack_nodup
            stack_last := inv.stack_last
            active_iff := fun w ↦ by simpa [(hfields w).1] using inv.active_iff w
            s_cld := by simpa [(hfields s).2.2] using inv.s_cld
            stack_links := fun i hi ↦ by
              obtain ⟨hpc, hcp, h1, h2⟩ := inv.stack_links i hi
              refine ⟨by simpa [(hfields _).2.1] using hpc,
                by simpa [(hfields _).2.2] using hcp, ?_, ?_⟩
              · simpa [(hfields _).2.1] using h1
              · simpa [(hfields _).2.2] using h2
            active_bounds := fun w hw hws ↦ by
              simpa [(hfields w).2.1, (hfields w).2.2] using inv.active_bounds w hw hws
            active_probed := fun w hw hws q hq hqpar ↦ by
              rw [(hfields w).2.2] at hq
              rw [(hfields w).2.1] at hqpar
              simpa [(hfields _).1] using inv.active_probed w hw hws q hq hqpar
            finished_bounds := fun w hw ↦ by
              rw [(hfields w).1] at hw
              simpa [(hfields w).2.1, (hfields w).2.2] using inv.finished_bounds w hw
            finished_probed := fun w hw q hqpar ↦ by
              rw [(hfields w).1] at hw
              rw [(hfields w).2.1] at hqpar
              simpa [(hfields _).1] using inv.finished_probed w hw q hqpar
            finished_parent := fun w hw hp ↦ by
              dsimp only at hw hp ⊢
              rw [(hfields w).1] at hw
              have hp' : (nd w).par < G.degree w := by simpa [(hfields w).2.1] using hp
              have hfp := inv.finished_parent w hw hp'
              simp only [Bool.false_eq_true, false_and, or_false] at hfp
              have htgt : portTarget N w ⟨(Function.update nd u nu' w).par, hp⟩ =
                  portTarget N w ⟨(nd w).par, hp'⟩ := portTarget_congr_val (hfields w).2.1
              have hrev : (revPort N w ⟨(Function.update nd u nu' w).par, hp⟩).val =
                  (revPort N w ⟨(nd w).par, hp'⟩).val := revPort_val_congr (hfields w).2.1
              rw [hrev, htgt, (hfields _).1, (hfields _).2.2]
              rcases hfp with h2 | ⟨h1, hlt⟩
              · exact Or.inl h2
              · exact Or.inr (Or.inl ⟨h1, hlt⟩)
            parent_s_eq_t := fun w hw hws hp hps ↦ by
              rw [(hfields w).1] at hw
              have hp' : (nd w).par < G.degree w := by simpa [(hfields w).2.1] using hp
              have hps' : portTarget N w ⟨(nd w).par, hp'⟩ = s := by
                simpa [(hfields w).2.1] using hps
              exact inv.parent_s_eq_t w hw hws hp' hps'
            mode_spec := ?_ }
        dsimp only
        simp only [↓reduceIte]
        refine ⟨hprev_eq, hprev_eq ▸ htop_ne_s, ?_, ?_, ?_⟩
        · rw [(hfields _).2.2]
          exact htop_cld.symm.trans (congrArg (fun x ↦ (nd x).cld) hprev_eq.symm)
        · exact (portTarget_revPort N u ⟨ep, inv.entry_lt⟩).symm ▸ hne
        · rw [portTarget_revPort, (hfields u).1]; exact hstat0
      · rw [hstep_eq]
        unfold dfsPotential
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hsum_eq : (Finset.univ.sum fun w ↦ dfsVertexScore G
            { loc := portTarget N u ⟨ep, inv.entry_lt⟩
              entryPort := (revPort N u ⟨ep, inv.entry_lt⟩).val
              node := Function.update nd u nu' } w) =
            Finset.univ.sum fun w ↦ dfsVertexScore G ⟨u, ep, nd⟩ w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [dfsVertexScore, (hfields w).1, (hfields w).2.2]
        omega
      · intro w; rw [hstep_eq, (hfields w).1]
      · intro w _ _; rw [hstep_eq, (hfields w).2.1]
      · intro w _; rw [hstep_eq, (hfields w).2.2]
  | true =>
    -- Case 3: Mode B (at stack head u ≠ s, entering from prev via cld u)
    have hmode := inv.mode_spec
    simp only [↓reduceIte] at hmode
    obtain ⟨hu_top, _, hpIn_cld, hprev_ne_s, hprev_vis⟩ := hmode
    have hu_mem : u ∈ stack := hu_top ▸ List.head_mem inv.stack_ne
    have hu_stat1 : (nd u).dfsstat = 1 := (inv.active_iff u).mpr hu_mem
    have hu_bounds := inv.active_bounds u hu_mem hne
    have hpar_lt_u : (nd u).par < G.degree u := hu_bounds.1
    have hep_lt_u : ep < G.degree u := inv.entry_lt
    set nextCld : ℕ := if (nd u).par = ep + 1 then ep + 2 else ep + 1
    have hnextCld_gt : ep < nextCld := by
      dsimp only [nextCld]; split_ifs <;> omega
    have hnextCld_ne_par : nextCld ≠ (nd u).par := by
      dsimp only [nextCld]; split_ifs <;> omega
    have hnextCld_le : nextCld ≤ G.degree u := by
      dsimp only [nextCld]
      split_ifs <;> omega
    by_cases hlt_deg : nextCld < G.degree u
    · -- Subcase 3a: Mode B-next (more unprobed ports exist at u)
      set nu' : DfsNodeState :=
        { nd u with cld := nextCld, lastin := ep, lastout := nextCld }
      have hstep_eq : dfsOneStep N s p₀ ⟨u, ep, nd⟩ =
          { loc := portTarget N u ⟨nextCld, hlt_deg⟩
            entryPort := (revPort N u ⟨nextCld, hlt_deg⟩).val
            node := Function.update nd u nu' } := by
        refine dfsOneStep_eq_of_local (by simp [hne]) ?_ hlt_deg
        unfold dfsLocalStep
        dsimp only [nextCld, nu'] at hlt_deg ⊢
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hu_stat1.symm.trans h) h10)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu_stat1, hpIn_cld⟩ h)]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hlt_deg h)
      have hstat_eq : ∀ w, (Function.update nd u nu' w).dfsstat = (nd w).dfsstat := by
        intro w; by_cases hwu : w = u
        · rcases hwu with rfl; simp [nu']
        · simp [hwu]
      have hpar_eq : ∀ w, (Function.update nd u nu' w).par = (nd w).par := by
        intro w; by_cases hwu : w = u
        · rcases hwu with rfl; simp [nu']
        · simp [hwu]
      refine ⟨stack, false, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]
        refine
          { entry_lt := (revPort N u ⟨nextCld, hlt_deg⟩).isLt
            stack_ne := inv.stack_ne
            stack_nodup := inv.stack_nodup
            stack_last := inv.stack_last
            active_iff := fun w ↦ by simpa [hstat_eq w] using inv.active_iff w
            s_cld := by dsimp only; rw [Function.update_of_ne (Ne.symm hne)]; exact inv.s_cld
            stack_links := fun i hi ↦ by
              obtain ⟨hpc, hcp, h1, h2⟩ := inv.stack_links i hi
              have hp_ne_u : stack[i + 1]'hi ≠ u := by
                rw [hu_top, head_eq_getElem_zero stack inv.stack_ne]
                exact nodup_getElem_ne inv.stack_nodup hi (List.length_pos_iff.mpr inv.stack_ne)
                  (Nat.succ_ne_zero i)
              refine ⟨by simpa [hpar_eq _] using hpc,
                by simp [hp_ne_u, hcp], ?_, ?_⟩
              · simpa [hpar_eq _] using h1
              · simpa [hp_ne_u] using h2
            active_bounds := fun w hw hws ↦ by
              by_cases hwu : w = u
              · rcases hwu with rfl
                simp only [Function.update_self, nu']
                exact ⟨hu_bounds.1, hlt_deg, hnextCld_ne_par⟩
              · simpa [hwu] using inv.active_bounds w hw hws
            active_probed := fun w hw hws q hq hqpar ↦ by
              rw [hpar_eq w] at hqpar
              by_cases hwu : w = u
              · rcases hwu with rfl
                simp only [Function.update_self, nu'] at hq
                have hq_le : q.val ≤ ep := by
                  dsimp only [nextCld] at hq
                  split_ifs at hq <;> omega
                rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
                · rw [hpIn_cld] at hq_lt
                  simpa [hstat_eq _] using inv.active_probed w hu_mem hne q hq_lt hqpar
                · have htgt : portTarget N w q = portTarget N w ⟨ep, inv.entry_lt⟩ :=
                    portTarget_congr_val hq_eq
                  rw [htgt, hstat_eq _]
                  exact ⟨hprev_vis, hprev_ne_s⟩
              · simp only [Function.update_of_ne hwu] at hq
                simpa [hstat_eq _] using inv.active_probed w hw hws q hq hqpar
            finished_bounds := fun w hw ↦ by
              rw [hstat_eq w] at hw
              have hwu : w ≠ u := by intro h; subst h; rw [hu_stat1] at hw; simp at hw
              simpa [hwu] using inv.finished_bounds w hw
            finished_probed := fun w hw q hqpar ↦ by
              rw [hstat_eq w] at hw
              rw [hpar_eq w] at hqpar
              simpa [hstat_eq _] using inv.finished_probed w hw q hqpar
            finished_parent := fun w hw hp ↦ by
              dsimp only at hw hp ⊢
              rw [hstat_eq w] at hw
              have hp' : (nd w).par < G.degree w := by simpa [hpar_eq w] using hp
              have hfp := inv.finished_parent w hw hp'
              have htgt : portTarget N w ⟨(Function.update nd u nu' w).par, hp⟩ =
                  portTarget N w ⟨(nd w).par, hp'⟩ := portTarget_congr_val (hpar_eq w)
              have hrev : (revPort N w ⟨(Function.update nd u nu' w).par, hp⟩).val =
                  (revPort N w ⟨(nd w).par, hp'⟩).val := revPort_val_congr (hpar_eq w)
              rw [hrev, htgt, hstat_eq _]
              dsimp only at hfp
              by_cases hpu : portTarget N w ⟨(nd w).par, hp'⟩ = u
              · have hupd : (Function.update nd u nu' (portTarget N w ⟨(nd w).par, hp'⟩)).cld =
                    nextCld := by rw [hpu, Function.update_self]
                have hold : (nd (portTarget N w ⟨(nd w).par, hp'⟩)).cld = (nd u).cld :=
                  congrArg (fun x ↦ (nd x).cld) hpu
                rcases hfp with h2 | ⟨h1, hlt⟩ | ⟨_, _, _, h1, heq⟩
                · exact Or.inl h2
                · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                · exact Or.inr (Or.inl ⟨h1, by omega⟩)
              · rcases hfp with h2 | ⟨h1, hlt⟩ | ⟨_, hp_eq, _, _, _⟩
                · exact Or.inl h2
                · refine Or.inr (Or.inl ⟨h1, ?_⟩)
                  rwa [Function.update_of_ne hpu]
                · exact absurd hp_eq hpu
            parent_s_eq_t := fun w hw hws hp hps ↦ by
              rw [hstat_eq w] at hw
              have hp' : (nd w).par < G.degree w := by simpa [hpar_eq w] using hp
              have hps' : portTarget N w ⟨(nd w).par, hp'⟩ = s := by
                simpa [hpar_eq w] using hps
              exact inv.parent_s_eq_t w hw hws hp' hps'
            mode_spec := ?_ }
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hu_top]
        simp only [Function.update_self, nu']
        exact ⟨portTarget_revPort N u ⟨nextCld, hlt_deg⟩,
          (revPort_revPort_val N u ⟨nextCld, hlt_deg⟩).symm⟩
      · rw [hstep_eq]
        unfold dfsPotential
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hsum := sum_update_vertexScore (G := G) ⟨u, ep, nd⟩ u nu'
          (portTarget N u ⟨nextCld, hlt_deg⟩) (revPort N u ⟨nextCld, hlt_deg⟩).val
        dsimp only at hsum
        have hsc0 : dfsVertexScore G ⟨u, ep, nd⟩ u = 1 + 2 * (nd u).cld := by
          simp [dfsVertexScore, hu_stat1]
        have hsc1 : dfsVertexScore G
            { loc := portTarget N u ⟨nextCld, hlt_deg⟩
              entryPort := (revPort N u ⟨nextCld, hlt_deg⟩).val
              node := Function.update nd u nu' } u = 1 + 2 * nextCld := by
          simp [dfsVertexScore, nu', hu_stat1]
        omega
      · intro w; rw [hstep_eq, hstat_eq w]
      · intro w _ _; rw [hstep_eq, hpar_eq w]
      · intro w _
        rw [hstep_eq]
        by_cases hwu : w = u
        · rcases hwu with rfl; simp only [Function.update_self, nu']; omega
        · simp [hwu]
    · -- Subcase 3b: Mode B-backtrack (no unprobed ports remain at u; finish u and pop stack)
      have hnextCld_eq : nextCld = G.degree u := by omega
      set nu' : DfsNodeState :=
        { nd u with
          cld := nextCld, lastin := ep, lastout := (nd u).par, dfsstat := 2 }
      have hpar_lt : (nd u).par < G.degree u := hu_bounds.1
      have hstep_eq : dfsOneStep N s p₀ ⟨u, ep, nd⟩ =
          { loc := portTarget N u ⟨(nd u).par, hpar_lt⟩
            entryPort := (revPort N u ⟨(nd u).par, hpar_lt⟩).val
            node := Function.update nd u nu' } := by
        refine dfsOneStep_eq_of_local (by simp [hne]) ?_ hpar_lt
        unfold dfsLocalStep
        dsimp only [nextCld, nu'] at hlt_deg ⊢
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hu_stat1.symm.trans h) h10)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu_stat1, hpIn_cld⟩ h)]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hlt_deg)
      obtain ⟨a, rest, hstack_eq⟩ := List.exists_cons_of_ne_nil inv.stack_ne
      have ha_eq : a = u := by simpa [hstack_eq] using hu_top.symm
      rcases ha_eq with rfl
      have hrest_ne : rest ≠ [] := by
        intro hr
        subst hr
        have : a = s := by simpa [hstack_eq] using inv.stack_last
        exact hne this
      have hstack_len : 1 < stack.length := by
        rw [hstack_eq]
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons _ _ => simp
      obtain ⟨hpc0, hcp0, hpar_p, hcld_p⟩ := inv.stack_links 0 hstack_len
      have ha0 : stack[0]'(Nat.lt_of_succ_lt hstack_len) = a := by simp [hstack_eq]
      have hp_eq_head : stack[1]'hstack_len = rest.head hrest_ne := by
        obtain ⟨b, tl, hrest⟩ := List.exists_cons_of_ne_nil hrest_ne
        simp [hstack_eq, hrest]
      have hp_tgt : portTarget N a ⟨(nd a).par, hpar_lt⟩ = rest.head hrest_ne := by
        rw [← hp_eq_head, ← hpar_p]
        exact portTarget_eq_of_eq ha0.symm (by rw [ha0]) hpar_lt hpc0
      have hp_cld_val : (revPort N a ⟨(nd a).par, hpar_lt⟩).val =
          (nd (rest.head hrest_ne)).cld := by
        have hcp' : (nd (rest.head hrest_ne)).cld < G.degree (rest.head hrest_ne) :=
          hp_eq_head ▸ hcp0
        have h2 : portTarget N (rest.head hrest_ne)
            ⟨(nd (rest.head hrest_ne)).cld, hcp'⟩ = a := by
          rw [← ha0, ← hcld_p]
          exact portTarget_eq_of_eq hp_eq_head.symm (by rw [hp_eq_head]) hcp' hcp0
        exact revPort_val_of_targets hp_tgt h2
      have ha_nmem_rest : a ∉ rest := by
        have hnd : (a :: rest).Nodup := hstack_eq ▸ inv.stack_nodup
        exact (List.nodup_cons.mp hnd).1
      have hrest_nodup : rest.Nodup := by
        have hnd : (a :: rest).Nodup := hstack_eq ▸ inv.stack_nodup
        exact (List.nodup_cons.mp hnd).2
      have hrest_last : rest.getLast hrest_ne = s := by
        have hlast := inv.stack_last
        simp only [hstack_eq, List.getLast_cons hrest_ne] at hlast
        exact hlast
      have hpar_eq_all : ∀ w, (Function.update nd a nu' w).par = (nd w).par := by
        intro w; by_cases hwa : w = a
        · rcases hwa with rfl; simp [nu']
        · simp [hwa]
      have ha_probed_all : ∀ (q : Fin (G.degree a)), q.val ≠ (nd a).par →
          ((Function.update nd a nu' (portTarget N a q)).dfsstat ≠ 0 ∧
            portTarget N a q ≠ s) := by
        intro q hqpar
        have hq_le : q.val ≤ ep := by
          have hqlt := q.isLt
          dsimp only [nextCld] at hnextCld_eq
          split_ifs at hnextCld_eq <;> omega
        have hta_ne : portTarget N a q ≠ a := portTarget_ne_self N a q
        simp only [Function.update_of_ne hta_ne]
        rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
        · rw [hpIn_cld] at hq_lt
          exact inv.active_probed a hu_mem hne q hq_lt hqpar
        · have htgt : portTarget N a q = portTarget N a ⟨ep, inv.entry_lt⟩ :=
            portTarget_congr_val hq_eq
          rw [htgt]
          exact ⟨hprev_vis, hprev_ne_s⟩
      -- Crucial 2-edge-connectivity step: the popped parent `rest.head hrest_ne` cannot be `s`!
      have hp_ne_s : rest.head hrest_ne ≠ s := by
        intro hp_s
        have hrest_eq_s : rest = [s] := by
          cases hr : rest with
          | nil => exact absurd hr hrest_ne
          | cons b tl =>
            have hb : b = s := by simpa [hr] using hp_s
            rcases hb with rfl
            cases tl with
            | nil => rfl
            | cons c tl' =>
              have hnd : (b :: c :: tl').Nodup := hr ▸ hrest_nodup
              have hlast : (b :: c :: tl').getLast (List.cons_ne_nil _ _) = b := by
                simpa [hr] using hrest_last
              have hm : b ∈ c :: tl' := hlast ▸ List.getLast_mem _
              exact absurd hm (List.nodup_cons.mp hnd).1
        have ha_eq_t : a = portTarget N s p₀ :=
          inv.parent_s_eq_t a (by rw [hu_stat1]; decide) hne hpar_lt (hp_tgt.trans hp_s)
        refine dfsInv_no_t_finished_of_singleton hG (N := N) (s := s) (p₀ := p₀)
          (st := { loc := portTarget N a ⟨(nd a).par, hpar_lt⟩
                   entryPort := (revPort N a ⟨(nd a).par, hpar_lt⟩).val
                   node := Function.update nd a nu' })
          (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw q hqpar ↦ ?_)
          (fun w hw hp ↦ ?_) (fun w hw hws hp hps ↦ ?_) ?_
        · by_cases hwa : w = a
          · rcases hwa with rfl; simp [nu'] at hw
          · have hm := (inv.active_iff w).mp (by simpa [hwa] using hw)
            rw [hstack_eq, hrest_eq_s] at hm
            simp only [List.mem_cons, List.not_mem_nil, hwa, false_or, or_false] at hm
            exact hm
        · by_cases hwa : w = a
          · rcases hwa with rfl; exact ⟨hne, by simp [nu', hpar_lt]⟩
          · have hw2 : (nd w).dfsstat = 2 := by simpa [hwa] using hw
            exact ⟨(inv.finished_bounds w hw2).1,
              by simpa [hwa] using (inv.finished_bounds w hw2).2.1⟩
        · by_cases hwa : w = a
          · rcases hwa with rfl
            simp only [Function.update_self, nu'] at hqpar
            exact ha_probed_all q hqpar
          · have hw2 : (nd w).dfsstat = 2 := by simpa [hwa] using hw
            simp only [Function.update_of_ne hwa] at hqpar
            obtain ⟨h1, h2⟩ := inv.finished_probed w hw2 q hqpar
            refine ⟨?_, h2⟩
            by_cases hta : portTarget N w q = a
            · rw [hta]; simp [nu']
            · simp [hta, h1]
        · dsimp only at hw hp ⊢
          by_cases hwa : w = a
          · rcases hwa with rfl
            have htgt : portTarget N w ⟨(Function.update nd w nu' w).par, hp⟩ = s := by
              have h1 : portTarget N w ⟨(Function.update nd w nu' w).par, hp⟩ =
                  portTarget N w ⟨(nd w).par, hpar_lt⟩ := portTarget_congr_val (by simp [nu'])
              rw [h1, hp_tgt, hp_s]
            rw [htgt, Function.update_of_ne (Ne.symm hne)]
            have hs1 : (nd s).dfsstat = 1 := by
              apply (inv.active_iff s).mpr
              rw [hstack_eq, hrest_eq_s]; simp
            rw [hs1]; decide
          · have hw2 : (nd w).dfsstat = 2 := by simpa [hwa] using hw
            have hp' : (nd w).par < G.degree w := by simpa [hwa] using hp
            have hfp := inv.finished_parent w hw2 hp'
            have htgt : portTarget N w ⟨(Function.update nd a nu' w).par, hp⟩ =
                portTarget N w ⟨(nd w).par, hp'⟩ := portTarget_congr_val (hpar_eq_all w)
            rw [htgt]
            by_cases hpa : portTarget N w ⟨(nd w).par, hp'⟩ = a
            · rw [hpa]; simp [nu']
            · rw [Function.update_of_ne hpa]
              rcases hfp with h2 | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩
              · rw [h2]; decide
              · rw [h1]; decide
              · rw [h1]; decide
        · by_cases hwa : w = a
          · rcases hwa with rfl; exact ha_eq_t
          · have hw' : (nd w).dfsstat ≠ 0 := by simpa [hwa] using hw
            have hp' : (nd w).par < G.degree w := by simpa [hwa] using hp
            have hps' : portTarget N w ⟨(nd w).par, hp'⟩ = s := by simpa [hwa] using hps
            exact inv.parent_s_eq_t w hw' hws hp' hps'
        · rw [← ha_eq_t]; simp [nu']
      refine ⟨rest, true, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]
        refine
          { entry_lt := (revPort N a ⟨(nd a).par, hpar_lt⟩).isLt
            stack_ne := hrest_ne
            stack_nodup := hrest_nodup
            stack_last := hrest_last
            active_iff := fun w ↦ ?_
            s_cld := by dsimp only; rw [Function.update_of_ne (Ne.symm hne)]; exact inv.s_cld
            stack_links := fun i hi ↦ ?_
            active_bounds := fun w hw hws ↦ ?_
            active_probed := fun w hw hws q hq hqpar ↦ ?_
            finished_bounds := fun w hw ↦ ?_
            finished_probed := fun w hw q hqpar ↦ ?_
            finished_parent := fun w hw hp ↦ ?_
            parent_s_eq_t := fun w hw hws hp hps ↦ ?_
            mode_spec := ?_ }
        · by_cases hwa : w = a
          · rcases hwa with rfl; simp [nu', ha_nmem_rest]
          · simp only [Function.update_of_ne hwa]
            rw [inv.active_iff w, hstack_eq]
            simp [hwa]
        · have hi' : (i + 1) + 1 < stack.length := by simp [hstack_eq]; omega
          obtain ⟨hpc, hcp, h1, h2⟩ := inv.stack_links (i + 1) hi'
          have hc_ne : rest[i]'(Nat.lt_of_succ_lt hi) ≠ a := fun h ↦
            ha_nmem_rest (h ▸ List.getElem_mem _)
          have hp_ne : rest[i + 1]'hi ≠ a := fun h ↦
            ha_nmem_rest (h ▸ List.getElem_mem _)
          have hc_eq : stack[i + 1]'(Nat.lt_of_succ_lt hi') =
              rest[i]'(Nat.lt_of_succ_lt hi) := by simp [hstack_eq]
          have hp_eq : stack[i + 1 + 1]'hi' = rest[i + 1]'hi := by simp [hstack_eq]
          have hpc' : (Function.update nd a nu' (rest[i]'(Nat.lt_of_succ_lt hi))).par <
              G.degree (rest[i]'(Nat.lt_of_succ_lt hi)) := by
            simp only [Function.update_of_ne hc_ne]
            exact hc_eq ▸ hpc
          have hcp' : (Function.update nd a nu' (rest[i + 1]'hi)).cld <
              G.degree (rest[i + 1]'hi) := by
            simp only [Function.update_of_ne hp_ne]
            exact hp_eq ▸ hcp
          refine ⟨hpc', hcp', ?_, ?_⟩
          · rw [← hp_eq, ← h1]
            exact portTarget_eq_of_eq hc_eq.symm
              (by simp only [Function.update_of_ne hc_ne, hc_eq]) hpc' hpc
          · rw [← hc_eq, ← h2]
            exact portTarget_eq_of_eq hp_eq.symm
              (by simp only [Function.update_of_ne hp_ne, hp_eq]) hcp' hcp
        · have hwa : w ≠ a := fun h ↦ ha_nmem_rest (h ▸ hw)
          have hwm : w ∈ stack := by rw [hstack_eq]; exact List.mem_cons_of_mem a hw
          simpa [hwa] using inv.active_bounds w hwm hws
        · have hwa : w ≠ a := fun h ↦ ha_nmem_rest (h ▸ hw)
          have hwm : w ∈ stack := by rw [hstack_eq]; exact List.mem_cons_of_mem a hw
          simp only [Function.update_of_ne hwa] at hq hqpar
          obtain ⟨h1, h2⟩ := inv.active_probed w hwm hws q hq hqpar
          refine ⟨?_, h2⟩
          by_cases hta : portTarget N w q = a
          · rw [hta]; simp [nu']
          · simp [hta, h1]
        · by_cases hwa : w = a
          · rcases hwa with rfl; exact ⟨hne, by simp [nu', hpar_lt], by simp [nu', hnextCld_eq]⟩
          · simpa [hwa] using inv.finished_bounds w (by simpa [hwa] using hw)
        · by_cases hwa : w = a
          · rcases hwa with rfl
            simp only [Function.update_self, nu'] at hqpar
            exact ha_probed_all q hqpar
          · have hw2 : (nd w).dfsstat = 2 := by simpa [hwa] using hw
            simp only [Function.update_of_ne hwa] at hqpar
            obtain ⟨h1, h2⟩ := inv.finished_probed w hw2 q hqpar
            refine ⟨?_, h2⟩
            by_cases hta : portTarget N w q = a
            · rw [hta]; simp [nu']
            · simp [hta, h1]
        · by_cases hwa : w = a
          · rcases hwa with rfl
            dsimp only at hw hp ⊢
            right; right
            have hpar_self : (Function.update nd w nu' w).par = (nd w).par := by simp [nu']
            have htgt : portTarget N w ⟨(Function.update nd w nu' w).par, hp⟩ =
                portTarget N w ⟨(nd w).par, hpar_lt⟩ := portTarget_congr_val hpar_self
            have hrev : (revPort N w ⟨(Function.update nd w nu' w).par, hp⟩).val =
                (revPort N w ⟨(nd w).par, hpar_lt⟩).val := revPort_val_congr hpar_self
            have hp_ne_a : rest.head hrest_ne ≠ w := fun h ↦
              ha_nmem_rest (h ▸ List.head_mem hrest_ne)
            have hp_stat1 : (nd (rest.head hrest_ne)).dfsstat = 1 :=
              (inv.active_iff _).mpr (hstack_eq ▸ List.mem_cons_of_mem w (List.head_mem hrest_ne))
            rw [hrev, htgt]
            refine ⟨rfl, rfl, (portTarget_revPort N w ⟨(nd w).par, hpar_lt⟩).symm, ?_, ?_⟩
            · rw [hp_tgt, Function.update_of_ne hp_ne_a]; exact hp_stat1
            · exact hp_cld_val.trans (by
                rw [← Function.update_of_ne hp_ne_a nu' nd]
                exact congrArg (fun x ↦ (Function.update nd w nu' x).cld) hp_tgt.symm)
          · dsimp only at hw hp ⊢
            have hw2 : (nd w).dfsstat = 2 := by simpa [hwa] using hw
            have hp' : (nd w).par < G.degree w := by simpa [hwa] using hp
            have hfp := inv.finished_parent w hw2 hp'
            have htgt : portTarget N w ⟨(Function.update nd a nu' w).par, hp⟩ =
                portTarget N w ⟨(nd w).par, hp'⟩ := portTarget_congr_val (hpar_eq_all w)
            have hrev : (revPort N w ⟨(Function.update nd a nu' w).par, hp⟩).val =
                (revPort N w ⟨(nd w).par, hp'⟩).val := revPort_val_congr (hpar_eq_all w)
            rw [hrev, htgt]
            by_cases hpa : portTarget N w ⟨(nd w).par, hp'⟩ = a
            · left; rw [hpa]; simp [nu']
            · rcases hfp with h2 | ⟨h1, hlt⟩ | ⟨_, hp_eq, _, _, _⟩
              · left; rwa [Function.update_of_ne hpa]
              · right; left
                rw [Function.update_of_ne hpa]
                exact ⟨h1, hlt⟩
              · exact absurd hp_eq hpa
        · by_cases hwa : w = a
          · rcases hwa with rfl
            have hps' : portTarget N w ⟨(nd w).par, hpar_lt⟩ = s := by simpa [nu'] using hps
            exact inv.parent_s_eq_t w (by rw [hu_stat1]; decide) hne hpar_lt hps'
          · have hw' : (nd w).dfsstat ≠ 0 := by simpa [hwa] using hw
            have hp' : (nd w).par < G.degree w := by simpa [hwa] using hp
            have hps' : portTarget N w ⟨(nd w).par, hp'⟩ = s := by simpa [hwa] using hps
            exact inv.parent_s_eq_t w hw' hws hp' hps'
        · dsimp only
          simp only [↓reduceIte]
          have hp_ne_a : rest.head hrest_ne ≠ a := fun h ↦
            ha_nmem_rest (h ▸ List.head_mem hrest_ne)
          refine ⟨hp_tgt, hp_tgt.symm ▸ hp_ne_s, ?_, ?_, ?_⟩
          · exact hp_cld_val.trans (by
              rw [← Function.update_of_ne hp_ne_a nu' nd]
              exact congrArg (fun x ↦ (Function.update nd a nu' x).cld) hp_tgt.symm)
          · exact (portTarget_revPort N a ⟨(nd a).par, hpar_lt⟩).symm ▸ hne
          · rw [portTarget_revPort]; simp [nu']
      · rw [hstep_eq]
        unfold dfsPotential
        simp only [↓reduceIte]
        have hsum := sum_update_vertexScore (G := G) ⟨a, ep, nd⟩ a nu'
          (portTarget N a ⟨(nd a).par, hpar_lt⟩)
          (revPort N a ⟨(nd a).par, hpar_lt⟩).val
        dsimp only at hsum
        have hsc0 : dfsVertexScore G ⟨a, ep, nd⟩ a = 1 + 2 * (nd a).cld := by
          simp [dfsVertexScore, hu_stat1]
        have hsc1 : dfsVertexScore G
            { loc := portTarget N a ⟨(nd a).par, hpar_lt⟩
              entryPort := (revPort N a ⟨(nd a).par, hpar_lt⟩).val
              node := Function.update nd a nu' } a = 2 + 2 * G.degree a := by
          simp [dfsVertexScore, nu']
        have hcld_lt : (nd a).cld < G.degree a := hu_bounds.2.1
        omega
      · intro w
        rw [hstep_eq]
        by_cases hwa : w = a
        · rcases hwa with rfl; simp [hu_stat1, nu']
        · simp [hwa]
      · intro w _ _
        rw [hstep_eq, hpar_eq_all w]
      · intro w _
        rw [hstep_eq]
        by_cases hwa : w = a
        · rcases hwa with rfl; simp only [Function.update_self, nu']; omega
        · simp [hwa]

/-! ### Termination, `O(n^2)` bound, ITC properties, and Claim 1 -/

omit [DecidableEq V] in
/-- Under `DfsInv`, the potential is bounded by `2 * |V|^2`. -/
theorem dfsPotential_le_of_inv [Fintype V] {N : PortNumbering G} {s : V} {p₀ : Fin (G.degree s)}
    {st : DfsConfig V} {stack : List V} {isModeB : Bool}
    (inv : DfsInv N s p₀ st stack isModeB) :
    dfsPotential G st isModeB ≤ 2 * (Fintype.card V) ^ 2 := by
  have hdeg_lt : ∀ w : V, G.degree w + 1 ≤ Fintype.card V := by
    intro w
    have hlt : G.degree w < Fintype.card V := by
      classical
      have := G.degree_lt_card_verts w
      convert this
    omega
  have hvertex : ∀ w : V, dfsVertexScore G st w ≤ 2 * Fintype.card V := by
    intro w
    have hdw := hdeg_lt w
    unfold dfsVertexScore
    split_ifs with h0 h1
    · omega
    · by_cases hws : w = s
      · subst hws
        rw [inv.s_cld]
        have := p₀.isLt
        omega
      · have hcld := (inv.active_bounds w ((inv.active_iff w).mp h1) hws).2.1
        omega
    · omega
  have hconst : (Finset.univ.sum fun _ : V ↦ 2 * Fintype.card V) = 2 * (Fintype.card V) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_two, mul_left_comm]
  have hs_score : dfsVertexScore G st s ≤ 2 * Fintype.card V - 1 := by
    have hds := hdeg_lt s
    have hs1 : (st.node s).dfsstat = 1 :=
      (inv.active_iff s).mpr (inv.stack_last ▸ List.getLast_mem inv.stack_ne)
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    unfold dfsVertexScore
    simp only [hs1, h10, ↓reduceIte]
    rw [inv.s_cld]
    have := p₀.isLt
    omega
  have hsum_tight : (Finset.univ.sum fun w ↦ dfsVertexScore G st w) + 1 ≤
      2 * (Fintype.card V) ^ 2 := by
    classical
    have h1 := Finset.add_sum_erase Finset.univ (fun w ↦ dfsVertexScore G st w) (Finset.mem_univ s)
    have h2 := Finset.add_sum_erase Finset.univ (fun _ : V ↦ 2 * Fintype.card V) (Finset.mem_univ s)
    have herase : (Finset.univ.erase s).sum (fun w ↦ dfsVertexScore G st w) ≤
        (Finset.univ.erase s).sum (fun _ : V ↦ 2 * Fintype.card V) :=
      Finset.sum_le_sum fun w _ ↦ hvertex w
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  unfold dfsPotential
  split_ifs <;> omega

end DfsStep

end Papers.arxiv_2211_00332
