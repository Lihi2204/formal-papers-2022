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

public import Papers.arxiv_2211_00332.CentralizedDFS
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup

/-!
# DFS Termination, ITC Cycle Extraction, and Claim 1 (`clm:lastinout`)

Builds on `CentralizedDFS` to establish the global trajectory properties of the centralized DFS
process on any finite nontrivial 2-edge-connected port-numbered graph `(G, N)`:

* `Papers.arxiv_2211_00332.dfsTermTime`: the exact stopping round `M` of the DFS phase,
  satisfying `3 ≤ M ≤ 2 * |V|^2` (`dfsTermTime_ge_three`, `dfsTermTime_le`).
* `Papers.arxiv_2211_00332.dfsItcList_spec`: existence of the Information Transfer Cycle `V_ITC`
  as a duplicate-free list `[v_0, v_1, ..., v_{L-1}]` with `L ≥ 3`, `v_0 = s`, `v_1 = t`, and
  opposite cyclic orientations given by `cld` and `par`.
* `Papers.arxiv_2211_00332.dfs_lastInOut_injective`: Claim 1 (`clm:lastinout`) — no vertex
  `u ≠ s` receives the same `(lastin, lastout)` pair on two distinct visits `0 < k₁ < k₂ < M`.
-/

public section

namespace Papers.arxiv_2211_00332

open Cslib.Distributed.LocalGraph

section Trajectory

variable {V : Type*} [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite]

private theorem list_head_eq_zero {α : Type*} (l : List α) (hl : l ≠ []) :
    l.head hl = l[0]'(List.length_pos_iff.mpr hl) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

private theorem list_nodup_getElem_ne {α : Type*} {l : List α} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i] ≠ l[j] := by
  intro heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)

/-- Existence of a valid invariant witness along the prefix where DFS has not yet revisited `s`,
together with a linear lower bound on `dfsPotential`. -/
private theorem dfsRun_inv_prefix [Fintype V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ j, 1 ≤ j → j < k → (dfsRun N s p₀ j).loc ≠ s) →
      ∃ stack isModeB,
        DfsInv N s p₀ (dfsRun N s p₀ k) stack isModeB ∧
        k ≤ dfsPotential G (dfsRun N s p₀ k) isModeB := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ m ih =>
    intro hm hne
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨[s], false, dfsInv_step1 N s p₀, ?_⟩
      have hs1 : ((dfsRun N s p₀ 1).node s).dfsstat = 1 :=
        ((dfsInv_step1 N s p₀).active_iff s).mpr (by simp)
      exact one_le_dfsPotential_of_active hs1
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨stack, isModeB, inv, hpot⟩ := ih hm1 (fun j hj1 hjm ↦ hne j hj1 (by omega))
      have hnem : (dfsRun N s p₀ m).loc ≠ s := hne m hm1 (Nat.lt_succ_self m)
      obtain ⟨stack', isModeB', inv', hpot', _, _, _⟩ := dfsInv_step hG inv hnem
      rw [dfsRun_succ]
      exact ⟨stack', isModeB', inv', by omega⟩

/-- The centralized DFS revisits `s` in finitely many rounds. -/
theorem dfs_exists_revisit [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    ∃ m : ℕ, 1 ≤ m ∧ (dfsRun N s p₀ m).loc = s := by
  have _ : Fintype V := Fintype.ofFinite V
  by_contra hnone
  push Not at hnone
  set K := 2 * (Fintype.card V) ^ 2 + 1
  have hK1 : 1 ≤ K := by omega
  obtain ⟨stack, isModeB, inv, hpot⟩ :=
    dfsRun_inv_prefix hG N s p₀ K hK1 (fun j hj _ ↦ hnone j hj)
  have hle := dfsPotential_le_of_inv inv
  omega

/-- The exact termination round `M` (first revisit to `s`) of the centralized DFS. -/
noncomputable def dfsTermTime [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) : ℕ :=
  Nat.find (dfs_exists_revisit hG N s p₀)

/-- At `M = dfsTermTime`, `1 ≤ M` and `(dfsRun M).loc = s`. -/
theorem dfsTermTime_spec [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    1 ≤ dfsTermTime hG N s p₀ ∧ (dfsRun N s p₀ (dfsTermTime hG N s p₀)).loc = s :=
  Nat.find_spec (dfs_exists_revisit hG N s p₀)

/-- For every intermediate step `0 < k < M`, `(dfsRun k).loc ≠ s`. -/
theorem dfsRun_loc_ne_of_lt [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hk0 : 0 < k) (hkM : k < dfsTermTime hG N s p₀) :
    (dfsRun N s p₀ k).loc ≠ s := by
  have hmin := Nat.find_min (dfs_exists_revisit hG N s p₀) hkM
  intro hloc
  exact hmin ⟨hk0, hloc⟩

/-- Upper bound `M ≤ 2 * |V|^2` on the DFS trajectory length. -/
theorem dfsTermTime_le [Fintype V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    dfsTermTime hG N s p₀ ≤ 2 * (Fintype.card V) ^ 2 := by
  have h1 := (dfsTermTime_spec hG N s p₀).1
  obtain ⟨stack, isModeB, inv, hpot⟩ := dfsRun_inv_prefix hG N s p₀ (dfsTermTime hG N s p₀) h1
    (fun j hj1 hjM ↦ dfsRun_loc_ne_of_lt hG N s p₀ hj1 hjM)
  exact le_trans hpot (dfsPotential_le_of_inv inv)

/-- At every step `1 ≤ k ≤ M`, `DfsInv` holds for some stack and arrival mode. -/
theorem dfsRun_inv_at [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ dfsTermTime hG N s p₀) :
    ∃ stack isModeB, DfsInv N s p₀ (dfsRun N s p₀ k) stack isModeB := by
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨stack, isModeB, inv, _⟩ := dfsRun_inv_prefix hG N s p₀ k hk1
    (fun j hj1 hjk ↦ dfsRun_loc_ne_of_lt hG N s p₀ hj1 (lt_of_lt_of_le hjk hkM))
  exact ⟨stack, isModeB, inv⟩

omit [Nontrivial V] in
/-- Explicit expression for `dfsRun N s p₀ 1`. -/
theorem dfsRun_one_eq (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    dfsRun N s p₀ 1 =
      { loc := portTarget N s p₀
        entryPort := (revPort N s p₀).val
        node := Function.update (fun _ ↦ dfsBlankNode) s
          { dfsBlankNode with dfsstat := 1, cld := p₀.val, lastin := 0, lastout := p₀.val } } := by
  rw [dfsRun_succ, dfsRun_zero]
  exact dfsOneStep_eq_of_local (by simp) (by simpa using dfsLocalStep_of_root s p₀ _ 0 dfsBlankNode)
    p₀.isLt

/-- Lower bound `3 ≤ M` (step `1` is at `t ≠ s`, and step `2` probes a neighbor of `t` distinct
from `s`). -/
theorem dfsTermTime_ge_three [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    3 ≤ dfsTermTime hG N s p₀ := by
  have hM1 := (dfsTermTime_spec hG N s p₀).1
  have hrun1 := dfsRun_one_eq N s p₀
  have hne1 : (dfsRun N s p₀ 1).loc ≠ s := by
    rw [hrun1]; exact portTarget_ne_self N s p₀
  have hM2 : 2 ≤ dfsTermTime hG N s p₀ := by
    by_contra hlt
    have hEq : dfsTermTime hG N s p₀ = 1 := by omega
    exact hne1 (hEq ▸ (dfsTermTime_spec hG N s p₀).2)
  have hne2 : (dfsRun N s p₀ 2).loc ≠ s := by
    set t := portTarget N s p₀
    have ht_ne_s : t ≠ s := portTarget_ne_self N s p₀
    have hdt : 2 ≤ G.degree t := two_le_degree_of_isEdgeConnected hG t
    set ep1 := (revPort N s p₀).val
    set nextP : ℕ := if ep1 = 0 then 1 else 0
    have hnextP_lt : nextP < G.degree t := by dsimp only [nextP]; split_ifs <;> omega
    have hnextP_ne : nextP ≠ ep1 := by dsimp only [nextP]; split_ifs <;> omega
    set nt' : DfsNodeState :=
      { dfsstat := 1, par := ep1, cld := nextP, lastin := ep1, lastout := nextP }
    have hloc_step : dfsLocalStep (G := G) s p₀ t (G.degree t) ep1
        (Function.update (fun _ ↦ dfsBlankNode) s
          { dfsBlankNode with dfsstat := 1, cld := p₀.val, lastin := 0, lastout := p₀.val } t) =
        (nextP, nt') := by
      rw [Function.update_of_ne ht_ne_s,
        dfsLocalStep_of_zero s p₀ _ ep1 ht_ne_s dfsBlankNode_dfsstat]
    have hrun2 : dfsRun N s p₀ 2 =
        { loc := portTarget N t ⟨nextP, hnextP_lt⟩
          entryPort := (revPort N t ⟨nextP, hnextP_lt⟩).val
          node := Function.update (dfsRun N s p₀ 1).node t nt' } := by
      rw [dfsRun_succ, hrun1]
      exact dfsOneStep_eq_of_local (fun h ↦ ht_ne_s h.1) hloc_step hnextP_lt
    rw [hrun2]
    dsimp only
    intro heq
    have hrev : portTarget N t (revPort N s p₀) = s := portTarget_revPort N s p₀
    exact hnextP_ne (portTarget_eq_portTarget_iff.mp (heq.trans hrev.symm))
  by_contra hlt
  have hEq : dfsTermTime hG N s p₀ = 2 := by omega
  exact hne2 (hEq ▸ (dfsTermTime_spec hG N s p₀).2)

/-! ### Step-by-step monotonicity and local update facts along `0 ≤ k < M` -/

/-- Any single step `k → k + 1` with `k < M` only modifies `(dfsRun k).loc`. -/
theorem dfsRun_node_ne_loc [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (_hk : k < dfsTermTime hG N s p₀) {w : V} (hw : w ≠ (dfsRun N s p₀ k).loc) :
    (dfsRun N s p₀ (k + 1)).node w = (dfsRun N s p₀ k).node w := by
  rw [dfsRun_succ]
  exact dfsOneStep_node_ne N s p₀ (dfsRun N s p₀ k) hw

/-- At step `k < M`, `dfsOneStep` executes `dfsLocalStep` with valid outgoing port
`dfsOutPort k < G.degree (dfsRun k).loc`. -/
theorem dfsRun_step_eq [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hk : k < dfsTermTime hG N s p₀) :
    ∃ hout : dfsOutPort N s p₀ k < G.degree (dfsRun N s p₀ k).loc,
      let st := dfsRun N s p₀ k
      let res := dfsLocalStep (G := G) s p₀ st.loc (G.degree st.loc) st.entryPort (st.node st.loc)
      dfsRun N s p₀ (k + 1) =
        { loc := portTarget N st.loc ⟨dfsOutPort N s p₀ k, hout⟩
          entryPort := (revPort N st.loc ⟨dfsOutPort N s p₀ k, hout⟩).val
          node := Function.update st.node st.loc res.2 } := by
  by_cases hk0 : k = 0
  · subst hk0
    have hout : dfsOutPort N s p₀ 0 < G.degree (dfsRun N s p₀ 0).loc := by
      rw [dfsOutPort_eq_fst, dfsRun_zero, dfsInit_loc, dfsInit_entryPort, dfsInit_node,
        dfsLocalStep_of_root]
      exact p₀.isLt
    refine ⟨hout, ?_⟩
    rw [dfsRun_succ]
    exact dfsOneStep_eq_of_local (by simp) rfl hout
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨stack, isModeB, inv⟩ := dfsRun_inv_at hG N s p₀ hk1 (le_of_lt hk)
    have hne : (dfsRun N s p₀ k).loc ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hk1 hk
    have hdu : 2 ≤ G.degree (dfsRun N s p₀ k).loc := two_le_degree_of_isEdgeConnected hG _
    have hout : dfsOutPort N s p₀ k < G.degree (dfsRun N s p₀ k).loc := by
      rw [dfsOutPort_eq_fst]
      by_cases h0 : ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).dfsstat = 0
      · rw [dfsLocalStep_of_zero s p₀ _ _ hne h0]; dsimp only; split_ifs <;> omega
      · by_cases h1 : ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).dfsstat = 1 ∧
            (dfsRun N s p₀ k).entryPort =
              ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).cld
        · by_cases h2 : (if ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).par =
              (dfsRun N s p₀ k).entryPort + 1
            then (dfsRun N s p₀ k).entryPort + 2
            else (dfsRun N s p₀ k).entryPort + 1) < G.degree (dfsRun N s p₀ k).loc
          · rw [dfsLocalStep_of_one_cld_lt s p₀ _ _ hne h1.1 h1.2 h2]; exact h2
          · rw [dfsLocalStep_of_one_cld_ge s p₀ _ _ hne h1.1 h1.2 h2]
            exact (inv.active_bounds _ ((inv.active_iff _).mp h1.1) hne).1
        · rw [dfsLocalStep_of_backtrack s p₀ _ _ hne h0 h1]
          exact inv.entry_lt
    refine ⟨hout, ?_⟩
    rw [dfsRun_succ]
    exact dfsOneStep_eq_of_local (by simp [hne]) rfl hout

omit [Nontrivial V] in
private theorem dfsLocalStep_updates (s : V) (p₀ : Fin (G.degree s)) (u : V) (d pIn : ℕ)
    (nu : DfsNodeState) :
    let res := dfsLocalStep (G := G) s p₀ u d pIn nu
    res.2.lastin = pIn ∧ res.2.lastout = res.1 ∧ res.2.dfsstat ≠ 0 := by
  by_cases hs : u = s
  · subst hs; rw [dfsLocalStep_of_root]; exact ⟨rfl, rfl, show (1 : Fin 3) ≠ 0 by decide⟩
  · by_cases h0 : nu.dfsstat = 0
    · rw [dfsLocalStep_of_zero s p₀ d pIn hs h0]
      exact ⟨rfl, rfl, show (1 : Fin 3) ≠ 0 by decide⟩
    · by_cases h1 : nu.dfsstat = 1 ∧ pIn = nu.cld
      · by_cases hlt : (if nu.par = pIn + 1 then pIn + 2 else pIn + 1) < d
        · rw [dfsLocalStep_of_one_cld_lt s p₀ d pIn hs h1.1 h1.2 hlt]; exact ⟨rfl, rfl, h0⟩
        · rw [dfsLocalStep_of_one_cld_ge s p₀ d pIn hs h1.1 h1.2 hlt]
          exact ⟨rfl, rfl, show (2 : Fin 3) ≠ 0 by decide⟩
      · rw [dfsLocalStep_of_backtrack s p₀ d pIn hs h0 h1]; exact ⟨rfl, rfl, h0⟩

/-- At step `k < M`, `lastin` and `lastout` at `u = (dfsRun k).loc` are updated to
`((dfsRun k).entryPort, dfsOutPort k)`, and `dfsstat u` becomes nonzero. -/
theorem dfsRun_step_updates_loc [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hk : k < dfsTermTime hG N s p₀) :
    let u := (dfsRun N s p₀ k).loc
    ((dfsRun N s p₀ (k + 1)).node u).lastin = (dfsRun N s p₀ k).entryPort ∧
    ((dfsRun N s p₀ (k + 1)).node u).lastout = dfsOutPort N s p₀ k ∧
    ((dfsRun N s p₀ (k + 1)).node u).dfsstat ≠ 0 := by
  obtain ⟨_, hstep⟩ := dfsRun_step_eq hG N s p₀ hk
  dsimp only at hstep ⊢
  rw [hstep]
  simp only [Function.update_self]
  exact dfsLocalStep_updates (G := G) s p₀ _ _ _ _

/-- Monotonicity of `dfsstat`, constancy of `par` (once visited, for `w ≠ s`), and monotonicity of
`cld` (while `dfsstat = 1`) along `0 ≤ k₁ ≤ k₂ ≤ M`. -/
theorem dfsRun_monotone [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ dfsTermTime hG N s p₀ →
      (∀ w, ((dfsRun N s p₀ k₁).node w).dfsstat.val ≤
        ((dfsRun N s p₀ k₂).node w).dfsstat.val) ∧
      (∀ w, ((dfsRun N s p₀ k₁).node w).dfsstat ≠ 0 → w ≠ s →
        ((dfsRun N s p₀ k₂).node w).par = ((dfsRun N s p₀ k₁).node w).par) ∧
      (∀ w, ((dfsRun N s p₀ k₁).node w).dfsstat = 1 →
        ((dfsRun N s p₀ k₁).node w).cld ≤ ((dfsRun N s p₀ k₂).node w).cld) := by
  have _ : Fintype V := Fintype.ofFinite V
  intro k₁ k₂ hle hM
  induction k₂ with
  | zero =>
    have hk1 : k₁ = 0 := by omega
    subst hk1
    exact ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | succ m ih =>
    by_cases hkm : k₁ = m + 1
    · subst hkm
      exact ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩
    · have hk1m : k₁ ≤ m := by omega
      have hmM : m < dfsTermTime hG N s p₀ := by omega
      obtain ⟨hstat_ih, hpar_ih, hcld_ih⟩ := ih hk1m (le_of_lt hmM)
      by_cases hm0 : m = 0
      · subst hm0
        have hk10 : k₁ = 0 := by omega
        subst hk10
        refine ⟨fun w ↦ ?_, fun w hw _ ↦ ?_, fun w hw ↦ ?_⟩
        · simp
        · simp at hw
        · simp at hw
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨stack, isModeB, inv⟩ := dfsRun_inv_at hG N s p₀ hm1 (le_of_lt hmM)
        have hnem : (dfsRun N s p₀ m).loc ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hm1 hmM
        obtain ⟨_, _, inv', _, hstat_s, hpar_s, hcld_s⟩ := dfsInv_step hG inv hnem
        rw [dfsRun_succ]
        refine ⟨fun w ↦ le_trans (hstat_ih w) (hstat_s w),
          fun w hw hws ↦ ?_, fun w hw ↦ ?_⟩
        · have hwm : ((dfsRun N s p₀ m).node w).dfsstat ≠ 0 := by
            intro h0
            have hle' := hstat_ih w
            rw [h0] at hle'
            exact hw (Fin.ext (by omega))
          exact (hpar_s w hwm hws).trans (hpar_ih w hw hws)
        · by_cases hwm1 : ((dfsRun N s p₀ m).node w).dfsstat = 1
          · exact le_trans (hcld_ih w hw) (hcld_s w hwm1)
          · have hwm2 : ((dfsRun N s p₀ m).node w).dfsstat = 2 := by
              have hle' := hstat_ih w
              rw [hw] at hle'
              have hlt' := ((dfsRun N s p₀ m).node w).dfsstat.isLt
              have hne1 : ((dfsRun N s p₀ m).node w).dfsstat.val ≠ 1 := fun h ↦ hwm1 (Fin.ext h)
              exact Fin.ext (by omega)
            have hwm2' : ((dfsOneStep N s p₀ (dfsRun N s p₀ m)).node w).dfsstat = 2 := by
              have hle' := hstat_s w
              rw [hwm2] at hle'
              have hlt' := ((dfsOneStep N s p₀ (dfsRun N s p₀ m)).node w).dfsstat.isLt
              exact Fin.ext (by omega)
            have hcld_eq1 : ((dfsRun N s p₀ m).node w).cld = G.degree w :=
              (inv.finished_bounds w hwm2).2.2
            have hcld_eq2 : ((dfsOneStep N s p₀ (dfsRun N s p₀ m)).node w).cld = G.degree w :=
              (inv'.finished_bounds w hwm2').2.2
            have := hcld_ih w hw
            omega

/-- Exact characterization of `V_dfs`: a vertex has nonzero `dfsstat` at step `M` iff it was
visited during `0 ≤ k < M`. -/
theorem dfsRun_visited_iff [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) (u : V) :
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat ≠ 0 ↔
      ∃ k, k < dfsTermTime hG N s p₀ ∧ (dfsRun N s p₀ k).loc = u := by
  constructor
  · intro hne
    have hstep : ∀ k, k ≤ dfsTermTime hG N s p₀ →
        ((dfsRun N s p₀ k).node u).dfsstat ≠ 0 →
        ∃ j, j < k ∧ (dfsRun N s p₀ j).loc = u := by
      intro k
      induction k with
      | zero => intro _ h0; simp at h0
      | succ m ih =>
        intro hm hne'
        by_cases hloc : (dfsRun N s p₀ m).loc = u
        · exact ⟨m, Nat.lt_succ_self m, hloc⟩
        · have heq := dfsRun_node_ne_loc hG N s p₀ (by omega) (Ne.symm hloc)
          rw [heq] at hne'
          obtain ⟨j, hjm, hjloc⟩ := ih (by omega) hne'
          exact ⟨j, Nat.lt_succ_of_lt hjm, hjloc⟩
    exact hstep (dfsTermTime hG N s p₀) le_rfl hne
  · rintro ⟨k, hkM, hloc⟩
    have h1 := (dfsRun_step_updates_loc hG N s p₀ hkM).2.2
    rw [hloc] at h1
    have hmono := (dfsRun_monotone hG N s p₀ (by omega : k + 1 ≤ dfsTermTime hG N s p₀) le_rfl).1 u
    intro h0
    rw [h0] at hmono
    exact h1 (Fin.ext (by omega))

/-- If `k < M` is the last visit to `u` (`∀ j, k < j → j < M → (dfsRun j).loc ≠ u`), then at step
`M`, `(lastin, lastout)` at `u` equals `((dfsRun k).entryPort, dfsOutPort k)`. -/
theorem dfsRun_lastVisit_lastInOut [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hkM : k < dfsTermTime hG N s p₀)
    (hlast : ∀ j, k < j → j < dfsTermTime hG N s p₀ →
      (dfsRun N s p₀ j).loc ≠ (dfsRun N s p₀ k).loc) :
    let u := (dfsRun N s p₀ k).loc
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).lastin = (dfsRun N s p₀ k).entryPort ∧
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).lastout = dfsOutPort N s p₀ k := by
  have hconst : ∀ m, k + 1 ≤ m → m ≤ dfsTermTime hG N s p₀ →
      (dfsRun N s p₀ m).node (dfsRun N s p₀ k).loc =
        (dfsRun N s p₀ (k + 1)).node (dfsRun N s p₀ k).loc := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ r ih =>
      intro hkr hrM
      by_cases heq : r = k
      · subst heq; rfl
      · have hne : (dfsRun N s p₀ k).loc ≠ (dfsRun N s p₀ r).loc :=
          (hlast r (by omega) (by omega)).symm
        rw [dfsRun_node_ne_loc hG N s p₀ (by omega) hne]
        exact ih (by omega) (by omega)
  have hfinal := hconst (dfsTermTime hG N s p₀) (by omega) le_rfl
  obtain ⟨hin, hout, _⟩ := dfsRun_step_updates_loc hG N s p₀ hkM
  dsimp only
  rw [hfinal]
  exact ⟨hin, hout⟩

/-! ### ITC cycle list extracted at termination `M` -/

/-- Specification of the Information Transfer Cycle (ITC) obtained at the end of the DFS phase:
a duplicate-free list `itc` of length `L ≥ 3`, starting with `itc[0] = s` and `itc[1] = t`,
matching `{u | dfsstat u = 1}`, and cyclically oriented by `cld` (forward) and `par` (backward,
with `par s := (dfsRun M).entryPort`). -/
theorem dfsItcList_spec [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s)) :
    let M := dfsTermTime hG N s p₀
    let stM := dfsRun N s p₀ M
    let parItc : V → ℕ := fun u ↦ if u = s then stM.entryPort else (stM.node u).par
    ∃ (itc : List V) (hlen : 3 ≤ itc.length),
      itc.Nodup ∧
      itc[0]'(by omega) = s ∧
      itc[1]'(by omega) = portTarget N s p₀ ∧
      (∀ u, (stM.node u).dfsstat = 1 ↔ u ∈ itc) ∧
      (∀ (i : ℕ) (hi : i < itc.length),
        let u := itc[i]
        ∃ (hcld : (stM.node u).cld < G.degree u) (hpar : parItc u < G.degree u),
          portTarget N u ⟨(stM.node u).cld, hcld⟩ =
            itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega)) ∧
          portTarget N u ⟨parItc u, hpar⟩ =
            itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) ∧
          parItc u ≠ (stM.node u).cld) := by
  set M := dfsTermTime hG N s p₀
  set stM := dfsRun N s p₀ M
  set parItc : V → ℕ := fun u ↦ if u = s then stM.entryPort else (stM.node u).par
  have hMspec := dfsTermTime_spec hG N s p₀
  obtain ⟨stack, isModeB, inv⟩ := dfsRun_inv_at hG N s p₀ hMspec.1 le_rfl
  have hmodeF : isModeB = false := by
    cases hb : isModeB with
    | false => rfl
    | true =>
      have hm := inv.mode_spec
      simp only [hb, ↓reduceIte] at hm
      exact absurd hMspec.2 hm.2.1
  subst hmodeF
  have hmode := inv.mode_spec
  simp only [Bool.false_eq_true, ↓reduceIte] at hmode
  obtain ⟨hprev_eq, htop_cld⟩ := hmode
  set itc := stack.reverse
  have hitc_len : itc.length = stack.length := List.length_reverse
  have hitc_nd : itc.Nodup := List.nodup_reverse.mpr inv.stack_nodup
  have hst_len1 : 0 < stack.length := List.length_pos_iff.mpr inv.stack_ne
  have htop_ne_s : stack.head inv.stack_ne ≠ s := by
    rw [← hprev_eq]
    have h1 := portTarget_ne_self N stM.loc ⟨stM.entryPort, inv.entry_lt⟩
    intro heq
    exact h1 (heq.trans hMspec.2.symm)
  have hst_ge2 : 2 ≤ stack.length := by
    by_contra hlt
    have h1 : stack.length = 1 := by omega
    have hhe : stack.head inv.stack_ne = stack.getLast inv.stack_ne := by
      rw [list_head_eq_zero, List.getLast_eq_getElem]
      congr 1; omega
    exact htop_ne_s (hhe.trans inv.stack_last)
  have hitc0 : itc[0]'(by omega) = s := by
    simp only [itc, List.getElem_reverse]
    have hidx : stack.length - 1 - 0 = stack.length - 1 := by omega
    simpa [hidx, List.getLast_eq_getElem inv.stack_ne] using inv.stack_last
  have hitc1 : itc[1]'(by omega) = portTarget N s p₀ := by
    simp only [itc, List.getElem_reverse]
    have hi : (stack.length - 1 - 1) + 1 < stack.length := by omega
    obtain ⟨_, hcp, _, hcld_tgt⟩ := inv.stack_links (stack.length - 1 - 1) hi
    have hlast_idx : stack[(stack.length - 1 - 1) + 1]'hi = s := by
      rw [← inv.stack_last, List.getLast_eq_getElem]
      congr 1; omega
    have hcld_s : (stM.node (stack[(stack.length - 1 - 1) + 1]'hi)).cld = p₀.val := by
      rw [hlast_idx, inv.s_cld]
    rw [← hcld_tgt]
    exact portTarget_eq_of_eq hlast_idx hcld_s hcp p₀.isLt
  have hst_ge3 : 3 ≤ stack.length := by
    by_contra hlt
    have h2 : stack.length = 2 := by omega
    have htop_bounds := inv.active_bounds _ (List.head_mem inv.stack_ne) htop_ne_s
    obtain ⟨hpc, _, hpar_tgt, _⟩ := inv.stack_links 0 (by omega)
    have h0_eq : stack[0]'(by omega) = stack.head inv.stack_ne :=
      (list_head_eq_zero stack inv.stack_ne).symm
    have h1_eq : stack[1]'(by omega) = s := by
      have hidx : stack[1]'(by omega) = stack[stack.length - 1]'(by omega) := by
        congr 1; omega
      rw [hidx, ← List.getLast_eq_getElem inv.stack_ne]
      exact inv.stack_last
    have hpar_s : portTarget N (stack.head inv.stack_ne)
        ⟨(stM.node (stack.head inv.stack_ne)).par, htop_bounds.1⟩ = s := by
      have ht := portTarget_eq_of_eq (N := N) h0_eq.symm (by rw [h0_eq]) htop_bounds.1 hpc
      exact ht.trans (hpar_tgt.trans h1_eq)
    have hcld_s : portTarget N (stack.head inv.stack_ne)
        ⟨(stM.node (stack.head inv.stack_ne)).cld, htop_bounds.2.1⟩ = s := by
      have h1 : portTarget N (stack.head inv.stack_ne)
          ⟨(stM.node (stack.head inv.stack_ne)).cld, htop_bounds.2.1⟩ = stM.loc :=
        portTarget_of_revPort_val hprev_eq htop_cld.symm
      exact h1.trans hMspec.2
    exact htop_bounds.2.2 (portTarget_eq_portTarget_iff.mp (hcld_s.trans hpar_s.symm))
  have hitc_ge3 : 3 ≤ itc.length := by rw [hitc_len]; exact hst_ge3
  have hlast_itc : itc[itc.length - 1]'(by omega) = stack.head inv.stack_ne := by
    simp only [itc, List.getElem_reverse, List.length_reverse]
    rw [list_head_eq_zero]
    congr 1; omega
  have hadj_link : ∀ (i : ℕ) (hi : i + 1 < itc.length),
      ∃ (hcld : (stM.node (itc[i]'(Nat.lt_of_succ_lt hi))).cld <
          G.degree (itc[i]'(Nat.lt_of_succ_lt hi)))
        (hpar : (stM.node itc[i + 1]).par < G.degree itc[i + 1]),
        portTarget N (itc[i]'(Nat.lt_of_succ_lt hi))
          ⟨(stM.node (itc[i]'(Nat.lt_of_succ_lt hi))).cld, hcld⟩ = itc[i + 1] ∧
        portTarget N itc[i + 1] ⟨(stM.node itc[i + 1]).par, hpar⟩ =
          itc[i]'(Nat.lt_of_succ_lt hi) := by
    intro i hi
    set j := stack.length - 1 - (i + 1)
    have hj : j + 1 < stack.length := by omega
    obtain ⟨hpc, hcp, hpar_t, hcld_t⟩ := inv.stack_links j hj
    have hci : itc[i + 1] = stack[j]'(Nat.lt_of_succ_lt hj) := by
      simp only [itc, List.getElem_reverse]
      congr 1
    have hpi : itc[i]'(Nat.lt_of_succ_lt hi) = stack[j + 1]'hj := by
      simp only [itc, List.getElem_reverse]
      congr 1; omega
    have hcld' : (stM.node (itc[i]'(Nat.lt_of_succ_lt hi))).cld <
        G.degree (itc[i]'(Nat.lt_of_succ_lt hi)) := hpi.symm ▸ hcp
    have hpar' : (stM.node itc[i + 1]).par < G.degree itc[i + 1] := hci.symm ▸ hpc
    refine ⟨hcld', hpar', ?_, ?_⟩
    · rw [hci, ← hcld_t]
      exact portTarget_eq_of_eq hpi (by rw [hpi]) hcld' hcp
    · rw [hpi, ← hpar_t]
      exact portTarget_eq_of_eq hci (by rw [hci]) hpar' hpc
  refine ⟨itc, hitc_ge3, hitc_nd, hitc0, hitc1, ?_, fun i hi ↦ ?_⟩
  · intro u
    rw [inv.active_iff u, List.mem_reverse]
  · set u := itc[i]
    have hnext_ne_prev : itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega)) ≠
        itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) := by
      refine list_nodup_getElem_ne hitc_nd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
      have h1 : (i + 1) % itc.length = if i + 1 < itc.length then i + 1 else 0 := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have heq : i + 1 = itc.length := by omega
          rw [heq, Nat.mod_self]
      have h2 : (i + itc.length - 1) % itc.length =
          if i = 0 then itc.length - 1 else i - 1 := by
        split_ifs with h
        · subst h; simp [Nat.mod_eq_of_lt (by omega : itc.length - 1 < itc.length)]
        · have heq : i + itc.length - 1 = (i - 1) + itc.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      split_ifs <;> omega
    have hcld_ex : ∃ hcld : (stM.node u).cld < G.degree u,
        portTarget N u ⟨(stM.node u).cld, hcld⟩ =
          itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega)) := by
      by_cases hil : i + 1 < itc.length
      · obtain ⟨hcld, _, htgt, _⟩ := hadj_link i hil
        refine ⟨hcld, ?_⟩
        rw [htgt]
        congr 1
        exact (Nat.mod_eq_of_lt hil).symm
      · have hil_eq : i = itc.length - 1 := by omega
        have hu_top : u = stack.head inv.stack_ne := by
          dsimp only [u]; rw [← hlast_itc]; congr 1
        have htop_b := inv.active_bounds _ (List.head_mem inv.stack_ne) htop_ne_s
        have hcld' : (stM.node u).cld < G.degree u := hu_top.symm ▸ htop_b.2.1
        refine ⟨hcld', ?_⟩
        have hmod0 : (i + 1) % itc.length = 0 := by
          have : i + 1 = itc.length := by omega
          rw [this, Nat.mod_self]
        have hrhs : itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega)) = s := by
          have h1 : itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega)) = itc[0]'(by omega) := by
            congr 1
          exact h1.trans hitc0
        rw [hrhs]
        have htgt1 : portTarget N u ⟨(stM.node u).cld, hcld'⟩ =
            portTarget N (stack.head inv.stack_ne)
              ⟨(stM.node (stack.head inv.stack_ne)).cld, htop_b.2.1⟩ :=
          portTarget_eq_of_eq hu_top (by rw [hu_top]) hcld' htop_b.2.1
        rw [htgt1]
        exact (portTarget_of_revPort_val hprev_eq htop_cld.symm).trans hMspec.2
    have hpar_ex : ∃ hpar : parItc u < G.degree u,
        portTarget N u ⟨parItc u, hpar⟩ =
          itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) := by
      by_cases hi0 : i = 0
      · have hus : u = s := by dsimp only [u]; rw [← hitc0]; congr 1
        have hpar_val : parItc u = stM.entryPort := by simp [parItc, hus]
        have hpar' : parItc u < G.degree u := by
          rw [hpar_val, hus, ← hMspec.2]
          exact inv.entry_lt
        refine ⟨hpar', ?_⟩
        have hmod : (i + itc.length - 1) % itc.length = itc.length - 1 := by
          subst hi0; simp [Nat.mod_eq_of_lt (by omega : itc.length - 1 < itc.length)]
        have hrhs : itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) =
            stack.head inv.stack_ne := by
          rw [← hlast_itc]; congr 1
        rw [hrhs, ← hprev_eq]
        exact portTarget_eq_of_eq (hus.trans hMspec.2.symm) hpar_val hpar' inv.entry_lt
      · have hu_ne_s : u ≠ s := by
          dsimp only [u]; rw [← hitc0]
          exact list_nodup_getElem_ne hitc_nd hi (by omega) hi0
        have hpar_val : parItc u = (stM.node u).par := by simp [parItc, hu_ne_s]
        have hi1 : (i - 1) + 1 < itc.length := by omega
        obtain ⟨_, hpar0, _, htgt0⟩ := hadj_link (i - 1) hi1
        have hu_idx : itc[(i - 1) + 1]'hi1 = u := by
          dsimp only [u]; congr 1; omega
        have hpar' : parItc u < G.degree u := by
          rw [hpar_val]; exact hu_idx ▸ hpar0
        refine ⟨hpar', ?_⟩
        have hmod : (i + itc.length - 1) % itc.length = i - 1 := by
          have : i + itc.length - 1 = (i - 1) + itc.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hrhs : itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) =
            itc[i - 1]'(Nat.lt_of_succ_lt hi1) := by congr 1
        rw [hrhs, ← htgt0]
        exact portTarget_eq_of_eq hu_idx.symm (by rw [hpar_val, hu_idx]) hpar' hpar0
    obtain ⟨hcld, hcld_tgt⟩ := hcld_ex
    obtain ⟨hpar, hpar_tgt⟩ := hpar_ex
    refine ⟨hcld, hpar, hcld_tgt, hpar_tgt, ?_⟩
    intro heq
    have hsame : portTarget N u ⟨(stM.node u).cld, hcld⟩ = portTarget N u ⟨parItc u, hpar⟩ :=
      portTarget_congr_val heq.symm
    rw [hcld_tgt, hpar_tgt] at hsame
    exact hnext_ne_prev hsame

/-! ### Claim 1 (`clm:lastinout`): Distinct visits have distinct `(lastin, lastout)` pairs -/

omit [Nontrivial V] in
private theorem dfsLocalStep_modeB_props (s : V) (p₀ : Fin (G.degree s))
    {u : V} (hne : u ≠ s) (d ep : ℕ) (nu : DfsNodeState)
    (h1 : nu.dfsstat = 1) (hce : ep = nu.cld) (hpar : ep ≠ nu.par) :
    let res := dfsLocalStep (G := G) s p₀ u d ep nu
    res.1 ≠ ep ∧ nu.cld < res.2.cld := by
  by_cases hlt : (if nu.par = ep + 1 then ep + 2 else ep + 1) < d
  · rw [dfsLocalStep_of_one_cld_lt s p₀ d ep hne h1 hce hlt]; dsimp only; split_ifs <;> omega
  · rw [dfsLocalStep_of_one_cld_ge s p₀ d ep hne h1 hce hlt]; dsimp only
    exact ⟨hpar.symm, by split_ifs <;> omega⟩

/-- **Claim 1** (`clm:lastinout`, `main.tex:724-744`): During the centralized DFS traversal
`0 < k₁ < k₂ < M`, if the agent visits the same node `u` at rounds `k₁` and `k₂`, then the
`(lastin, lastout)` port pairs written at `u` in rounds `k₁` and `k₂` are distinct. -/
theorem dfs_lastInOut_injective [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k₁ k₂ : ℕ} (hk1 : 0 < k₁) (h12 : k₁ < k₂) (hk2 : k₂ < dfsTermTime hG N s p₀)
    (hloc : (dfsRun N s p₀ k₁).loc = (dfsRun N s p₀ k₂).loc) :
    ((dfsRun N s p₀ k₁).entryPort, dfsOutPort N s p₀ k₁) ≠
      ((dfsRun N s p₀ k₂).entryPort, dfsOutPort N s p₀ k₂) := by
  set M := dfsTermTime hG N s p₀
  have hne : (dfsRun N s p₀ k₁).loc ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hk1 (lt_trans h12 hk2)
  obtain ⟨stack1, isModeB1, inv1⟩ := dfsRun_inv_at hG N s p₀ hk1 (le_of_lt (lt_trans h12 hk2))
  obtain ⟨stack2, isModeB2, inv2⟩ := dfsRun_inv_at hG N s p₀ (by omega) (le_of_lt hk2)
  have hmono12 := dfsRun_monotone hG N s p₀ (le_of_lt h12) (le_of_lt hk2)
  have hmodeB_props : ∀ (k : ℕ) (hk : 0 < k) (hkM : k < M) (stack : List V)
      (inv : DfsInv N s p₀ (dfsRun N s p₀ k) stack true),
      dfsOutPort N s p₀ k ≠ (dfsRun N s p₀ k).entryPort ∧
      (dfsRun N s p₀ k).entryPort = ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).cld ∧
      (dfsRun N s p₀ k).entryPort ≠ ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).par ∧
      ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).cld <
        ((dfsRun N s p₀ (k + 1)).node (dfsRun N s p₀ k).loc).cld := by
    intro k hk hkM stack inv
    have hnek : (dfsRun N s p₀ k).loc ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hk hkM
    have hm := inv.mode_spec
    simp only [↓reduceIte] at hm
    obtain ⟨htop, _, hep_cld, _, _⟩ := hm
    have hmem : (dfsRun N s p₀ k).loc ∈ stack := htop ▸ List.head_mem inv.stack_ne
    have hstat1 : ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).dfsstat = 1 :=
      (inv.active_iff _).mpr hmem
    have hb := inv.active_bounds _ hmem hnek
    have hpar_ne : (dfsRun N s p₀ k).entryPort ≠
        ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).par := hep_cld ▸ hb.2.2
    have hlocp := dfsLocalStep_modeB_props (G := G) s p₀ hnek
      (G.degree (dfsRun N s p₀ k).loc) (dfsRun N s p₀ k).entryPort
      ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc) hstat1 hep_cld hpar_ne
    obtain ⟨_, hstep⟩ := dfsRun_step_eq hG N s p₀ hkM
    refine ⟨hlocp.1, hep_cld, hpar_ne, ?_⟩
    dsimp only at hstep
    rw [hstep]
    simp only [Function.update_self]
    exact hlocp.2
  have hmodeFold_props : ∀ (k : ℕ) (hk : 0 < k) (hkM : k < M) (stack : List V)
      (inv : DfsInv N s p₀ (dfsRun N s p₀ k) stack false)
      (hvis : ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).dfsstat ≠ 0),
      dfsOutPort N s p₀ k = (dfsRun N s p₀ k).entryPort ∧
      (dfsRun N s p₀ k).entryPort ≠ ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).par := by
    intro k hk hkM stack inv hvis
    have hnek : (dfsRun N s p₀ k).loc ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hk hkM
    obtain ⟨hpar_ne, hcld_ne⟩ := dfsInv_modeF_old_ports inv hnek hvis
    refine ⟨?_, hpar_ne⟩
    have hnot : ¬ (((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).dfsstat = 1 ∧
        (dfsRun N s p₀ k).entryPort = ((dfsRun N s p₀ k).node (dfsRun N s p₀ k).loc).cld) := by
      rintro ⟨h1, hc⟩; exact hcld_ne h1 hc
    rw [dfsOutPort_eq_fst, dfsLocalStep_of_backtrack s p₀ _ _ hnek hvis hnot]
  by_cases hfirst : ((dfsRun N s p₀ k₁).node (dfsRun N s p₀ k₁).loc).dfsstat = 0
  · -- Case 1: `k₁` is the first visit to `u` (`lastin(k₁) = par_u ≠ lastin(k₂)`).
    have hpar_after : ((dfsRun N s p₀ (k₁ + 1)).node (dfsRun N s p₀ k₁).loc).par =
        (dfsRun N s p₀ k₁).entryPort := by
      obtain ⟨_, hstep⟩ := dfsRun_step_eq hG N s p₀ (lt_trans h12 hk2)
      dsimp only at hstep
      rw [hstep]
      simp only [Function.update_self]
      rw [dfsLocalStep_of_zero s p₀ _ _ hne hfirst]
    have hvis_after : ((dfsRun N s p₀ (k₁ + 1)).node (dfsRun N s p₀ k₁).loc).dfsstat ≠ 0 :=
      (dfsRun_step_updates_loc hG N s p₀ (lt_trans h12 hk2)).2.2
    have hpar2 : ((dfsRun N s p₀ k₂).node (dfsRun N s p₀ k₁).loc).par =
        (dfsRun N s p₀ k₁).entryPort :=
      ((dfsRun_monotone hG N s p₀ (by omega : k₁ + 1 ≤ k₂) (le_of_lt hk2)).2.1
        _ hvis_after hne).trans hpar_after
    have hvis2 : ((dfsRun N s p₀ k₂).node (dfsRun N s p₀ k₁).loc).dfsstat ≠ 0 := by
      have hm := (dfsRun_monotone hG N s p₀ (by omega : k₁ + 1 ≤ k₂) (le_of_lt hk2)).1
        (dfsRun N s p₀ k₁).loc
      intro h0; rw [h0] at hm; exact hvis_after (Fin.ext (by omega))
    have hin2_ne_par : (dfsRun N s p₀ k₂).entryPort ≠
        ((dfsRun N s p₀ k₂).node (dfsRun N s p₀ k₁).loc).par := by
      cases isModeB2 with
      | false =>
        have h := (hmodeFold_props k₂ (by omega) hk2 stack2 inv2 (hloc ▸ hvis2)).2
        exact hloc ▸ h
      | true =>
        have h := (hmodeB_props k₂ (by omega) hk2 stack2 inv2).2.2.1
        exact hloc ▸ h
    intro heq
    have hin_eq : (dfsRun N s p₀ k₁).entryPort = (dfsRun N s p₀ k₂).entryPort :=
      congrArg Prod.fst heq
    exact hin2_ne_par (hin_eq.symm.trans hpar2.symm)
  · have hvis2 : ((dfsRun N s p₀ k₂).node (dfsRun N s p₀ k₁).loc).dfsstat ≠ 0 := by
      have hm := hmono12.1 (dfsRun N s p₀ k₁).loc
      intro h0; rw [h0] at hm; exact hfirst (Fin.ext (by omega))
    cases isModeB1 with
    | true =>
      obtain ⟨hout1_ne, hep1_cld, _, hcld_inc⟩ :=
        hmodeB_props k₁ hk1 (lt_trans h12 hk2) stack1 inv1
      cases isModeB2 with
      | false =>
        have hout2_eq := (hmodeFold_props k₂ (by omega) hk2 stack2 inv2 (hloc ▸ hvis2)).1
        intro heq
        have hin_eq := congrArg Prod.fst heq
        have hout_eq := congrArg Prod.snd heq
        exact hout1_ne (hout_eq.trans (hout2_eq.trans hin_eq.symm))
      | true =>
        obtain ⟨_, hep2_cld, _, _⟩ := hmodeB_props k₂ (by omega) hk2 stack2 inv2
        have hstat1_u : ((dfsRun N s p₀ k₁).node (dfsRun N s p₀ k₁).loc).dfsstat = 1 := by
          have hm := inv1.mode_spec
          simp only [↓reduceIte] at hm
          exact (inv1.active_iff _).mpr (hm.1 ▸ List.head_mem inv1.stack_ne)
        have hstat2_u : ((dfsRun N s p₀ k₂).node (dfsRun N s p₀ k₁).loc).dfsstat = 1 := by
          have hm := inv2.mode_spec
          simp only [↓reduceIte] at hm
          rw [hloc]
          exact (inv2.active_iff _).mpr (hm.1 ▸ List.head_mem inv2.stack_ne)
        have hstat_after : ((dfsRun N s p₀ (k₁ + 1)).node (dfsRun N s p₀ k₁).loc).dfsstat = 1 := by
          have hle1 := (dfsRun_monotone hG N s p₀ (by omega : k₁ ≤ k₁ + 1)
            (by omega)).1 (dfsRun N s p₀ k₁).loc
          have hle2 := (dfsRun_monotone hG N s p₀ (by omega : k₁ + 1 ≤ k₂)
            (le_of_lt hk2)).1 (dfsRun N s p₀ k₁).loc
          rw [hstat1_u] at hle1
          rw [hstat2_u] at hle2
          exact Fin.ext (by omega)
        have hcld_mono := (dfsRun_monotone hG N s p₀ (by omega : k₁ + 1 ≤ k₂)
          (le_of_lt hk2)).2.2 _ hstat_after
        intro heq
        have hin_eq : (dfsRun N s p₀ k₁).entryPort = (dfsRun N s p₀ k₂).entryPort :=
          congrArg Prod.fst heq
        have hep2_cld' : (dfsRun N s p₀ k₂).entryPort =
            ((dfsRun N s p₀ k₂).node (dfsRun N s p₀ k₁).loc).cld := by
          rw [hloc]; exact hep2_cld
        omega
    | false =>
      obtain ⟨hout1_eq, _⟩ := hmodeFold_props k₁ hk1 (lt_trans h12 hk2) stack1 inv1 hfirst
      cases isModeB2 with
      | true =>
        have hout2_ne := (hmodeB_props k₂ (by omega) hk2 stack2 inv2).1
        intro heq
        have hin_eq := congrArg Prod.fst heq
        have hout_eq := congrArg Prod.snd heq
        exact hout2_ne (hout_eq.symm.trans (hout1_eq.trans hin_eq))
      | false =>
        intro heq
        have hin_eq : (dfsRun N s p₀ k₁).entryPort = (dfsRun N s p₀ k₂).entryPort :=
          congrArg Prod.fst heq
        have hm1 := inv1.mode_spec
        have hm2 := inv2.mode_spec
        simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2
        set w := portTarget N (dfsRun N s p₀ k₁).loc ⟨(dfsRun N s p₀ k₁).entryPort, inv1.entry_lt⟩
        have hw_eq2 : portTarget N (dfsRun N s p₀ k₂).loc
            ⟨(dfsRun N s p₀ k₂).entryPort, inv2.entry_lt⟩ = w :=
          portTarget_eq_of_eq hloc.symm hin_eq.symm inv2.entry_lt inv1.entry_lt
        have hrev_eq2 : (revPort N (dfsRun N s p₀ k₂).loc
            ⟨(dfsRun N s p₀ k₂).entryPort, inv2.entry_lt⟩).val =
            (revPort N (dfsRun N s p₀ k₁).loc ⟨(dfsRun N s p₀ k₁).entryPort, inv1.entry_lt⟩).val :=
          revPort_val_eq_of_eq hloc.symm hin_eq.symm inv2.entry_lt inv1.entry_lt
        have hw_stat2 : ((dfsRun N s p₀ k₂).node w).dfsstat = 1 :=
          (inv2.active_iff w).mpr (hw_eq2 ▸ hm2.1 ▸ List.head_mem inv2.stack_ne)
        have hw_cld2 : ((dfsRun N s p₀ k₂).node w).cld =
            (revPort N (dfsRun N s p₀ k₁).loc
              ⟨(dfsRun N s p₀ k₁).entryPort, inv1.entry_lt⟩).val := by
          rw [← hrev_eq2, ← hm2.2, ← hm2.1, hw_eq2]
        obtain ⟨hout1, hstep1⟩ := dfsRun_step_eq hG N s p₀ (lt_trans h12 hk2)
        have hloc_k1p1 : (dfsRun N s p₀ (k₁ + 1)).loc = w := by
          dsimp only at hstep1
          rw [hstep1]
          exact portTarget_congr_val hout1_eq
        have hep_k1p1 : (dfsRun N s p₀ (k₁ + 1)).entryPort =
            (revPort N (dfsRun N s p₀ k₁).loc
              ⟨(dfsRun N s p₀ k₁).entryPort, inv1.entry_lt⟩).val := by
          dsimp only at hstep1
          rw [hstep1]
          exact revPort_val_congr hout1_eq
        have hw_ne_u : w ≠ (dfsRun N s p₀ k₁).loc :=
          portTarget_ne_self N (dfsRun N s p₀ k₁).loc ⟨(dfsRun N s p₀ k₁).entryPort, inv1.entry_lt⟩
        have hk2_ge : k₁ + 2 ≤ k₂ := by
          by_contra hlt
          have heq_k : k₂ = k₁ + 1 := by omega
          have hloc_eq : (dfsRun N s p₀ (k₁ + 1)).loc = (dfsRun N s p₀ k₁).loc :=
            heq_k ▸ hloc.symm
          exact hw_ne_u (hloc_k1p1.symm.trans hloc_eq)
        have hk1p1_ltM : k₁ + 1 < M := by omega
        have hw_ne_s : w ≠ s := hloc_k1p1 ▸ dfsRun_loc_ne_of_lt hG N s p₀ (by omega) hk1p1_ltM
        have hw_stat_k1p1 : ((dfsRun N s p₀ (k₁ + 1)).node w).dfsstat = 1 := by
          rw [dfsRun_node_ne_loc hG N s p₀ (lt_trans h12 hk2) hw_ne_u]
          apply (inv1.active_iff w).mpr
          rw [show w = stack1.head inv1.stack_ne from hm1.1]
          exact List.head_mem inv1.stack_ne
        have hw_cld_k1p1 : ((dfsRun N s p₀ (k₁ + 1)).node w).cld =
            (revPort N (dfsRun N s p₀ k₁).loc
              ⟨(dfsRun N s p₀ k₁).entryPort, inv1.entry_lt⟩).val := by
          rw [dfsRun_node_ne_loc hG N s p₀ (lt_trans h12 hk2) hw_ne_u]
          exact (congrArg (fun x ↦ ((dfsRun N s p₀ k₁).node x).cld) hm1.1).trans hm1.2
        -- Obtain `DfsInv` at `k₁ + 1` for `par w ≠ cld w`, then apply `dfsLocalStep_modeB_props`.
        obtain ⟨stack1p, isModeB1p, inv1p⟩ :=
          dfsRun_inv_at hG N s p₀ (by omega) (le_of_lt hk1p1_ltM)
        have hw_par_ne : ((dfsRun N s p₀ (k₁ + 1)).node w).cld ≠
            ((dfsRun N s p₀ (k₁ + 1)).node w).par :=
          (inv1p.active_bounds w ((inv1p.active_iff w).mp hw_stat_k1p1) hw_ne_s).2.2
        have hcond_eq : (dfsRun N s p₀ (k₁ + 1)).entryPort =
            ((dfsRun N s p₀ (k₁ + 1)).node w).cld := hep_k1p1.trans hw_cld_k1p1.symm
        have hlocp := dfsLocalStep_modeB_props (G := G) s p₀ hw_ne_s
          (G.degree w) (dfsRun N s p₀ (k₁ + 1)).entryPort
          ((dfsRun N s p₀ (k₁ + 1)).node w) hw_stat_k1p1 hcond_eq (hcond_eq ▸ hw_par_ne)
        obtain ⟨_, hstep2⟩ := dfsRun_step_eq hG N s p₀ hk1p1_ltM
        have hcld_inc : ((dfsRun N s p₀ (k₁ + 1)).node w).cld <
            ((dfsRun N s p₀ (k₁ + 2)).node w).cld := by
          dsimp only at hstep2
          rw [hstep2]
          dsimp only
          rw [hloc_k1p1, Function.update_self]
          exact hlocp.2
        have hw_stat_k1p2 : ((dfsRun N s p₀ (k₁ + 2)).node w).dfsstat = 1 := by
          have hle1 := (dfsRun_monotone hG N s p₀ (by omega : k₁ + 1 ≤ k₁ + 2) (by omega)).1 w
          have hle2 := (dfsRun_monotone hG N s p₀ hk2_ge (le_of_lt hk2)).1 w
          rw [hw_stat_k1p1] at hle1
          rw [hw_stat2] at hle2
          exact Fin.ext (by omega)
        have hcld_mono := (dfsRun_monotone hG N s p₀ hk2_ge (le_of_lt hk2)).2.2 w hw_stat_k1p2
        omega

end Trajectory

end Papers.arxiv_2211_00332
