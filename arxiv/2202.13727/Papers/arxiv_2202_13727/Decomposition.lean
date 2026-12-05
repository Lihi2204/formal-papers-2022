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

public import Papers.arxiv_2202_13727.DecompositionInv
import Mathlib.Tactic.Linarith

/-!
# Correctness of the Linear-Time Tree-Bipartite Decomposition (Lemma 1)

This module proves that `buildTBD` (defined in `DecompositionCore.lean`) computes a valid
tree-bipartite decomposition of any connected graph `G` on `Fin n` in `O(m)` time, establishing
Lemma 1 (`lem1`) of `arXiv:2202.13727`, together with its abstract finite-graph existence
corollary `exists_treeBipartiteDecomp`.

## Main definitions

* `tbdFinsets`: converts `List (TBDComp n)` to `List (Finset (Fin n))`.

## Main results

* `buildTBD_spec`: full structural specification of `buildTBD` (`IsTreeBipartiteDecomp`, exact
  `isIOC ↔ IsIOCTree` characterization, witnessing `iocRoot`, duplicate-free nonempty vertex
  lists, and `O(n + m)` time bound).
* `lemma_1_tree_bipartite_decomp`: Lemma 1 of `arXiv:2202.13727` (`O(m)`-time construction of a
  tree-bipartite decomposition for every connected graph with `m ≥ 1`).
* `exists_treeBipartiteDecomp`: existence of a tree-bipartite decomposition on any finite
  connected simple graph `G : SimpleGraph V`.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

/-- Converts the computable component list returned by `buildTBD` into `List (Finset (Fin n))`. -/
def tbdFinsets {n : ℕ} (comps : List (TBDComp n)) : List (Finset (Fin n)) :=
  comps.map fun c => c.verts.toFinset

/-- Length of `tbdFinsets comps`. -/
theorem tbdFinsets_length {n : ℕ} (comps : List (TBDComp n)) :
    (tbdFinsets comps).length = comps.length :=
  List.length_map _

/-- Element access on `tbdFinsets comps`. -/
theorem tbdFinsets_getElem {n : ℕ} (comps : List (TBDComp n)) (i : ℕ)
    (hi : i < (tbdFinsets comps).length) :
    (tbdFinsets comps)[i]'hi =
      (comps[i]'(by rwa [tbdFinsets_length] at hi)).verts.toFinset :=
  List.getElem_map ..

/-- Reversed-list specification helper for `buildTBD`: proves partition, disjointness,
validity, and last-component properties on `compsRev` prior to reversal. -/
private theorem buildTBD_compsRev_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (hconn : G.Connected) :
    ∃ (r₀ : Fin n) (compsRev : List (TBDComp n)),
      (buildTBD A.adj).ret = compsRev.reverse ∧
      compsRev ≠ [] ∧
      (∀ c ∈ compsRev, c.verts.Nodup ∧ c.verts ≠ []) ∧
      (compsRev.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset) ∧
      (∀ v : Fin n, ∃ c ∈ compsRev, v ∈ c.verts) ∧
      (∀ (idx : ℕ) (hidx : idx < compsRev.length),
        idx ≠ 0 → CompValidAt G r₀ compsRev idx hidx ∧
          ((compsRev[idx]'hidx).isIOC = false → r₀ ∉ (compsRev[idx]'hidx).verts)) ∧
      (∀ (h0 : 0 < compsRev.length),
        (compsRev[0]'h0).isIOC = false ∧
        (IsCBGraph (G.induce ((compsRev[0]'h0).verts.toFinset : Set (Fin n))) ∨
          (G.induce ((compsRev[0]'h0).verts.toFinset : Set (Fin n))).IsTree)) := by
  have hn : 0 < n := by
    obtain ⟨v⟩ := hconn.nonempty
    exact Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 v)
  let r₀ : Fin n := ⟨0, hn⟩
  obtain ⟨hinv, _, _⟩ := runDFS_spec A [r₀]
  obtain ⟨hall, _, hroot⟩ := runDFS_connected_single_root A hconn r₀
  set st := (runDFS A.adj [r₀]).ret
  let fuel := 3 * n + 1
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hanc_r0 : ∀ v : Fin n, IsAnc st.parent r₀ v := by
    have hgen : ∀ (d : ℕ) (v : Fin n), st.depth[v] = d → IsAnc st.parent r₀ v := by
      intro d
      induction d with
      | zero =>
        intro v hd0
        have hpv := (hinv.depth_zero_iff v (hall v)).mp hd0
        have heq := (hroot v).mp hpv
        exact heq ▸ IsAnc.refl _ _
      | succ d ih =>
        intro v hds
        have hnp : v ≠ st.parent[v] := fun h => by
          have := (hinv.depth_zero_iff v (hall v)).mpr h.symm; omega
        have hd := hstep_d v hnp
        exact (ih st.parent[v] (by omega)).trans (IsAnc.of_parent hnp)
    intro v; exact hgen st.depth[v] v rfl
  have hanc_idx : ∀ {u v : Fin n}, IsAnc st.parent u v → u ≠ v →
      st.preorder.idxOf v < st.preorder.idxOf u := by
    have hgen : ∀ (d : ℕ) (u v : Fin n),
        IsAnc st.parent u v → u ≠ v → st.depth[v] - st.depth[u] = d →
        st.preorder.idxOf v < st.preorder.idxOf u := by
      intro d
      induction d with
      | zero =>
        intro u v hanc hne hd0
        have hlt := hanc.depth_lt_of_ne hstep_d hne; omega
      | succ d ih =>
        intro u v hanc hne hd
        obtain ⟨hnp, hanc'⟩ := hanc.to_parent_of_ne hne
        have hord := hinv.preorder_order v (hall v) hnp
        have hdv := hstep_d v hnp
        by_cases hup : u = st.parent[v]
        · rw [hup]; exact hord
        · have hlt := hanc'.depth_lt_of_ne hstep_d hup
          exact hord.trans (ih u st.parent[v] hanc' hup (by omega))
    intro u v hanc hne; exact hgen (st.depth[v] - st.depth[u]) u v hanc hne rfl
  have hfold : ∀ (L : List (Fin n)) (s : TBDState n),
      L.Nodup →
      (∀ u ∈ L, ∀ v ∈ L, IsAnc st.parent v u → v ≠ u → L.idxOf u < L.idxOf v) →
      (∀ u v : Fin n, IsAnc st.parent v u → u ∈ L → v ∈ L) →
      TBDInv G A st r₀ L s →
      TBDInv G A st r₀ [] (listFoldM L s (processTBDVertex A.adj st fuel)).ret := by
    intro L
    induction L with
    | nil => intro s _ _ _ hs; simpa using hs
    | cons r rs ih =>
      intro s hnd hord hup hs
      obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
      have hs1 := processTBDVertex_preserves_tbdInv hinv hall hroot hnd hord hup hs
      have hrs_ord : ∀ u ∈ rs, ∀ v ∈ rs, IsAnc st.parent v u → v ≠ u →
          rs.idxOf u < rs.idxOf v := by
        intro u hu v hv hvu hne
        have hlt := hord u (List.mem_cons_of_mem r hu) v (List.mem_cons_of_mem r hv) hvu hne
        have hru : r ≠ u := fun h => hr_not (h ▸ hu)
        have hrv : r ≠ v := fun h => hr_not (h ▸ hv)
        rw [List.idxOf_cons_ne _ hru, List.idxOf_cons_ne _ hrv] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have hrs_up : ∀ u v : Fin n, IsAnc st.parent v u → u ∈ rs → v ∈ rs := by
        intro u v hvu hu
        have hv_mem := hup u v hvu (List.mem_cons_of_mem r hu)
        rcases List.mem_cons.mp hv_mem with rfl | hv'
        · exfalso
          have hne : v ≠ u := fun h => hr_not (h ▸ hu)
          have hlt := hord u (List.mem_cons_of_mem v hu) v List.mem_cons_self hvu hne
          rw [List.idxOf_cons_self] at hlt; omega
        · exact hv'
      simp only [listFoldM_cons_ret]
      exact ih _ hrs_nd hrs_ord hrs_up hs1
  let s0 : TBDState n := ⟨(vinit n false).ret, (vinit n none).ret, (vinit n none).ret, []⟩
  have hs0_f : ∀ v : Fin n, s0.removed[v] = false := fun v => by
    change (Vector.replicate n false)[v.val] = false; simp
  have hs0_inv : TBDInv G A st r₀ st.preorder s0 :=
    { dc := downwardClosed_iff.mpr fun u _ _ hu => by rw [hs0_f u] at hu; cases hu
      todo_unrem := fun u _ => hs0_f u
      comps_nodup := by simp [s0]
      comps_disj := List.Pairwise.nil
      comps_cover_rem := fun v => by simp [s0]
      comps_valid := fun idx hidx => by simp [s0] at hidx
      done_tree_edges := fun v hv => absurd ((hinv.mem_preorder_iff v).mpr (hall v)) hv
      maxOdd_sound := fun v hv => absurd ((hinv.mem_preorder_iff v).mpr (hall v)) hv
      maxOdd_complete := fun v hv => absurd ((hinv.mem_preorder_iff v).mpr (hall v)) hv
      maxEven_sound := fun v hv => absurd ((hinv.mem_preorder_iff v).mpr (hall v)) hv
      maxEven_complete := fun v hv => absurd ((hinv.mem_preorder_iff v).mpr (hall v)) hv }
  have hsEnd_inv : TBDInv G A st r₀ []
      (listFoldM st.preorder s0 (processTBDVertex A.adj st fuel)).ret :=
    hfold st.preorder s0 hinv.preorder_nodup (fun u _ v _ hvu hne => hanc_idx hvu hne)
      (fun u v _ _ => (hinv.mem_preorder_iff v).mpr (hall v)) hs0_inv
  set sEnd := (listFoldM st.preorder s0 (processTBDVertex A.adj st fuel)).ret
  have hbuild_ret : (buildTBD A.adj).ret = (finishTBD st fuel sEnd r₀).ret :=
    buildTBD_ret_pos A.adj hn
  set compsRev :=
    if sEnd.removed[r₀] then sEnd.compsRev
    else ⟨(collectSubtree st.children fuel sEnd.removed r₀).ret.2, false, none⟩ :: sEnd.compsRev
  have hfin_ret : (finishTBD st fuel sEnd r₀).ret = compsRev.reverse :=
    finishTBD_ret st fuel sEnd r₀
  refine ⟨r₀, compsRev, hbuild_ret.trans hfin_ret, ?_⟩
  cases hr0 : sEnd.removed[r₀]
  · have hcr_eq : compsRev =
        ⟨(collectSubtree st.children fuel sEnd.removed r₀).ret.2, false, none⟩ ::
          sEnd.compsRev := by simp [compsRev, hr0]
    rw [hcr_eq]
    obtain ⟨hnd0, hr0_in, hacc_iff, _, _⟩ :=
      collectSubtree_spec (fuel := fuel) hinv hall hsEnd_inv.dc hr0
        (by have := remPot_le_three_mul hinv sEnd.removed; omega)
    set res := (collectSubtree st.children fuel sEnd.removed r₀).ret
    have hset0 : (res.2.toFinset : Set (Fin n)) = survSub st sEnd.removed r₀ := by
      ext x; simp [mem_survSub, hacc_iff]
    have htree0 : (G.induce (res.2.toFinset : Set (Fin n))).IsTree := by
      rw [hset0]
      exact ⟨connected_induce_survSub hinv hall hsEnd_inv.dc hr0,
        isAcyclic_induce_of_tree_edges hinv hall (hsEnd_inv.done_tree_edges r₀ (by simp) hr0)⟩
    have hdisj0 : ∀ c' ∈ sEnd.compsRev, Disjoint res.2.toFinset c'.verts.toFinset := by
      intro c' hc'
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [List.mem_toFinset] at hx1 hx2
      have hxu := ((hacc_iff x).mp hx1).2
      have hxr := (hsEnd_inv.comps_cover_rem x).mpr ⟨c', hc', hx2⟩
      rw [hxu] at hxr; cases hxr
    refine ⟨List.cons_ne_nil _ _, fun c hc => ?_,
      List.pairwise_cons.mpr ⟨hdisj0, hsEnd_inv.comps_disj⟩, fun v => ?_,
      fun idx hidx hne0 => ?_, fun _ => ⟨rfl, Or.inr htree0⟩⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hnd0, List.ne_nil_of_mem hr0_in⟩
      · exact hsEnd_inv.comps_nodup c hc'
    · cases hrv : sEnd.removed[v] with
      | true =>
        obtain ⟨c, hc, hv⟩ := (hsEnd_inv.comps_cover_rem v).mp hrv
        exact ⟨c, List.mem_cons_of_mem _ hc, hv⟩
      | false =>
        exact ⟨⟨res.2, false, none⟩, List.mem_cons_self, (hacc_iff v).mpr ⟨hanc_r0 v, hrv⟩⟩
    · cases idx with
      | zero => exact absurd rfl hne0
      | succ idx' =>
        have hlt' := Nat.lt_of_succ_lt_succ hidx
        refine ⟨compValidAt_cons_succ hlt' (hsEnd_inv.comps_valid idx' hlt'), fun _ hmem => ?_⟩
        have := (hsEnd_inv.comps_cover_rem r₀).mpr ⟨_, List.getElem_mem hlt', hmem⟩
        rw [hr0] at this; cases this
  · have hcr_eq : compsRev = sEnd.compsRev := by simp [compsRev, hr0]
    rw [hcr_eq]
    have hall_rem : ∀ v : Fin n, sEnd.removed[v] = true := fun v =>
      hsEnd_inv.dc.apply (hanc_r0 v) hr0
    have hcov_all : ∀ v : Fin n, ∃ c ∈ sEnd.compsRev, v ∈ c.verts := fun v =>
      (hsEnd_inv.comps_cover_rem v).mp (hall_rem v)
    have hne_nil : sEnd.compsRev ≠ [] := by
      intro hemp
      obtain ⟨c, hc, _⟩ := hcov_all r₀
      rw [hemp] at hc; cases hc
    have h0_pos : 0 < sEnd.compsRev.length := List.length_pos_of_ne_nil hne_nil
    have h0_val := compValidAt_iff.mp (hsEnd_inv.comps_valid 0 h0_pos)
    dsimp only at h0_val
    have h0_not_ioc : (sEnd.compsRev[0]'h0_pos).isIOC = false := by
      cases hio : (sEnd.compsRev[0]'h0_pos).isIOC with
      | false => rfl
      | true =>
        simp only [hio, ↓reduceIte] at h0_val
        obtain ⟨_, r, _, hnot, _, _⟩ := h0_val
        obtain ⟨c, hc, hrc⟩ := hcov_all r
        rw [List.mem_iff_getElem] at hc
        obtain ⟨k, hk, rfl⟩ := hc
        exact absurd hrc (hnot k (Nat.zero_le k) hk)
    simp only [h0_not_ioc, Bool.false_eq_true, ↓reduceIte] at h0_val
    have hr0_in_0 : r₀ ∈ (sEnd.compsRev[0]'h0_pos).verts := by
      rcases h0_val.2 with h | ⟨_, _, w, _, hnot⟩
      · exact h
      · obtain ⟨c, hc, hwc⟩ := hcov_all w
        rw [List.mem_iff_getElem] at hc
        obtain ⟨k, hk, rfl⟩ := hc
        exact absurd hwc (hnot k (Nat.zero_le k) hk)
    refine ⟨hne_nil, hsEnd_inv.comps_nodup, hsEnd_inv.comps_disj, hcov_all,
      fun idx hidx hne0 => ⟨hsEnd_inv.comps_valid idx hidx, fun _ hmem => ?_⟩,
      fun _ => ⟨h0_not_ioc, Or.inl h0_val.1⟩⟩
    have hdisj := (List.pairwise_iff_getElem.mp hsEnd_inv.comps_disj) 0 idx h0_pos hidx
      (Nat.pos_of_ne_zero hne0)
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hr0_in_0)
      (List.mem_toFinset.mpr hmem)

/-- Full structural correctness and linear time bound for `buildTBD`. -/
theorem buildTBD_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G) (hconn : G.Connected) :
    let comps := (buildTBD A.adj).ret
    let H := tbdFinsets comps
    IsTreeBipartiteDecomp G H ∧
    (∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ []) ∧
    (∀ (i : ℕ) (hi : i < comps.length),
      comps[i].isIOC = true ↔ IsIOCTree G H i (by simpa [H, tbdFinsets] using hi)) ∧
    (∀ (i : ℕ) (hi : i < comps.length), comps[i].isIOC = true →
      ∃ r : Fin n, comps[i].iocRoot = some r ∧
        r ∈ strictSuffixVerts H i ∧
        HasOddCycle (G.induce (insert r (H[i]'(by simpa [H, tbdFinsets] using hi) : Set (Fin n)))) ∧
        ∃ u ∈ H[i]'(by simpa [H, tbdFinsets] using hi), G.Adj u r) ∧
    (buildTBD A.adj).time ≤ 17 * adjListSize A.adj + 85 * n + 35 := by
  obtain ⟨r₀, compsRev, hbuild_eq, hcr_ne, hcr_nd, hcr_disj, hcr_cov, hcr_init, hcr_last⟩ :=
    buildTBD_compsRev_spec A hconn
  set comps := compsRev.reverse
  set H := tbdFinsets comps
  have hlen_c : comps.length = compsRev.length := List.length_reverse
  have hlen_H : H.length = comps.length := List.length_map _
  have hget_c : ∀ (i : ℕ) (hi : i < comps.length),
      comps[i]'hi = compsRev[compsRev.length - 1 - i]'(by omega) := fun i hi => by
    simp [comps]
  have hget_H : ∀ (i : ℕ) (hi : i < H.length),
      H[i]'hi = (comps[i]'(by omega)).verts.toFinset := fun i hi => by
    simp [H, tbdFinsets]
  -- Index correspondence: `w ∉ compsRev[k]` for all `k ≥ revIdx` implies `w ∈ strictSuffixVerts`.
  have hsuff_of_not_tail : ∀ (i : ℕ) (hi : i < comps.length) (w : Fin n),
      (∀ k, compsRev.length - 1 - i ≤ k → ∀ hk : k < compsRev.length, w ∉ (compsRev[k]'hk).verts) →
      w ∈ strictSuffixVerts H i := by
    intro i hi w hnot
    obtain ⟨c, hc, hwc⟩ := hcr_cov w
    rw [List.mem_iff_getElem] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    have hk_lt : k < compsRev.length - 1 - i := by
      by_contra hge
      exact hnot k (Nat.le_of_not_lt hge) hk hwc
    let j := compsRev.length - 1 - k
    have hj_lt : j < H.length := by omega
    have hij : i < j := by omega
    rw [mem_strictSuffixVerts]
    refine ⟨j, hij, hj_lt, ?_⟩
    rw [hget_H j hj_lt, hget_c j (by omega), List.mem_toFinset]
    have hidx_eq : compsRev.length - 1 - j = k := by omega
    simpa [hidx_eq] using hwc
  have hdecomp : IsVertexDecomp G H :=
    { nonempty_parts := fun s hs => by
        simp only [H, tbdFinsets, List.mem_map] at hs
        obtain ⟨c, hc, rfl⟩ := hs
        have hc' : c ∈ compsRev := List.mem_reverse.mp hc
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hcr_nd c hc').2
        exact ⟨v, List.mem_toFinset.mpr hv⟩
      pairwise_disjoint := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hget_H i hi, hget_H j hj, hget_c i (by omega), hget_c j (by omega)]
        have hp := List.pairwise_iff_getElem.mp hcr_disj
        exact (hp (compsRev.length - 1 - j) (compsRev.length - 1 - i) (by omega) (by omega)
          (by omega)).symm
      cover := fun v => by
        obtain ⟨c, hc, hv⟩ := hcr_cov v
        exact ⟨c.verts.toFinset, List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩,
          List.mem_toFinset.mpr hv⟩ }
  have hH_ne : H ≠ [] := by
    intro hemp
    have hlen0 : compsRev.length = 0 := by
      have := congrArg List.length hemp
      simp only [hlen_H, hlen_c, List.length_nil] at this
      exact this
    exact hcr_ne (List.eq_nil_of_length_eq_zero hlen0)
  have htbd : IsTreeBipartiteDecomp G H :=
    { toIsVertexDecomp := hdecomp
      ne_nil := hH_ne
      init_ioc_or_cb := fun i hi => by
        have hrev_ne : compsRev.length - 1 - i ≠ 0 := by omega
        have hrev_lt : compsRev.length - 1 - i < compsRev.length := by omega
        obtain ⟨hval0, _⟩ := hcr_init (compsRev.length - 1 - i) hrev_lt hrev_ne
        have hval := compValidAt_iff.mp hval0
        dsimp only at hval
        have hHi : H[i]'(Nat.lt_of_succ_lt hi) =
            (compsRev[compsRev.length - 1 - i]'hrev_lt).verts.toFinset := by
          rw [hget_H i (Nat.lt_of_succ_lt hi), hget_c i (by omega)]
        cases hio : (compsRev[compsRev.length - 1 - i]'hrev_lt).isIOC
        · right
          simp only [hio, Bool.false_eq_true, ↓reduceIte] at hval
          rw [hHi]; exact hval.1
        · left
          simp only [hio, ↓reduceIte] at hval
          obtain ⟨htree, r, _, hnot, hodd, _⟩ := hval
          rw [isIOCTree_iff]
          refine ⟨hi, ?_, r, hsuff_of_not_tail i (by omega) r hnot, ?_⟩
          · rw [hHi]; exact htree
          · rw [hHi]; exact hodd
      last_cb_or_tree := by
        dsimp only
        have h0_pos : 0 < compsRev.length := List.length_pos_of_ne_nil hcr_ne
        have hlast : H.length - 1 < H.length := by omega
        rw [hget_H (H.length - 1) hlast, hget_c (H.length - 1) (by omega)]
        have hcr0 : compsRev[compsRev.length - 1 - (H.length - 1)]'(by omega) =
            compsRev[0]'h0_pos := by congr 1; omega
        rw [hcr0]
        exact (hcr_last h0_pos).2
      has_forward_edge := fun i hi => by
        have hrev_ne : compsRev.length - 1 - i ≠ 0 := by omega
        have hrev_lt : compsRev.length - 1 - i < compsRev.length := by omega
        obtain ⟨hval0, hnot_r0⟩ := hcr_init (compsRev.length - 1 - i) hrev_lt hrev_ne
        have hval := compValidAt_iff.mp hval0
        dsimp only at hval
        cases hio : (compsRev[compsRev.length - 1 - i]'hrev_lt).isIOC
        · simp only [hio, Bool.false_eq_true, ↓reduceIte] at hval
          rcases hval.2 with hr0_mem | ⟨u, hu, w, hadj, hnot⟩
          · exact absurd hr0_mem (hnot_r0 hio)
          · have hw_s := hsuff_of_not_tail i (by omega) w hnot
            rw [mem_strictSuffixVerts] at hw_s
            obtain ⟨j, hij, hj, hwj⟩ := hw_s
            refine ⟨j, hij, hj, u, ?_, w, hwj, hadj⟩
            rw [hget_H i (Nat.lt_of_succ_lt hi), hget_c i (by omega), List.mem_toFinset]
            exact hu
        · simp only [hio, ↓reduceIte] at hval
          obtain ⟨_, r, _, hnot, _, u, hu, hadj⟩ := hval
          have hr_s := hsuff_of_not_tail i (by omega) r hnot
          rw [mem_strictSuffixVerts] at hr_s
          obtain ⟨j, hij, hj, hrj⟩ := hr_s
          refine ⟨j, hij, hj, u, ?_, r, hrj, hadj⟩
          rw [hget_H i (Nat.lt_of_succ_lt hi), hget_c i (by omega), List.mem_toFinset]
          exact hu }
  have hioc_iff : ∀ (i : ℕ) (hi : i < comps.length),
      (comps[i]'hi).isIOC = true ↔ IsIOCTree G H i (by omega) := by
    intro i hi
    by_cases hlast : i + 1 < comps.length
    · have hrev_ne : compsRev.length - 1 - i ≠ 0 := by omega
      have hrev_lt : compsRev.length - 1 - i < compsRev.length := by omega
      obtain ⟨hval0, _⟩ := hcr_init (compsRev.length - 1 - i) hrev_lt hrev_ne
      have hval := compValidAt_iff.mp hval0
      dsimp only at hval
      have hHi : H[i]'(by omega) = (compsRev[compsRev.length - 1 - i]'hrev_lt).verts.toFinset := by
        rw [hget_H i (by omega), hget_c i hi]
      rw [hget_c i hi]
      cases hio : (compsRev[compsRev.length - 1 - i]'hrev_lt).isIOC
      · simp only [hio, Bool.false_eq_true, ↓reduceIte, false_iff] at hval ⊢
        intro hioc
        have htree := (isIOCTree_iff.mp hioc).2.1
        have hcyc := (isCBGraph_iff.mp hval.1).2.2
        rw [← hHi] at hcyc
        exact (hasCycle_iff_not_isAcyclic.mp hcyc) htree.2
      · simp only [hio, ↓reduceIte, true_iff] at hval ⊢
        obtain ⟨htree, r, _, hnot, hodd, _⟩ := hval
        rw [isIOCTree_iff]
        refine ⟨by omega, ?_, r, hsuff_of_not_tail i hi r hnot, ?_⟩
        · rw [hHi]; exact htree
        · rw [hHi]; exact hodd
    · have hi_eq : i = comps.length - 1 := by omega
      have h0_pos : 0 < compsRev.length := by omega
      have hidx0 : compsRev.length - 1 - i = 0 := by omega
      rw [hget_c i hi]
      have hfalse : (compsRev[compsRev.length - 1 - i]'(by omega)).isIOC = false := by
        simpa [hidx0] using (hcr_last h0_pos).1
      rw [hfalse]
      simp only [Bool.false_eq_true, false_iff]
      intro hioc
      have := (isIOCTree_iff.mp hioc).1
      omega
  have hioc_root : ∀ (i : ℕ) (hi : i < comps.length), (comps[i]'hi).isIOC = true →
      ∃ r : Fin n, (comps[i]'hi).iocRoot = some r ∧
        r ∈ strictSuffixVerts H i ∧
        HasOddCycle (G.induce (insert r (H[i]'(by omega) : Set (Fin n)))) ∧
        ∃ u ∈ H[i]'(by omega), G.Adj u r := by
    intro i hi hio_true
    have hi_lt : i + 1 < comps.length := by
      have := (isIOCTree_iff.mp ((hioc_iff i hi).mp hio_true)).1
      omega
    have hrev_ne : compsRev.length - 1 - i ≠ 0 := by omega
    have hrev_lt : compsRev.length - 1 - i < compsRev.length := by omega
    obtain ⟨hval0, _⟩ := hcr_init (compsRev.length - 1 - i) hrev_lt hrev_ne
    have hval := compValidAt_iff.mp hval0
    dsimp only at hval
    have hHi : H[i]'(by omega) = (compsRev[compsRev.length - 1 - i]'hrev_lt).verts.toFinset := by
      rw [hget_H i (by omega), hget_c i hi]
    rw [hget_c i hi] at hio_true ⊢
    simp only [hio_true, ↓reduceIte] at hval
    obtain ⟨_, r, hroot_r, hnot, hodd, u, hu, hadj⟩ := hval
    refine ⟨r, hroot_r, hsuff_of_not_tail i hi r hnot, ?_, u, ?_, hadj⟩
    · rw [hHi]; exact hodd
    · rw [hHi, List.mem_toFinset]; exact hu
  dsimp only
  suffices h : ∀ cs : List (TBDComp n), cs = comps →
      IsTreeBipartiteDecomp G (tbdFinsets cs) ∧
      (∀ c ∈ cs, c.verts.Nodup ∧ c.verts ≠ []) ∧
      (∀ (i : ℕ) (hi : i < cs.length),
        cs[i].isIOC = true ↔ IsIOCTree G (tbdFinsets cs) i (by simpa [tbdFinsets] using hi)) ∧
      (∀ (i : ℕ) (hi : i < cs.length), cs[i].isIOC = true →
        ∃ r : Fin n, cs[i].iocRoot = some r ∧
          r ∈ strictSuffixVerts (tbdFinsets cs) i ∧
          HasOddCycle (G.induce
            (insert r ((tbdFinsets cs)[i]'(by simpa [tbdFinsets] using hi) : Set (Fin n)))) ∧
          ∃ u ∈ (tbdFinsets cs)[i]'(by simpa [tbdFinsets] using hi), G.Adj u r) ∧
      (buildTBD A.adj).time ≤ 17 * adjListSize A.adj + 85 * n + 35 from
    h _ hbuild_eq
  rintro _ rfl
  exact ⟨htbd, fun c hc => hcr_nd c (List.mem_reverse.mp hc), hioc_iff, hioc_root,
    buildTBD_time_le A hconn⟩

/-- **Lemma 1** (`lem1`, Section 3 of `arXiv:2202.13727`): for any connected graph `G` with
`m ≥ 1` edges given as an adjacency list `A`, `buildTBD` constructs a tree-bipartite
decomposition of `G` in `O(m)` time (explicitly at most `239 * m` unit-cost ticks). -/
theorem lemma_1_tree_bipartite_decomp {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card) :
    IsTreeBipartiteDecomp G (tbdFinsets (buildTBD A.adj).ret) ∧
    (buildTBD A.adj).time ≤ 239 * G.edgeFinset.card := by
  obtain ⟨htbd, _, _, _, ht⟩ := buildTBD_spec A hconn
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card := A.adjListSize_eq_two_mul_card_edgeFinset
  have hn : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  exact ⟨htbd, by omega⟩

private theorem iso_connected {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h₂ : G₂.Connected) : G₁.Connected := by
  have : Nonempty α := ⟨φ.symm h₂.nonempty.some⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := h₂ (φ a) (φ b)
  have h : G₁.Reachable (φ.symm (φ a)) (φ.symm (φ b)) := ⟨w.map φ.symm.toHom⟩
  simpa using h

private theorem iso_acyclic {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h₂ : G₂.IsAcyclic) : G₁.IsAcyclic := fun _ p hp =>
  h₂ (p.map φ.toHom) (hp.map φ.injective)

private theorem iso_tree {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h₂ : G₂.IsTree) : G₁.IsTree :=
  ⟨iso_connected φ h₂.1, iso_acyclic φ h₂.2⟩

private theorem iso_bipartite {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) : G₂.IsBipartite → G₁.IsBipartite := fun ⟨col⟩ => ⟨col.comp φ.toHom⟩

private theorem iso_hasCycle {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h : HasCycle G₂) : HasCycle G₁ := by
  rw [hasCycle_iff] at h ⊢
  obtain ⟨u, p, hp⟩ := h
  exact ⟨φ.symm u, p.map φ.symm.toHom, hp.map φ.symm.injective⟩

private theorem iso_hasOddCycle {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h : HasOddCycle G₂) : HasOddCycle G₁ := by
  rw [hasOddCycle_iff] at h ⊢
  obtain ⟨u, p, hp, hodd⟩ := h
  exact ⟨φ.symm u, p.map φ.symm.toHom, hp.map φ.symm.injective, by simpa using hodd⟩

private theorem iso_isCBGraph {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h : IsCBGraph G₂) : IsCBGraph G₁ := by
  rw [isCBGraph_iff] at h ⊢
  exact ⟨iso_connected φ h.1, iso_bipartite φ h.2.1, iso_hasCycle φ h.2.2⟩

/-- Existence of a tree-bipartite decomposition for any finite connected simple graph. -/
theorem exists_treeBipartiteDecomp {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ H : List (Finset V), IsTreeBipartiteDecomp G H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by simp [G'] }
  have hconn' : G'.Connected := iso_connected hiso.symm hconn
  let A' : AdjList G' := AdjList.ofGraph G'
  obtain ⟨htbd', _, _, _, _⟩ := buildTBD_spec A' hconn'
  set H' := tbdFinsets (buildTBD A'.adj).ret
  let H : List (Finset V) := H'.map fun S => S.map e.symm.toEmbedding
  have hind_iso : ∀ (S : Finset (Fin (Fintype.card V))),
      G.induce (S.map e.symm.toEmbedding : Set V) ≃g
        G'.induce (S : Set (Fin (Fintype.card V))) := by
    intro S
    refine
      { toFun := fun ⟨v, hv⟩ => ⟨e v, by
          simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hv
          obtain ⟨x, hx, rfl⟩ := hv
          simpa using hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨e.symm x, by
          simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
          exact ⟨x, hx, rfl⟩⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (e.apply_symm_apply x)
        map_rel_iff' := fun {a b} => by
          change G'.Adj (e a.1) (e b.1) ↔ G.Adj a.1 b.1
          simp [G'] }
  have hlen : H.length = H'.length := List.length_map _
  have hget : ∀ (i : ℕ) (hi : i < H.length),
      H[i]'hi = (H'[i]'(by omega)).map e.symm.toEmbedding := fun i hi => by
    simp [H]
  refine ⟨H,
    { nonempty_parts := fun s hs => by
        rw [List.mem_map] at hs
        obtain ⟨S, hS, rfl⟩ := hs
        obtain ⟨x, hx⟩ := htbd'.nonempty_parts S hS
        exact ⟨e.symm x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
      pairwise_disjoint := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hget i hi, hget j hj, Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_map] at hv1 hv2
        obtain ⟨x, hx, rfl⟩ := hv1
        obtain ⟨y, hy, hyx⟩ := hv2
        have heq : y = x := e.symm.injective hyx
        subst heq
        exact Finset.disjoint_left.mp
          (htbd'.disjoint_getElem (by omega) (by omega) (Nat.ne_of_lt hij)) hx hy
      cover := fun v => by
        obtain ⟨S, hS, hv⟩ := htbd'.cover (e v)
        exact ⟨S.map e.symm.toEmbedding, List.mem_map.mpr ⟨S, hS, rfl⟩,
          Finset.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩⟩
      ne_nil := by
        intro hemp
        exact htbd'.ne_nil (List.map_eq_nil_iff.mp hemp)
      init_ioc_or_cb := fun i hi => by
        rcases htbd'.init_ioc_or_cb i (by omega) with hioc | hcb
        · left
          rw [isIOCTree_iff] at hioc ⊢
          obtain ⟨_, htree', r', hr'_s, hodd'⟩ := hioc
          have hr_s : e.symm r' ∈ strictSuffixVerts H i := by
            rw [mem_strictSuffixVerts] at hr'_s ⊢
            obtain ⟨j, hij, hj, hrj⟩ := hr'_s
            exact ⟨j, hij, by omega, by
              rw [hget j (by omega)]; exact Finset.mem_map.mpr ⟨r', hrj, rfl⟩⟩
          have htree : (G.induce (H[i]'(Nat.lt_of_succ_lt hi) : Set V)).IsTree := by
            rw [hget i (Nat.lt_of_succ_lt hi)]
            exact iso_tree (hind_iso _) htree'
          have hodd : HasOddCycle
              (G.induce (insert (e.symm r') (H[i]'(Nat.lt_of_succ_lt hi) : Set V))) := by
            have hset_eq : (insert (e.symm r') (H[i]'(Nat.lt_of_succ_lt hi) : Set V)) =
                ((insert r' (H'[i]'(by omega))).map e.symm.toEmbedding : Set V) := by
              rw [hget i (Nat.lt_of_succ_lt hi)]; ext v; simp
            rw [hset_eq]
            exact iso_hasOddCycle (hind_iso (insert r' (H'[i]'(by omega))))
              (by rw [Finset.coe_insert]; exact hodd')
          exact ⟨hi, htree, e.symm r', hr_s, hodd⟩
        · right
          rw [hget i (Nat.lt_of_succ_lt hi)]
          exact iso_isCBGraph (hind_iso _) hcb
      last_cb_or_tree := by
        dsimp only
        have hH_ne' : H ≠ [] := fun h => htbd'.ne_nil (List.map_eq_nil_iff.mp h)
        have hlast : H.length - 1 < H.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hH_ne') Nat.one_pos
        rw [hget (H.length - 1) hlast]
        have hlast' : H'.length - 1 < H'.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil htbd'.ne_nil) Nat.one_pos
        have hH'_eq : H'[H.length - 1]'(by omega) = H'[H'.length - 1]'hlast' := by
          congr 1; omega
        rw [hH'_eq]
        rcases htbd'.last_cb_or_tree with hcb | htree
        · exact Or.inl (iso_isCBGraph (hind_iso _) hcb)
        · exact Or.inr (iso_tree (hind_iso _) htree)
      has_forward_edge := fun i hi => by
        obtain ⟨j, hij, hj, u', hu', v', hv', hadj'⟩ := htbd'.has_forward_edge i (by omega)
        refine ⟨j, hij, by omega, e.symm u', ?_, e.symm v', ?_, hadj'⟩
        · rw [hget i (Nat.lt_of_succ_lt hi)]; exact Finset.mem_map.mpr ⟨u', hu', rfl⟩
        · rw [hget j (by omega)]; exact Finset.mem_map.mpr ⟨v', hv', rfl⟩ }⟩

end Papers.arxiv_2202_13727

