module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import Papers.arxiv_2207_03401.AlgorithmSpec
public import Papers.arxiv_2207_03401.MinimalSubgraphAlgo
public import Papers.arxiv_2207_03401.TarjanLowlinkDefs
public import Cslib.Algorithms.Lean.TimeM
import Papers.arxiv_2207_03401.StronglyBiconnectedComponents
import Papers.arxiv_2207_03401.TarjanLowlink

/-!
# Executable Algorithm 2.2 and `O(n^2 m)` Time Complexity (Theorem 2.6)

This file assembles the complete executable implementation `algo22M` of Algorithm 2.2 of
`arXiv:2207.03401` inside the
`Cslib.Algorithms.Lean.TimeM ℕ` cost monad, combining:

* `findMinimal2ECM` (`Papers.arxiv_2207_03401.MinimalSubgraphAlgo`) for Lines 1–2 (`O(n^2 m)`),
* `findCutSepM` (`Papers.arxiv_2207_03401.TarjanLowlinkDefs` / `TarjanLowlink`) for linear-time
  biconnectivity testing and cut-vertex separation in Lines 3, 8–13, 14, and 15–20.

We prove that on every `2`-edge-strongly biconnected digraph `G` on `Fin n` with `m = arcCount G`
arcs represented by `rep : GraphRep G`:

1. `algo22M_trace`: `(algo22M rep).ret` produces a valid `Algo22Trace G H G_mid G_out`, hence
   automatically satisfies **Lemma 2.3** (`IsTwoEdgeStronglyBiconnected G_out`) and
   **Theorem 2.5** (`arcCount G_out ≤ bBridgeCount H * (n - 1) + 5 * n`).
2. **`algo22M_time_bound` (Theorem 2.6, lines 323–330 of `arXiv:2207.03401`)**: There is a
   universal constant `C : ℕ` such that `(algo22M rep).time ≤ C * n ^ 2 * arcCount G`.

## Main definitions

* `scanCrossingM`, `scanCrossingNeM`: `O(m)` scan for a crossing arc of a `CutSep`.
* `is2ESBFor2ECM`: `O(n^2)` test for `2`-edge-strong biconnectedness of a sparse `2`-edge-connected
  subgraph (Line 3).
* `augmentToBiconnectedM`: `O(n m)` Phase 1 loop (Lines 8–13).
* `findBBridgesM`: `O(n^2)` b-bridge enumeration (Line 14).
* `augmentForBridgeM`, `augmentBBridgesM`: `O(n^2 m)` Phase 2 loop (Lines 15–20).
* `algo22M`: full executable Algorithm 2.2 in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main results

* `algo22M_trace`: sound realization of `Algo22Trace`.
* `algo22M_output_isTwoEdgeStronglyBiconnected`: executable corollary of Lemma 2.3.
* `algo22M_time_bound`: **Theorem 2.6** (`O(n^2 m)` running time).

## References

* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 2, Algorithm 2.2 and Theorem 2.6.
-/

open TauCeti Cslib.Algorithms.Lean

namespace Papers.arxiv_2207_03401

public section

/-! ### Helper Subroutines in `TimeM ℕ` -/

/-- Scan an edge list `E` in `≤ E.length + 1` ticks for an arc `(u, v)` crossing `sep`. -/
def scanCrossingM {n : ℕ} (sep : CutSep n) :
    List (Fin n × Fin n) → TimeM ℕ (Option (Fin n × Fin n))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      if sep.isCrossing e.1 e.2 then pure (some e) else scanCrossingM sep es

private theorem scanCrossingM_spec {n : ℕ} (sep : CutSep n) (E : List (Fin n × Fin n)) :
    (scanCrossingM sep E).time ≤ E.length + 1 ∧
    (∀ e, (scanCrossingM sep E).ret = some e → e ∈ E ∧ sep.isCrossing e.1 e.2 = true) ∧
    ((scanCrossingM sep E).ret = none → ∀ e ∈ E, sep.isCrossing e.1 e.2 = false) := by
  induction E with
  | nil => simp [scanCrossingM]
  | cons e es ih =>
    simp only [scanCrossingM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    cases hc : sep.isCrossing e.1 e.2 with
    | true =>
      simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by omega, fun x hx ↦ ?_, fun hn ↦ by simp at hn⟩
      rcases Option.some.inj hx with rfl
      exact ⟨List.mem_cons_self .., hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ht, hs, hn⟩ := ih
      refine ⟨by omega, fun x hx ↦ ?_, fun hnone x hx ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hs x hx
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc
        · exact hn hnone x hx'

/-- Scan an edge list `E` in `≤ E.length + 1` ticks for an arc `e ≠ t` crossing `sep`. -/
def scanCrossingNeM {n : ℕ} (t : Fin n × Fin n) (sep : CutSep n) :
    List (Fin n × Fin n) → TimeM ℕ (Option (Fin n × Fin n))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      if decide (e ≠ t) && sep.isCrossing e.1 e.2 then
        pure (some e)
      else
        scanCrossingNeM t sep es

private theorem scanCrossingNeM_spec {n : ℕ} (t : Fin n × Fin n) (sep : CutSep n)
    (E : List (Fin n × Fin n)) :
    (scanCrossingNeM t sep E).time ≤ E.length + 1 ∧
    (∀ e, (scanCrossingNeM t sep E).ret = some e →
      e ∈ E ∧ e ≠ t ∧ sep.isCrossing e.1 e.2 = true) ∧
    ((scanCrossingNeM t sep E).ret = none →
      ∀ e ∈ E, e ≠ t → sep.isCrossing e.1 e.2 = false) := by
  induction E with
  | nil => simp [scanCrossingNeM]
  | cons e es ih =>
    simp only [scanCrossingNeM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    cases hc : (decide (e ≠ t) && sep.isCrossing e.1 e.2) with
    | true =>
      simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      have hc' : e ≠ t ∧ sep.isCrossing e.1 e.2 = true := by
        simpa [Bool.and_eq_true] using hc
      refine ⟨by omega, fun x hx ↦ ?_, fun hn ↦ by simp at hn⟩
      rcases Option.some.inj hx with rfl
      exact ⟨List.mem_cons_self .., hc'.1, hc'.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ht, hs, hn⟩ := ih
      refine ⟨by omega, fun x hx ↦ ?_, fun hnone x hx hxt ↦ ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hs x hx
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · simpa [hxt] using hc
        · exact hn hnone x hx' hxt

/-- Helper: check that every single-edge deletion `H \ {e}` for `e ∈ rem` has a biconnected
underlying graph. -/
def checkAllDeletionsBiconnM {n : ℕ} (H : List (Fin n × Fin n)) (r : Fin n) :
    List (Fin n × Fin n) → TimeM ℕ Bool
  | [] => TimeM.tick 1 >>= fun _ ↦ pure true
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      filterEdgesM (fun x ↦ decide (x ≠ e)) H >>= fun H' ↦
        buildUndirAdjM H' >>= fun uadj ↦
          findCutSepM uadj r >>= fun opt ↦
            match opt with
            | none => checkAllDeletionsBiconnM H r es
            | some _ => pure false

/-- Test whether a `2`-edge-connected spanning subgraph `H` on `Fin n` (`3 ≤ n`) is already
`2`-edge-strongly biconnected (Line 3 of Algorithm 2.2). -/
def is2ESBFor2ECM {n : ℕ} (H : List (Fin n × Fin n)) (r : Fin n) : TimeM ℕ Bool :=
  buildUndirAdjM H >>= fun uadj ↦
    findCutSepM uadj r >>= fun opt ↦
      match opt with
      | some _ => pure false
      | none => checkAllDeletionsBiconnM H r H

private theorem is2ESBFor2ECM_spec {n : ℕ} {H : List (Fin n × Fin n)} {r : Fin n}
    (hn : 3 ≤ n) (h2ec : IsTwoEdgeConnected (digraphOfEdges H)) :
    ((is2ESBFor2ECM H r).ret = true ↔ IsTwoEdgeStronglyBiconnected (digraphOfEdges H)) ∧
    (is2ESBFor2ECM H r).time ≤
      3 + 3 * n + 5 * H.length + H.length * (4 + 3 * n + 6 * H.length) := by
  have : Nonempty (Fin n) := ⟨r⟩
  have hsc_H : IsStronglyConnected (digraphOfEdges H) := ((isTwoEdgeConnected_iff _).mp h2ec).1
  have hchk : ∀ rem : List (Fin n × Fin n),
      (∀ e ∈ rem, e ∈ H) →
      ((checkAllDeletionsBiconnM H r rem).ret = true ↔
        ∀ e ∈ rem, IsBiconnected (deleteEdge (digraphOfEdges H) e).toSimpleGraphInclusive) ∧
      (checkAllDeletionsBiconnM H r rem).time ≤
        1 + rem.length * (4 + 3 * n + 6 * H.length) := by
    intro rem
    induction rem with
    | nil => intro _; simp [checkAllDeletionsBiconnM]
    | cons e es ih =>
      intro hsub
      have heH : e ∈ H := hsub e (List.mem_cons_self ..)
      have hsc_e : IsStronglyConnected (deleteEdge (digraphOfEdges H) e) :=
        ((isTwoEdgeConnected_iff _).mp h2ec).2 e ((digraphOfEdges_adj H e.1 e.2).mpr heH)
      have hconn_e : (deleteEdge (digraphOfEdges H) e).toSimpleGraphInclusive.Connected :=
        hsc_e.connected_toSimpleGraphInclusive
      simp only [checkAllDeletionsBiconnM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        List.length_cons]
      have hfilt := filterEdgesM_spec (fun x ↦ decide (x ≠ e)) H
      set H' := (filterEdgesM (fun x ↦ decide (x ≠ e)) H).ret
      have hH'_len : H'.length ≤ H.length := hfilt.1 ▸ List.length_filter_le _ _
      have hH'_dg : digraphOfEdges H' = deleteEdge (digraphOfEdges H) e :=
        hfilt.1 ▸ digraphOfEdges_filter_ne H e
      have hu_t := buildUndirAdjM_time H'
      have hu_s := buildUndirAdjM_spec H'
      set uadj := (buildUndirAdjM H').ret
      have huadj_iff : ∀ a b : Fin n, b ∈ uadj a ↔
          (deleteEdge (digraphOfEdges H) e).toSimpleGraphInclusive.Adj a b := by
        intro a b; rw [← hH'_dg]; exact hu_s.1 a b
      have hcs_t : (findCutSepM uadj r).time ≤ 1 + 3 * n + 4 * H.length := by
        have h1 := findCutSepM_time_le uadj r
        have h2 := hu_s.2
        omega
      have hmul : (es.length + 1) * (4 + 3 * n + 6 * H.length) =
          es.length * (4 + 3 * n + 6 * H.length) + (4 + 3 * n + 6 * H.length) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hopt : (findCutSepM uadj r).ret with
      | some sep =>
        simp only [TimeM.ret_pure, TimeM.time_pure]
        have hnotbc := not_isBiconnected_of_findCutSepM_some huadj_iff r hconn_e hopt
        refine ⟨⟨fun h ↦ by simp at h, fun hall ↦ absurd (hall e (List.mem_cons_self ..)) hnotbc⟩,
          by omega⟩
      | none =>
        dsimp only
        have hbc := findCutSepM_none_isBiconnected huadj_iff r hconn_e hopt
        obtain ⟨hih_iff, hih_time⟩ := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem e hx))
        refine ⟨?_, by omega⟩
        rw [hih_iff]
        exact ⟨fun hall x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hbc) (hall x),
          fun hall x hx ↦ hall x (List.mem_cons_of_mem e hx)⟩
  simp only [is2ESBFor2ECM, TimeM.ret_bind, TimeM.time_bind]
  have hu_t := buildUndirAdjM_time H
  have hu_s := buildUndirAdjM_spec H
  set uadj := (buildUndirAdjM H).ret
  have hcs_t : (findCutSepM uadj r).time ≤ 1 + 3 * n + 4 * H.length := by
    have h1 := findCutSepM_time_le uadj r
    have h2 := hu_s.2
    omega
  have hconn_H : (digraphOfEdges H).toSimpleGraphInclusive.Connected :=
    hsc_H.connected_toSimpleGraphInclusive
  have hcard3 : 3 ≤ ENat.card (Fin n) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hn
  cases hopt : (findCutSepM uadj r).ret with
  | some sep =>
    simp only [TimeM.ret_pure, TimeM.time_pure]
    have hnotbc := not_isBiconnected_of_findCutSepM_some hu_s.1 r hconn_H hopt
    refine ⟨⟨fun h ↦ by simp at h,
      fun h2sb ↦ absurd h2sb.isStronglyBiconnected.isBiconnected hnotbc⟩, by omega⟩
  | none =>
    dsimp only
    have hbc_H := findCutSepM_none_isBiconnected hu_s.1 r hconn_H hopt
    obtain ⟨hchk_iff, hchk_time⟩ := hchk H (fun _ h ↦ h)
    refine ⟨?_, by omega⟩
    rw [hchk_iff, isTwoEdgeStronglyBiconnected_iff]
    constructor
    · intro hall
      refine ⟨hcard3, (isStronglyBiconnected_iff _).mpr ⟨hsc_H, hbc_H⟩, fun e he ↦ ?_⟩
      exact (isStronglyBiconnected_iff _).mpr
        ⟨((isTwoEdgeConnected_iff _).mp h2ec).2 e he,
         hall e ((digraphOfEdges_adj H e.1 e.2).mp he)⟩
    · rintro ⟨_, _, hdel⟩ e he
      exact (hdel e ((digraphOfEdges_adj H e.1 e.2).mpr he)).isBiconnected

/-! ### Phase 1 (Lines 8–13): `augmentToBiconnectedM` -/

/-- Executable Phase 1 loop of Algorithm 2.2 (lines 8–13) with step budget `k`. -/
def augmentToBiconnectedM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) :
    ℕ → List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | 0, cur => TimeM.tick 1 >>= fun _ ↦ pure cur
  | k + 1, cur =>
    buildUndirAdjM cur >>= fun uadj ↦
      findCutSepM uadj r >>= fun opt ↦
        match opt with
        | none => pure cur
        | some sep =>
          scanCrossingM sep E_G >>= fun eopt ↦
            match eopt with
            | none => pure cur
            | some e => augmentToBiconnectedM E_G r k (e :: cur)

private theorem nodup_length_le_of_subset {n : ℕ} {cur E_G : List (Fin n × Fin n)}
    (hnd : cur.Nodup) (hsub : digraphOfEdges cur ≤ digraphOfEdges E_G) :
    cur.length ≤ E_G.length := by
  have h1 : cur.toFinset ⊆ E_G.toFinset := by
    intro e he
    have hadj : (digraphOfEdges cur).Adj e.1 e.2 :=
      (digraphOfEdges_adj cur e.1 e.2).mpr (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr ((digraphOfEdges_adj E_G e.1 e.2).mp (hsub hadj))
  calc cur.length = cur.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ E_G.toFinset.card := Finset.card_le_card h1
    _ ≤ E_G.length := List.toFinset_card_le E_G

private theorem augmentToBiconnectedM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    (hG : IsStronglyBiconnected (digraphOfEdges E_G)) :
    ∀ (k : ℕ) (cur : List (Fin n × Fin n)),
      cur.Nodup →
      digraphOfEdges cur ≤ digraphOfEdges E_G →
      IsStronglyConnected (digraphOfEdges cur) →
      sbcCount (digraphOfEdges cur) - 1 ≤ k →
      let out := (augmentToBiconnectedM E_G r k cur).ret
      out.Nodup ∧
      out.length ≤ cur.length + k ∧
      AugmentToBiconnected (digraphOfEdges E_G) (digraphOfEdges cur) (digraphOfEdges out) ∧
      (augmentToBiconnectedM E_G r k cur).time ≤ 1 + k * (3 + 3 * n + 6 * E_G.length) := by
  have : Nonempty (Fin n) := ⟨r⟩
  intro k
  induction k with
  | zero =>
    intro cur hnd _ hsc hsbc
    simp only [augmentToBiconnectedM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure]
    have hpos : 1 ≤ sbcCount (digraphOfEdges cur) := one_le_sbcCount hsc
    have hbc : IsBiconnected (digraphOfEdges cur).toSimpleGraphInclusive :=
      (sbcCount_eq_one_iff_isBiconnected hsc).mp (by omega)
    exact ⟨hnd, by omega, AugmentToBiconnected.done hbc, by omega⟩
  | succ k ih =>
    intro cur hnd hle hsc hsbc
    simp only [augmentToBiconnectedM, TimeM.ret_bind, TimeM.time_bind]
    have hcur_le_m : cur.length ≤ E_G.length := nodup_length_le_of_subset hnd hle
    have hu_t := buildUndirAdjM_time cur
    have hu_s := buildUndirAdjM_spec cur
    set uadj := (buildUndirAdjM cur).ret
    have hcs_t : (findCutSepM uadj r).time ≤ 1 + 3 * n + 4 * E_G.length := by
      have h1 := findCutSepM_time_le uadj r
      have h2 := hu_s.2
      omega
    have hconn := hsc.connected_toSimpleGraphInclusive
    have hmul : (k + 1) * (3 + 3 * n + 6 * E_G.length) =
        k * (3 + 3 * n + 6 * E_G.length) + (3 + 3 * n + 6 * E_G.length) := by
      rw [Nat.add_mul, Nat.one_mul]
    cases hopt : (findCutSepM uadj r).ret with
    | none =>
      simp only [TimeM.ret_pure, TimeM.time_pure]
      have hbc := findCutSepM_none_isBiconnected hu_s.1 r hconn hopt
      exact ⟨hnd, by omega, AugmentToBiconnected.done hbc, by omega⟩
    | some sep =>
      simp only [TimeM.ret_bind, TimeM.time_bind]
      have hnotbc := not_isBiconnected_of_findCutSepM_some hu_s.1 r hconn hopt
      obtain ⟨hsep_c, hside, hext, hsep_edge⟩ := findCutSepM_some_spec hu_s.1 r hconn hopt
      obtain ⟨hscan_t, hscan_some, hscan_none⟩ := scanCrossingM_spec sep E_G
      cases heopt : (scanCrossingM sep E_G).ret with
      | none =>
        exfalso
        obtain ⟨u, v, huvG, hcross⟩ := exists_crossing_arc_of_cutSep hG hsep_c hside hext
        have hf := hscan_none heopt (u, v) ((digraphOfEdges_adj E_G u v).mp huvG)
        rw [hcross] at hf; simp at hf
      | some e =>
        dsimp only
        obtain ⟨heG, hcross⟩ := hscan_some e heopt
        have heG' : (digraphOfEdges E_G).Adj e.1 e.2 := (digraphOfEdges_adj E_G e.1 e.2).mpr heG
        obtain ⟨hnotcur, hnotSame⟩ := not_same_sbc_of_cutSep hsep_c hsep_edge hsc hcross
        have hnotcur_mem : e ∉ cur := fun hm ↦ hnotcur ((digraphOfEdges_adj cur e.1 e.2).mpr hm)
        have hnd' : (e :: cur).Nodup := List.nodup_cons.mpr ⟨hnotcur_mem, hnd⟩
        have hdg' : digraphOfEdges (e :: cur) = addEdge (digraphOfEdges cur) e :=
          digraphOfEdges_cons e cur
        have hle' : digraphOfEdges (e :: cur) ≤ digraphOfEdges E_G :=
          hdg' ▸ addEdge_le hle heG'
        have hsc' : IsStronglyConnected (digraphOfEdges (e :: cur)) :=
          hdg' ▸ hsc.mono (le_addEdge _ _)
        have hlt_sbc : sbcCount (digraphOfEdges (e :: cur)) < sbcCount (digraphOfEdges cur) :=
          hdg' ▸ sbcCount_addEdge_lt hsc hnotSame
        obtain ⟨h1, h2, h3, h4⟩ := ih (e :: cur) hnd' hle' hsc' (by omega)
        refine ⟨h1, by simp only [List.length_cons] at h2; omega, ?_, by omega⟩
        exact AugmentToBiconnected.step hnotbc heG' hnotcur hnotSame (hdg' ▸ h3)

/-! ### Line 14: `findBBridgesM` -/

/-- Enumerate all b-bridges of a `2`-edge-connected subgraph `E_mid` (Line 14 of Algorithm 2.2). -/
def findBBridgesLoopM {n : ℕ} (E_mid : List (Fin n × Fin n)) (r : Fin n) :
    List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure []
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      filterEdgesM (fun x ↦ decide (x ≠ e)) E_mid >>= fun E' ↦
        buildUndirAdjM E' >>= fun uadj ↦
          findCutSepM uadj r >>= fun opt ↦
            findBBridgesLoopM E_mid r es >>= fun rest ↦
              pure (match opt with | none => rest | some _ => e :: rest)

/-- Line 14 of Algorithm 2.2: compute the deduplicated list of all b-bridges of `E_mid`. -/
def findBBridgesM {n : ℕ} (E_mid : List (Fin n × Fin n)) (r : Fin n) :
    TimeM ℕ (List (Fin n × Fin n)) :=
  findBBridgesLoopM E_mid r E_mid

private theorem findBBridgesM_spec {n : ℕ} {E_mid : List (Fin n × Fin n)} {r : Fin n}
    (hnd : E_mid.Nodup) (h2ec : IsTwoEdgeConnected (digraphOfEdges E_mid)) :
    let bridges := (findBBridgesM E_mid r).ret
    bridges.Nodup ∧
    bridges.length ≤ E_mid.length ∧
    (∀ t : Fin n × Fin n, t ∈ bridges ↔ IsBBridge (digraphOfEdges E_mid) t) ∧
    (findBBridgesM E_mid r).time ≤ 1 + E_mid.length * (4 + 3 * n + 6 * E_mid.length) := by
  have : Nonempty (Fin n) := ⟨r⟩
  have hloop : ∀ rem : List (Fin n × Fin n),
      rem.Nodup → (∀ e ∈ rem, e ∈ E_mid) →
      let out := (findBBridgesLoopM E_mid r rem).ret
      out.Nodup ∧
      out.length ≤ rem.length ∧
      (∀ t, t ∈ out ↔ t ∈ rem ∧ IsBBridge (digraphOfEdges E_mid) t) ∧
      (findBBridgesLoopM E_mid r rem).time ≤
        1 + rem.length * (4 + 3 * n + 6 * E_mid.length) := by
    intro rem
    induction rem with
    | nil => intro _ _; simp [findBBridgesLoopM]
    | cons e es ih =>
      intro hrem_nd hrem_sub
      rcases List.nodup_cons.mp hrem_nd with ⟨he_es, hes_nd⟩
      have heM : e ∈ E_mid := hrem_sub e (List.mem_cons_self ..)
      have heM' : (digraphOfEdges E_mid).Adj e.1 e.2 := (digraphOfEdges_adj E_mid e.1 e.2).mpr heM
      have hsc_e : IsStronglyConnected (deleteEdge (digraphOfEdges E_mid) e) :=
        ((isTwoEdgeConnected_iff _).mp h2ec).2 e heM'
      have hconn_e := hsc_e.connected_toSimpleGraphInclusive
      simp only [findBBridgesLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_tick, TimeM.time_pure, List.length_cons]
      have hfilt := filterEdgesM_spec (fun x ↦ decide (x ≠ e)) E_mid
      set E' := (filterEdgesM (fun x ↦ decide (x ≠ e)) E_mid).ret
      have hE'_len : E'.length ≤ E_mid.length := hfilt.1 ▸ List.length_filter_le _ _
      have hE'_dg : digraphOfEdges E' = deleteEdge (digraphOfEdges E_mid) e :=
        hfilt.1 ▸ digraphOfEdges_filter_ne E_mid e
      have hu_t := buildUndirAdjM_time E'
      have hu_s := buildUndirAdjM_spec E'
      set uadj := (buildUndirAdjM E').ret
      have huadj_iff : ∀ a b : Fin n, b ∈ uadj a ↔
          (deleteEdge (digraphOfEdges E_mid) e).toSimpleGraphInclusive.Adj a b := by
        intro a b; rw [← hE'_dg]; exact hu_s.1 a b
      have hcs_t : (findCutSepM uadj r).time ≤ 1 + 3 * n + 4 * E_mid.length := by
        have h1 := findCutSepM_time_le uadj r
        have h2 := hu_s.2
        omega
      obtain ⟨hih_nd, hih_len, hih_mem, hih_t⟩ :=
        ih hes_nd (fun x hx ↦ hrem_sub x (List.mem_cons_of_mem e hx))
      have hmul : (es.length + 1) * (4 + 3 * n + 6 * E_mid.length) =
          es.length * (4 + 3 * n + 6 * E_mid.length) + (4 + 3 * n + 6 * E_mid.length) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hopt : (findCutSepM uadj r).ret with
      | none =>
        dsimp only
        have hbc := findCutSepM_none_isBiconnected huadj_iff r hconn_e hopt
        have hnotbb : ¬ IsBBridge (digraphOfEdges E_mid) e := fun hbb ↦
          hbb.not_isStronglyBiconnected ((isStronglyBiconnected_iff _).mpr ⟨hsc_e, hbc⟩)
        refine ⟨hih_nd, by omega, fun t ↦ ?_, by omega⟩
        rw [hih_mem t, List.mem_cons]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun heq ↦ hnotbb (heq ▸ h2)), h2⟩⟩
      | some sep =>
        dsimp only
        have hnotbc := not_isBiconnected_of_findCutSepM_some huadj_iff r hconn_e hopt
        have hbb : IsBBridge (digraphOfEdges E_mid) e :=
          (isBBridge_iff _ _).mpr ⟨heM', fun hsb ↦ hnotbc hsb.isBiconnected⟩
        have he_not_rest : e ∉ (findBBridgesLoopM E_mid r es).ret :=
          fun h ↦ he_es ((hih_mem e).mp h).1
        refine ⟨List.nodup_cons.mpr ⟨he_not_rest, hih_nd⟩,
          by simp only [List.length_cons]; omega, fun t ↦ ?_, by omega⟩
        rw [List.mem_cons, hih_mem t, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hbb⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun h ↦ Or.inr ⟨h, h2⟩)⟩
  obtain ⟨h1, h2, h3, h4⟩ := hloop E_mid hnd (fun _ h ↦ h)
  refine ⟨h1, h2, fun t ↦ ?_, h4⟩
  change t ∈ (findBBridgesLoopM E_mid r E_mid).ret ↔ _
  rw [h3 t]
  exact ⟨fun h ↦ h.2, fun hbb ↦ ⟨(digraphOfEdges_adj E_mid t.1 t.2).mp hbb.adj, hbb⟩⟩

/-! ### Phase 2 (Lines 15–20): `augmentForBridgeM` and `augmentBBridgesM` -/

/-- Executable inner while loop of Algorithm 2.2 (lines 16–20) for a single b-bridge `t`. -/
def augmentForBridgeM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) (t : Fin n × Fin n) :
    ℕ → List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | 0, cur => TimeM.tick 1 >>= fun _ ↦ pure cur
  | k + 1, cur =>
    filterEdgesM (fun x ↦ decide (x ≠ t)) cur >>= fun cur' ↦
      buildUndirAdjM cur' >>= fun uadj ↦
        findCutSepM uadj r >>= fun opt ↦
          match opt with
          | none => pure cur
          | some sep =>
            scanCrossingNeM t sep E_G >>= fun eopt ↦
              match eopt with
              | none => pure cur
              | some e => augmentForBridgeM E_G r t k (e :: cur)

private theorem augmentForBridgeM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    {t : Fin n × Fin n}
    (hG : IsTwoEdgeStronglyBiconnected (digraphOfEdges E_G)) :
    ∀ (k : ℕ) (cur : List (Fin n × Fin n)),
      cur.Nodup →
      digraphOfEdges cur ≤ digraphOfEdges E_G →
      t ∈ cur →
      IsStronglyConnected (deleteEdge (digraphOfEdges cur) t) →
      sbcCount (deleteEdge (digraphOfEdges cur) t) - 1 ≤ k →
      let out := (augmentForBridgeM E_G r t k cur).ret
      out.Nodup ∧
      AugmentForBridge (digraphOfEdges E_G) t (digraphOfEdges cur) (digraphOfEdges out) ∧
      (augmentForBridgeM E_G r t k cur).time ≤ 1 + k * (4 + 3 * n + 7 * E_G.length) := by
  have : Nonempty (Fin n) := ⟨r⟩
  intro k
  induction k with
  | zero =>
    intro cur hnd _ _ hsc hsbc
    simp only [augmentForBridgeM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure]
    have hpos : 1 ≤ sbcCount (deleteEdge (digraphOfEdges cur) t) := one_le_sbcCount hsc
    have hbc : IsBiconnected (deleteEdge (digraphOfEdges cur) t).toSimpleGraphInclusive :=
      (sbcCount_eq_one_iff_isBiconnected hsc).mp (by omega)
    exact ⟨hnd, AugmentForBridge.done hbc, by omega⟩
  | succ k ih =>
    intro cur hnd hle ht hsc hsbc
    simp only [augmentForBridgeM, TimeM.ret_bind, TimeM.time_bind]
    have hcur_le_m : cur.length ≤ E_G.length := nodup_length_le_of_subset hnd hle
    have hfilt := filterEdgesM_spec (fun x ↦ decide (x ≠ t)) cur
    set cur' := (filterEdgesM (fun x ↦ decide (x ≠ t)) cur).ret
    have hcur'_len : cur'.length ≤ E_G.length :=
      (hfilt.1 ▸ List.length_filter_le _ _).trans hcur_le_m
    have hcur'_dg : digraphOfEdges cur' = deleteEdge (digraphOfEdges cur) t :=
      hfilt.1 ▸ digraphOfEdges_filter_ne cur t
    have hu_t := buildUndirAdjM_time cur'
    have hu_s := buildUndirAdjM_spec cur'
    set uadj := (buildUndirAdjM cur').ret
    have huadj_iff : ∀ a b : Fin n, b ∈ uadj a ↔
        (deleteEdge (digraphOfEdges cur) t).toSimpleGraphInclusive.Adj a b := by
      intro a b; rw [← hcur'_dg]; exact hu_s.1 a b
    have hcs_t : (findCutSepM uadj r).time ≤ 1 + 3 * n + 4 * E_G.length := by
      have h1 := findCutSepM_time_le uadj r
      have h2 := hu_s.2
      omega
    have hconn := hsc.connected_toSimpleGraphInclusive
    have hmul : (k + 1) * (4 + 3 * n + 7 * E_G.length) =
        k * (4 + 3 * n + 7 * E_G.length) + (4 + 3 * n + 7 * E_G.length) := by
      rw [Nat.add_mul, Nat.one_mul]
    cases hopt : (findCutSepM uadj r).ret with
    | none =>
      simp only [TimeM.ret_pure, TimeM.time_pure]
      have hbc := findCutSepM_none_isBiconnected huadj_iff r hconn hopt
      exact ⟨hnd, AugmentForBridge.done hbc, by omega⟩
    | some sep =>
      simp only [TimeM.ret_bind, TimeM.time_bind]
      have hnotbc := not_isBiconnected_of_findCutSepM_some huadj_iff r hconn hopt
      obtain ⟨hsep_c, hside, hext, hsep_edge⟩ := findCutSepM_some_spec huadj_iff r hconn hopt
      obtain ⟨hscan_t, hscan_some, hscan_none⟩ := scanCrossingNeM_spec t sep E_G
      cases heopt : (scanCrossingNeM t sep E_G).ret with
      | none =>
        exfalso
        have hGt_sb : IsStronglyBiconnected (deleteEdge (digraphOfEdges E_G) t) :=
          hG.deleteEdge_isStronglyBiconnected (hle ((digraphOfEdges_adj cur t.1 t.2).mpr ht))
        obtain ⟨u, v, huvGt, hcross⟩ := exists_crossing_arc_of_cutSep hGt_sb hsep_c hside hext
        rcases (deleteEdge_adj _ t u v).mp huvGt with ⟨huvG, huv_ne⟩
        have hf := hscan_none heopt (u, v) ((digraphOfEdges_adj E_G u v).mp huvG) huv_ne
        rw [hcross] at hf; simp at hf
      | some e =>
        dsimp only
        obtain ⟨heG, he_ne, hcross⟩ := hscan_some e heopt
        have heG' : (digraphOfEdges E_G).Adj e.1 e.2 := (digraphOfEdges_adj E_G e.1 e.2).mpr heG
        obtain ⟨hnotDel, hnotSame⟩ := not_same_sbc_of_cutSep hsep_c hsep_edge hsc hcross
        have hnotcur : ¬ (digraphOfEdges cur).Adj e.1 e.2 := fun hcur ↦
          hnotDel ((deleteEdge_adj _ t e.1 e.2).mpr ⟨hcur, he_ne⟩)
        have hnotcur_mem : e ∉ cur := fun hm ↦ hnotcur ((digraphOfEdges_adj cur e.1 e.2).mpr hm)
        have hnd' : (e :: cur).Nodup := List.nodup_cons.mpr ⟨hnotcur_mem, hnd⟩
        have hdg' : digraphOfEdges (e :: cur) = addEdge (digraphOfEdges cur) e :=
          digraphOfEdges_cons e cur
        have hcomm : deleteEdge (digraphOfEdges (e :: cur)) t =
            addEdge (deleteEdge (digraphOfEdges cur) t) e :=
          hdg' ▸ (addEdge_deleteEdge_comm (digraphOfEdges cur) he_ne).symm
        have hle' : digraphOfEdges (e :: cur) ≤ digraphOfEdges E_G :=
          hdg' ▸ addEdge_le hle heG'
        have hsc' : IsStronglyConnected (deleteEdge (digraphOfEdges (e :: cur)) t) :=
          hcomm ▸ hsc.mono (le_addEdge _ _)
        have hlt_sbc : sbcCount (deleteEdge (digraphOfEdges (e :: cur)) t) <
            sbcCount (deleteEdge (digraphOfEdges cur) t) :=
          hcomm ▸ sbcCount_addEdge_lt hsc hnotSame
        obtain ⟨h1, h2, h3⟩ := ih (e :: cur) hnd' hle' (List.mem_cons_of_mem e ht) hsc' (by omega)
        refine ⟨h1, ?_, by omega⟩
        exact AugmentForBridge.step hnotbc heG' hnotcur hnotSame (hdg' ▸ h2)

/-- Executable Phase 2 outer loop of Algorithm 2.2 (lines 15–20) over b-bridges `ts`. -/
def augmentBBridgesM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | [], cur => TimeM.tick 1 >>= fun _ ↦ pure cur
  | t :: ts, cur =>
    TimeM.tick 1 >>= fun _ ↦
      augmentForBridgeM E_G r t n cur >>= fun cur' ↦
        augmentBBridgesM E_G r ts cur'

private theorem augmentBBridgesM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    (hG : IsTwoEdgeStronglyBiconnected (digraphOfEdges E_G)) :
    ∀ (ts cur : List (Fin n × Fin n)),
      cur.Nodup →
      digraphOfEdges cur ≤ digraphOfEdges E_G →
      IsTwoEdgeConnected (digraphOfEdges cur) →
      (∀ t ∈ ts, t ∈ cur) →
      let out := (augmentBBridgesM E_G r ts cur).ret
      out.Nodup ∧
      AugmentBBridges (digraphOfEdges E_G) ts (digraphOfEdges cur) (digraphOfEdges out) ∧
      (augmentBBridgesM E_G r ts cur).time ≤
        1 + ts.length * (2 + n * (4 + 3 * n + 7 * E_G.length)) := by
  intro ts
  induction ts with
  | nil =>
    intro cur hnd _ _ _
    simp only [augmentBBridgesM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, List.length_nil, zero_mul, add_zero]
    exact ⟨hnd, AugmentBBridges.nil, le_rfl⟩
  | cons t ts ih =>
    intro cur hnd hle h2ec hts
    have ht : t ∈ cur := hts t (List.mem_cons_self ..)
    have hsc_t : IsStronglyConnected (deleteEdge (digraphOfEdges cur) t) :=
      ((isTwoEdgeConnected_iff _).mp h2ec).2 t ((digraphOfEdges_adj cur t.1 t.2).mpr ht)
    have hsbc_le : sbcCount (deleteEdge (digraphOfEdges cur) t) - 1 ≤ n := by
      have h1 := sbcCount_le_card hsc_t
      rw [Fintype.card_fin] at h1
      omega
    simp only [augmentBBridgesM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    obtain ⟨hnd1, hstep, htime1⟩ := augmentForBridgeM_spec hG n cur hnd hle ht hsc_t hsbc_le
    set cur1 := (augmentForBridgeM E_G r t n cur).ret
    have hle1 : digraphOfEdges cur1 ≤ digraphOfEdges E_G := hstep.le_ambient hle
    have h2ec1 : IsTwoEdgeConnected (digraphOfEdges cur1) := h2ec.mono hstep.le
    have hts1 : ∀ t' ∈ ts, t' ∈ cur1 := fun t' ht' ↦
      (digraphOfEdges_adj cur1 t'.1 t'.2).mp
        (hstep.le ((digraphOfEdges_adj cur t'.1 t'.2).mpr (hts t' (List.mem_cons_of_mem t ht'))))
    obtain ⟨hnd2, hrest, htime2⟩ := ih cur1 hnd1 hle1 h2ec1 hts1
    have hmul : (ts.length + 1) * (2 + n * (4 + 3 * n + 7 * E_G.length)) =
        ts.length * (2 + n * (4 + 3 * n + 7 * E_G.length)) +
        (2 + n * (4 + 3 * n + 7 * E_G.length)) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact ⟨hnd2, AugmentBBridges.cons hstep hrest, by omega⟩

/-! ### Complete Executable Algorithm 2.2 and Theorem 2.6 -/

/-- Complete executable implementation of **Algorithm 2.2** in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
def algo22M {n : ℕ} {G : Digraph (Fin n)} (rep : GraphRep G) :
    TimeM ℕ (List (Fin n × Fin n)) :=
  if h : 0 < n then
    let r : Fin n := ⟨0, h⟩
    findMinimal2ECM rep.edges r >>= fun H_edges ↦
      is2ESBFor2ECM H_edges r >>= fun already ↦
        if already then
          pure H_edges
        else
          augmentToBiconnectedM rep.edges r n H_edges >>= fun mid_edges ↦
            findBBridgesM mid_edges r >>= fun bridges ↦
              augmentBBridgesM rep.edges r bridges mid_edges
  else
    TimeM.tick 1 >>= fun _ ↦ pure []

/-- **Soundness of `algo22M`**: On every `2`-edge-strongly biconnected digraph `G` on `Fin n`
represented by `rep : GraphRep G`, `algo22M rep` realizes a valid `Algo22Trace` and produces a
deduplicated edge list. -/
theorem algo22M_trace {n : ℕ} {G : Digraph (Fin n)} (rep : GraphRep G)
    (hG : IsTwoEdgeStronglyBiconnected G) :
    (algo22M rep).ret.Nodup ∧
    ∃ H G_mid : Digraph (Fin n),
      Algo22Trace G H G_mid (digraphOfEdges (algo22M rep).ret) := by
  have hn3 : 3 ≤ n := by
    have h := hG.card_ge_three
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
    exact_mod_cast h
  have hpos : 0 < n := by omega
  let r : Fin n := ⟨0, hpos⟩
  have hdgG : digraphOfEdges rep.edges = G := digraphOfEdges_rep_edges rep
  have h2sbG : IsTwoEdgeStronglyBiconnected (digraphOfEdges rep.edges) := by rw [hdgG]; exact hG
  have hm : 2 * n ≤ rep.edges.length := by
    rw [rep.edges_length]
    have h := two_mul_card_le_arcCount_of_isTwoEdgeStronglyBiconnected hG
    rwa [Fintype.card_fin] at h
  have h2ecG : IsTwoEdgeConnected (digraphOfEdges rep.edges) := h2sbG.isTwoEdgeConnected
  obtain ⟨hH_nd, _, hH_min, _⟩ := findMinimal2ECM_spec (r := r) h2ecG hn3 hm
  set H_edges := (findMinimal2ECM rep.edges r).ret
  have hH_2ec : IsTwoEdgeConnected (digraphOfEdges H_edges) := hH_min.isTwoEdgeConnected
  obtain ⟨hchk_iff, _⟩ := is2ESBFor2ECM_spec (r := r) hn3 hH_2ec
  simp only [algo22M, hpos, ↓reduceDIte, TimeM.ret_bind]
  cases halr : (is2ESBFor2ECM H_edges r).ret with
  | true =>
    simp only [↓reduceIte, TimeM.ret_pure]
    rw [hdgG] at hH_min
    exact ⟨hH_nd, digraphOfEdges H_edges, digraphOfEdges H_edges,
      Algo22Trace.already_valid hH_min (hchk_iff.mp halr)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
    have hnot2sb : ¬ IsTwoEdgeStronglyBiconnected (digraphOfEdges H_edges) := fun h ↦ by
      have ht := hchk_iff.mpr h
      rw [halr] at ht; simp at ht
    have hsc_H : IsStronglyConnected (digraphOfEdges H_edges) :=
      ((isTwoEdgeConnected_iff _).mp hH_2ec).1
    have hsbc_le : sbcCount (digraphOfEdges H_edges) - 1 ≤ n := by
      have h1 := sbcCount_le_card hsc_H
      rw [Fintype.card_fin] at h1; omega
    obtain ⟨hmid_nd, _, hphase1, _⟩ := augmentToBiconnectedM_spec (r := r)
      h2sbG.isStronglyBiconnected n H_edges hH_nd hH_min.le hsc_H hsbc_le
    set mid_edges := (augmentToBiconnectedM rep.edges r n H_edges).ret
    have hmid_le : digraphOfEdges mid_edges ≤ digraphOfEdges rep.edges :=
      hphase1.le_ambient hH_min.le
    have hmid_2ec : IsTwoEdgeConnected (digraphOfEdges mid_edges) := hH_2ec.mono hphase1.le
    obtain ⟨hbr_nd, _, hbr_iff, _⟩ := findBBridgesM_spec (r := r) hmid_nd hmid_2ec
    set bridges := (findBBridgesM mid_edges r).ret
    have hts : ∀ t ∈ bridges, t ∈ mid_edges := fun t ht ↦
      (digraphOfEdges_adj mid_edges t.1 t.2).mp ((hbr_iff t).mp ht).adj
    obtain ⟨hout_nd, hphase2, _⟩ := augmentBBridgesM_spec (r := r) h2sbG
      bridges mid_edges hmid_nd hmid_le hmid_2ec hts
    rw [hdgG] at hH_min hphase1 hphase2
    exact ⟨hout_nd, digraphOfEdges H_edges, digraphOfEdges mid_edges,
      Algo22Trace.augment hH_min hnot2sb hphase1 bridges hbr_nd hbr_iff hphase2⟩

/-- **Executable Lemma 2.3**: The digraph returned by `algo22M` is a `2`-edge-strongly biconnected
spanning subgraph of `G`. -/
theorem algo22M_output_isTwoEdgeStronglyBiconnected {n : ℕ} {G : Digraph (Fin n)}
    (rep : GraphRep G) (hG : IsTwoEdgeStronglyBiconnected G) :
    digraphOfEdges (algo22M rep).ret ≤ G ∧
    IsTwoEdgeStronglyBiconnected (digraphOfEdges (algo22M rep).ret) := by
  obtain ⟨_, H, G_mid, htrace⟩ := algo22M_trace rep hG
  exact ⟨htrace.output_le, htrace.output_isTwoEdgeStronglyBiconnected hG⟩

/-- **Theorem 2.6 (lines 323–330 of `arXiv:2207.03401`)**: Algorithm 2.2 runs in `O(n^2 m)` time.
There exists a universal constant `C : ℕ` such that on every `2`-edge-strongly biconnected digraph
`G` on `Fin n` with `m = arcCount G` arcs, `(algo22M rep).time ≤ C * n ^ 2 * arcCount G`. -/
theorem algo22M_time_bound :
    ∃ C : ℕ, ∀ (n : ℕ) (G : Digraph (Fin n)) (rep : GraphRep G),
      IsTwoEdgeStronglyBiconnected G →
      (algo22M rep).time ≤ C * n ^ 2 * arcCount G := by
  refine ⟨2000, fun n G rep hG ↦ ?_⟩
  have hn3 : 3 ≤ n := by
    have h := hG.card_ge_three
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
    exact_mod_cast h
  have hpos : 0 < n := by omega
  let r : Fin n := ⟨0, hpos⟩
  have hdgG : digraphOfEdges rep.edges = G := digraphOfEdges_rep_edges rep
  have h2sbG : IsTwoEdgeStronglyBiconnected (digraphOfEdges rep.edges) := by rw [hdgG]; exact hG
  have hmlen : rep.edges.length = arcCount G := rep.edges_length
  set m := arcCount G
  have hm : 2 * n ≤ m := by
    have h := two_mul_card_le_arcCount_of_isTwoEdgeStronglyBiconnected hG
    rwa [Fintype.card_fin] at h
  have h2ecG : IsTwoEdgeConnected (digraphOfEdges rep.edges) := h2sbG.isTwoEdgeConnected
  obtain ⟨hH_nd, hH_len, hH_min, hH_time⟩ :=
    findMinimal2ECM_spec (r := r) h2ecG hn3 (hmlen ▸ hm)
  rw [hmlen] at hH_time
  set H_edges := (findMinimal2ECM rep.edges r).ret
  have hH_2ec : IsTwoEdgeConnected (digraphOfEdges H_edges) := hH_min.isTwoEdgeConnected
  obtain ⟨_, hchk_time⟩ := is2ESBFor2ECM_spec (r := r) hn3 hH_2ec
  -- Useful elementary polynomial domination bounds on `ℕ` (since `3 ≤ n` and `2 * n ≤ m`).
  have hnm : n ^ 2 * m = n * (n * m) := by rw [sq, mul_assoc]
  have hn_pos : 1 ≤ n := by omega
  have hm_pos : 1 ≤ m := by omega
  have hn_le_m : n ≤ m := by omega
  have hn_le_nm : n ≤ n * m := Nat.le_mul_of_pos_right n hm_pos
  have hm_le_nm : m ≤ n * m := Nat.le_mul_of_pos_left m hn_pos
  have h1_le : 1 ≤ n ^ 2 * m := by
    rw [hnm]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega)
      (by omega)))
  have hn_le : n ≤ n ^ 2 * m := by
    rw [hnm]; exact hn_le_nm.trans (Nat.le_mul_of_pos_left _ hn_pos)
  have hm_le : m ≤ n ^ 2 * m := by
    rw [hnm]; exact hm_le_nm.trans (Nat.le_mul_of_pos_left _ hn_pos)
  have hn2_le : n * n ≤ n ^ 2 * m := by
    rw [hnm]; exact Nat.mul_le_mul_left n hn_le_nm
  have hnm_le : n * m ≤ n ^ 2 * m := by
    rw [hnm]; exact Nat.le_mul_of_pos_left _ hn_pos
  have hchk_bound : (is2ESBFor2ECM H_edges r).time ≤ 150 * (n ^ 2 * m) := by
    have hmul1 : H_edges.length * (4 + 3 * n + 6 * H_edges.length) ≤ 4 * n * (4 + 27 * n) :=
      Nat.mul_le_mul hH_len (by omega)
    have hmul2 : 4 * n * (4 + 27 * n) ≤ 124 * (n * n) := by
      have h1 : 4 + 27 * n ≤ 31 * n := by omega
      calc 4 * n * (4 + 27 * n) ≤ 4 * n * (31 * n) := Nat.mul_le_mul_left _ h1
        _ = 124 * (n * n) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm n 31 n, ← Nat.mul_assoc 4 31]
    omega
  have h2000 : 2000 * n ^ 2 * m = 2000 * (n ^ 2 * m) := Nat.mul_assoc 2000 (n ^ 2) m
  have h1500 : 1500 * n ^ 2 * m = 1500 * (n ^ 2 * m) := Nat.mul_assoc 1500 (n ^ 2) m
  simp only [algo22M, hpos, ↓reduceDIte, TimeM.time_bind]
  cases halr : (is2ESBFor2ECM H_edges r).ret with
  | true =>
    simp only [↓reduceIte, TimeM.time_pure]
    change (findMinimal2ECM rep.edges r).time + ((is2ESBFor2ECM H_edges r).time + 0) ≤ _
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
    have hsc_H : IsStronglyConnected (digraphOfEdges H_edges) :=
      ((isTwoEdgeConnected_iff _).mp hH_2ec).1
    have hsbc_le : sbcCount (digraphOfEdges H_edges) - 1 ≤ n := by
      have h1 := sbcCount_le_card hsc_H
      rw [Fintype.card_fin] at h1; omega
    obtain ⟨hmid_nd, hmid_len, hphase1, hph1_time⟩ := augmentToBiconnectedM_spec (r := r)
      h2sbG.isStronglyBiconnected n H_edges hH_nd hH_min.le hsc_H hsbc_le
    rw [hmlen] at hph1_time
    set mid_edges := (augmentToBiconnectedM rep.edges r n H_edges).ret
    have hmid_len5 : mid_edges.length ≤ 5 * n := by omega
    have hmid_le : digraphOfEdges mid_edges ≤ digraphOfEdges rep.edges :=
      hphase1.le_ambient hH_min.le
    have hmid_2ec : IsTwoEdgeConnected (digraphOfEdges mid_edges) := hH_2ec.mono hphase1.le
    obtain ⟨_, hbr_len, hbr_iff, hbr_time⟩ := findBBridgesM_spec (r := r) hmid_nd hmid_2ec
    set bridges := (findBBridgesM mid_edges r).ret
    have hbr_len5 : bridges.length ≤ 5 * n := hbr_len.trans hmid_len5
    have hts : ∀ t ∈ bridges, t ∈ mid_edges := fun t ht ↦
      (digraphOfEdges_adj mid_edges t.1 t.2).mp ((hbr_iff t).mp ht).adj
    obtain ⟨_, _, hph2_time⟩ := augmentBBridgesM_spec (r := r) h2sbG
      bridges mid_edges hmid_nd hmid_le hmid_2ec hts
    rw [hmlen] at hph2_time
    have hph1_bound : (augmentToBiconnectedM rep.edges r n H_edges).time ≤ 15 * (n ^ 2 * m) := by
      have h1 : 3 + 3 * n + 6 * m ≤ 12 * m := by omega
      have h2 : n * (3 + 3 * n + 6 * m) ≤ 12 * (n * m) := by
        calc n * (3 + 3 * n + 6 * m) ≤ n * (12 * m) := Nat.mul_le_mul_left n h1
          _ = 12 * (n * m) := Nat.mul_left_comm _ _ _
      omega
    have hbr_bound : (findBBridgesM mid_edges r).time ≤ 190 * (n ^ 2 * m) := by
      have h1 : mid_edges.length * (4 + 3 * n + 6 * mid_edges.length) ≤ 5 * n * (4 + 33 * n) :=
        Nat.mul_le_mul hmid_len5 (by omega)
      have h2 : 4 + 33 * n ≤ 37 * n := by omega
      have h3 : 5 * n * (4 + 33 * n) ≤ 185 * (n * n) := by
        calc 5 * n * (4 + 33 * n) ≤ 5 * n * (37 * n) := Nat.mul_le_mul_left _ h2
          _ = 185 * (n * n) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm n 37 n, ← Nat.mul_assoc 5 37]
      omega
    have hph2_bound : (augmentBBridgesM rep.edges r bridges mid_edges).time ≤ 80 * (n ^ 2 * m) := by
      have h1 : 4 + 3 * n + 7 * m ≤ 14 * m := by omega
      have h2 : n * (4 + 3 * n + 7 * m) ≤ 14 * (n * m) := by
        calc n * (4 + 3 * n + 7 * m) ≤ n * (14 * m) := Nat.mul_le_mul_left n h1
          _ = 14 * (n * m) := Nat.mul_left_comm _ _ _
      have h3 : 2 + n * (4 + 3 * n + 7 * m) ≤ 15 * (n * m) := by
        have h1nm : 1 ≤ n * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        omega
      have h4 : bridges.length * (2 + n * (4 + 3 * n + 7 * m)) ≤ 75 * (n ^ 2 * m) := by
        calc bridges.length * (2 + n * (4 + 3 * n + 7 * m))
            ≤ (5 * n) * (15 * (n * m)) := Nat.mul_le_mul hbr_len5 h3
          _ = 75 * (n * (n * m)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm n 15 (n * m), ← Nat.mul_assoc 5 15]
          _ = 75 * (n ^ 2 * m) := by rw [← hnm]
      omega
    change (findMinimal2ECM rep.edges r).time + ((is2ESBFor2ECM H_edges r).time +
      ((augmentToBiconnectedM rep.edges r n H_edges).time +
        ((findBBridgesM mid_edges r).time +
          (augmentBBridgesM rep.edges r bridges mid_edges).time))) ≤ _
    omega

end

end Papers.arxiv_2207_03401
