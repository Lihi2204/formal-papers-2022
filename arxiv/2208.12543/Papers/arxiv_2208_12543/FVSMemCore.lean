module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.FVSMemGates
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.List.GetD

/-!
# `W[P]`-Membership Circuit Correctness for Feedback Vertex Set

This module proves semantic equivalence (`binCSPToWCircuit_mem_iff`) between `BinCSP` and the
fixed-stride dynamic-programming circuit `binCSPToWCircuit` constructed in `FVSMemGates`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

section FVSMemCorrectness

private lemma evalCode_and_eq_true {x : List Bool} {gates : List (Unbounded.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Unbounded.signature x.length 0 gates) {j : ℕ} {ws : List ℕ}
    (hg : gates[j]? = some (Unbounded.Op.and ws.length, ws)) :
    (evalCode Unbounded.interpretation false x gates).getD (x.length + j) false = true ↔
      ∀ w ∈ ws, (evalCode Unbounded.interpretation false x gates).getD w false = true := by
  rw [getD_evalCode Unbounded.interpretation false x hcode hg, Unbounded.interpretation_and]
  simp only [decide_eq_true_eq]
  constructor
  · intro hall w hw
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    have h := hall ⟨idx, hidx⟩
    rw [List.getElem?_eq_getElem hidx] at h
    exact h
  · intro hall ⟨idx, hidx⟩
    rw [List.getElem?_eq_getElem hidx]
    exact hall ws[idx] (List.getElem_mem hidx)

private lemma evalCode_or_eq_true {x : List Bool} {gates : List (Unbounded.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Unbounded.signature x.length 0 gates) {j : ℕ} {ws : List ℕ}
    (hg : gates[j]? = some (Unbounded.Op.or ws.length, ws)) :
    (evalCode Unbounded.interpretation false x gates).getD (x.length + j) false = true ↔
      ∃ w ∈ ws, (evalCode Unbounded.interpretation false x gates).getD w false = true := by
  rw [getD_evalCode Unbounded.interpretation false x hcode hg, Unbounded.interpretation_or]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨idx, hidx⟩, h⟩
    rw [List.getElem?_eq_getElem hidx] at h
    exact ⟨ws[idx], List.getElem_mem hidx, h⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    refine ⟨⟨idx, hidx⟩, ?_⟩
    rw [List.getElem?_eq_getElem hidx]
    exact h

private lemma evalCode_not_eq {x : List Bool} {gates : List (Unbounded.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Unbounded.signature x.length 0 gates) {j w : ℕ}
    (hg : gates[j]? = some (Unbounded.Op.not, [w])) :
    (evalCode Unbounded.interpretation false x gates).getD (x.length + j) false =
      !((evalCode Unbounded.interpretation false x gates).getD w false) := by
  rw [getD_evalCode Unbounded.interpretation false x hcode hg]
  rfl

private lemma evalCode_or2_eq_true {x : List Bool} {gates : List (Unbounded.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Unbounded.signature x.length 0 gates) {j w₁ w₂ : ℕ}
    (hg : gates[j]? = some (Unbounded.Op.or 2, [w₁, w₂])) :
    (evalCode Unbounded.interpretation false x gates).getD (x.length + j) false = true ↔
      (evalCode Unbounded.interpretation false x gates).getD w₁ false = true ∨
      (evalCode Unbounded.interpretation false x gates).getD w₂ false = true := by
  have h := evalCode_or_eq_true hcode (ws := [w₁, w₂]) hg
  simpa using h

/-- Parent index in `ord` for a forest ordering: returns the unique `j > s` with
`ord[j].1 = ord[s].2` if `ord[s].2 ≠ ord[s].1`, or `s` itself if `s` is a root. -/
private def upStep (ord : List (ℕ × ℕ)) (s : ℕ) : ℕ :=
  let p := ord.getD s (0, 0)
  if s < ord.length ∧ p.2 ≠ p.1 then
    (ord.map Prod.fst).idxOf p.2
  else s

private lemma upStep_spec {G : Cslib.Complexity.Graph} {rem : List ℕ}
    (hrem_nd : rem.Nodup) (hac : (G.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic) :
    let ord := forestOrder G rem
    (∀ s < ord.length,
      (ord.getD s (0, 0)).2 = (ord.getD s (0, 0)).1 → upStep ord s = s) ∧
    (∀ s < ord.length,
      (ord.getD s (0, 0)).2 ≠ (ord.getD s (0, 0)).1 →
        s < upStep ord s ∧ upStep ord s < ord.length ∧
        (ord.getD (upStep ord s) (0, 0)).1 = (ord.getD s (0, 0)).2 ∧
        G.toSimpleGraph.Adj (ord.getD s (0, 0)).1 (ord.getD (upStep ord s) (0, 0)).1) ∧
    (∀ s t, s < t → t < ord.length →
      G.toSimpleGraph.Adj (ord.getD s (0, 0)).1 (ord.getD t (0, 0)).1 →
        (ord.getD s (0, 0)).2 = (ord.getD t (0, 0)).1 ∧
        (ord.getD s (0, 0)).1 ≠ (ord.getD t (0, 0)).1 ∧
        upStep ord s = t) := by
  have hspec := forestOrder_spec hrem_nd ((isAcyclicB_eq_true_iff hrem_nd).2 hac)
  set ord := forestOrder G rem
  obtain ⟨hnd_ord, _, hprop⟩ := hspec
  refine ⟨?_, ?_, ?_⟩
  · intro s _ heq
    dsimp only [upStep]
    exact ite_eq_right_iff.2 fun h => (h.2 heq).elim
  · intro s hs hne
    have hps := hprop s hs
    have hget_s : ord.getD s (0, 0) = ord[s] := List.getD_eq_getElem _ _ hs
    rw [hget_s] at hne ⊢
    obtain ⟨hadj, ⟨j, hj, hsj, hj_eq⟩, _⟩ := hps.2 hne
    have hidx_eq : (ord.map Prod.fst).idxOf ord[s].2 = j := by
      rw [← hj_eq]
      have h1 : (ord.map Prod.fst)[j]'(by simpa using hj) = ord[j].1 := by simp
      rw [← h1]
      exact List.Nodup.idxOf_getElem hnd_ord j (by simpa using hj)
    have hup : upStep ord s = j := by
      dsimp only [upStep]
      rw [hget_s, ite_eq_left_iff.2 fun h => (h ⟨hs, hne⟩).elim, hidx_eq]
    rw [hup, List.getD_eq_getElem _ _ hj, hj_eq]
    exact ⟨hsj, hj, rfl, hadj⟩
  · intro s t hst ht hadj
    have hs : s < ord.length := lt_trans hst ht
    have hps := hprop s hs
    have hget_s : ord.getD s (0, 0) = ord[s] := List.getD_eq_getElem _ _ hs
    have hget_t : ord.getD t (0, 0) = ord[t] := List.getD_eq_getElem _ _ ht
    rw [hget_s, hget_t] at hadj ⊢
    have hne : ord[s].2 ≠ ord[s].1 := fun heq =>
      hps.1 heq t ht hst hadj
    obtain ⟨_, _, huniq⟩ := hps.2 hne
    have ht_eq : ord[t].1 = ord[s].2 := huniq t ht hst hadj
    have hidx_eq : (ord.map Prod.fst).idxOf ord[s].2 = t := by
      rw [← ht_eq]
      have h1 : (ord.map Prod.fst)[t]'(by simpa using ht) = ord[t].1 := by simp
      rw [← h1]
      exact List.Nodup.idxOf_getElem hnd_ord t (by simpa using ht)
    have hup : upStep ord s = t := by
      dsimp only [upStep]
      rw [hget_s, ite_eq_left_iff.2 fun h => (h ⟨hs, hne⟩).elim, hidx_eq]
    exact ⟨ht_eq.symm, hadj.ne, hup⟩

private lemma upStep_iter_le {G : Cslib.Complexity.Graph} {rem : List ℕ}
    (hrem_nd : rem.Nodup) (hac : (G.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic) :
    let ord := forestOrder G rem
    ∀ s < ord.length, ∀ k, s ≤ (upStep ord)^[k] s ∧ (upStep ord)^[k] s < ord.length := by
  have hup := upStep_spec hrem_nd hac
  dsimp only
  set ord := forestOrder G rem
  intro s hs k
  induction k with
  | zero => exact ⟨le_rfl, hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set u := (upStep ord)^[k] s
    by_cases hfix : (ord.getD u (0, 0)).2 = (ord.getD u (0, 0)).1
    · rw [hup.1 u ih.2 hfix]; exact ih
    · have h := hup.2.1 u ih.2 hfix
      exact ⟨le_trans ih.1 h.1.le, h.2.1⟩

private lemma upStep_reaches_root {G : Cslib.Complexity.Graph} {rem : List ℕ}
    (hrem_nd : rem.Nodup) (hac : (G.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic) :
    let ord := forestOrder G rem
    ∀ s < ord.length,
      ∃ r < ord.length, (ord.getD r (0, 0)).2 = (ord.getD r (0, 0)).1 ∧
        ∃ k, (upStep ord)^[k] s = r := by
  have hup := upStep_spec hrem_nd hac
  dsimp only
  set ord := forestOrder G rem
  intro s hs
  -- Strong induction on `ord.length - s`
  suffices ∀ n s, s < ord.length → ord.length - s ≤ n →
      ∃ r < ord.length, (ord.getD r (0, 0)).2 = (ord.getD r (0, 0)).1 ∧
        ∃ k, (upStep ord)^[k] s = r from this (ord.length - s) s hs le_rfl
  intro n
  induction n with
  | zero => intro s hs h0; omega
  | succ n ih =>
    intro s hs hle
    by_cases hfix : (ord.getD s (0, 0)).2 = (ord.getD s (0, 0)).1
    · exact ⟨s, hs, hfix, 0, rfl⟩
    · have h := hup.2.1 s hs hfix
      obtain ⟨r, hr, hr_fix, k, hk⟩ := ih (upStep ord s) h.2.1 (by omega)
      exact ⟨r, hr, hr_fix, k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma upStep_fixed_iter {G : Cslib.Complexity.Graph} {rem : List ℕ}
    (hrem_nd : rem.Nodup) (hac : (G.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic)
    {r : ℕ} (hr : r < (forestOrder G rem).length)
    (hfix : ((forestOrder G rem).getD r (0, 0)).2 = ((forestOrder G rem).getD r (0, 0)).1) :
    ∀ k, (upStep (forestOrder G rem))^[k] r = r
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', upStep_fixed_iter hrem_nd hac hr hfix k]
    exact (upStep_spec hrem_nd hac).1 r hr hfix

private lemma upStep_strict_lt_of_ne {G : Cslib.Complexity.Graph} {rem : List ℕ}
    (hrem_nd : rem.Nodup) (hac : (G.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic)
    {s t k : ℕ} (hs : s < (forestOrder G rem).length)
    (hk : (upStep (forestOrder G rem))^[k] s = t) (hne : s ≠ t) :
    s < t := by
  have hup := upStep_spec hrem_nd hac
  cases k with
  | zero => simp only [Function.iterate_zero_apply] at hk; exact (hne hk).elim
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    by_cases hfix : ((forestOrder G rem).getD s (0, 0)).2 = ((forestOrder G rem).getD s (0, 0)).1
    · rw [hup.1 s hs hfix, upStep_fixed_iter hrem_nd hac hs hfix k] at hk
      exact (hne hk).elim
    · have h1 := hup.2.1 s hs hfix
      have h2 := (upStep_iter_le hrem_nd hac (upStep (forestOrder G rem) s) h1.2.1 k).1
      rw [hk] at h2
      exact lt_of_lt_of_le h1.1 h2

private lemma upStep_unique_child {G : Cslib.Complexity.Graph} {rem : List ℕ}
    (hrem_nd : rem.Nodup) (hac : (G.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic)
    {s t k : ℕ} (hs : s < (forestOrder G rem).length)
    (hk : (upStep (forestOrder G rem))^[k] s = t) (hne : s ≠ t) :
    ∃ c < t, upStep (forestOrder G rem) c = t ∧ (∃ k', (upStep (forestOrder G rem))^[k'] s = c) ∧
      ∀ c' < t, upStep (forestOrder G rem) c' = t →
        (∃ k'', (upStep (forestOrder G rem))^[k''] s = c') → c' = c := by
  have hup := upStep_spec hrem_nd hac
  set ord := forestOrder G rem
  -- Take minimal `m` with `upStep^[m] s = t`
  have hex : ∃ m, (upStep ord)^[m] s = t := ⟨k, hk⟩
  classical
  set m := Nat.find hex
  have hm_eq : (upStep ord)^[m] s = t := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    rw [h0'] at hm_eq
    exact hne hm_eq
  set c := (upStep ord)^[m - 1] s
  have hc_lt_ord : c < ord.length := (upStep_iter_le hrem_nd hac s hs (m - 1)).2
  have hc_up : upStep ord c = t := by
    have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (upStep ord) (m - 1) s, Nat.succ_eq_add_one, hsucc]
    exact hm_eq
  have hc_ne : c ≠ t := by
    intro hct
    have hmin := Nat.find_min hex (m := m - 1) (by omega)
    exact hmin hct
  have hc_lt : c < t := upStep_strict_lt_of_ne hrem_nd hac hc_lt_ord (k := 1) hc_up hc_ne
  refine ⟨c, hc_lt, hc_up, ⟨m - 1, rfl⟩, ?_⟩
  intro c' hc'_lt hc'_up ⟨k', hk'⟩
  -- Compare `k'` with `m - 1`
  by_cases hlt : k' < m - 1
  · exfalso
    have h1 : (upStep ord)^[k' + 1] s = t := by
      rw [Function.iterate_succ_apply', hk', hc'_up]
    exact Nat.find_min hex (m := k' + 1) (by omega) h1
  · by_cases heq : k' = m - 1
    · rw [← hk', heq]
    · exfalso
      have hge : m ≤ k' := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [Nat.add_comm, Function.iterate_add_apply, hm_eq] at hk'
      have ht_lt : t < ord.length := (upStep_iter_le hrem_nd hac s hs m).2 |> fun h => hm_eq ▸ h
      have hle := (upStep_iter_le hrem_nd hac t ht_lt j).1
      rw [hk'] at hle
      omega

private theorem binCSPToWCircuit_mem_iff_aux (I : BinCSPInstance) (W rem : List ℕ)
    (hW_nd : W.Nodup) (hW_sub : ∀ w ∈ W, w ∈ I.graph.vertices)
    (hrem_nd : rem.Nodup) (hrem_iff : ∀ v, v ∈ rem ↔ v ∈ I.graph.vertices ∧ v ∉ W)
    (hrem_ac : (I.graph.toSimpleGraph.induce {v | v ∈ rem}).IsAcyclic) :
    I ∈ BinCSP ↔
      WeightedCircuitSATInstance.mk
        (fvsToCircuitAux I W (forestOrder I.graph rem) (vcEntries W I.domains)) W.length ∈
          WeightedCircuitSAT := by
  have hord_spec := forestOrder_spec hrem_nd ((isAcyclicB_eq_true_iff hrem_nd).2 hrem_ac)
  have hup := upStep_spec hrem_nd hrem_ac
  set ord := forestOrder I.graph rem
  set entries := vcEntries W I.domains
  set M := entries.length
  set k := W.length
  set N := ord.length
  set D := I.domains.length
  set badPairs := fvsBadPairs I W entries
  set B := badPairs.length
  set base3 := 2 * M + k + B
  set base4 := base3 + N * D * (N + 1)
  set gates := fvsCircuitGatesAux I W ord entries
  have hcode : Program.IsCodeFrom Unbounded.signature M 0 gates :=
    isCodeFrom_fvsCircuitGatesAux I W ord entries
  -- Length lemmas for each block
  have hl1 : (fvsNotGates M).length = M := by simp [fvsNotGates_eq]
  have hl2a : (fvsF1Gates W entries).length = k := by simp [fvsF1Gates_eq, k]
  have hl2b : (fvsF2Gates M badPairs).length = B := by simp [fvsF2Gates_eq, B]
  have hl3 : (fvsDPGates I W entries ord base3).length = N * D * (N + 1) := by
    rw [length_fvsDPGates]; ring
  have hl4 : (fvsRootGates ord D base3).length = N := by simp [fvsRootGates_eq, N]
  -- Gate lookup lemmas into `gates`
  have hgate_not : ∀ m < M, gates[m]? = some (Unbounded.Op.not, [m]) := by
    intro m hm
    have hlt : m < (fvsNotGates M).length := by omega
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_left hlt, fvsNotGates_eq, List.getElem?_map,
      List.getElem?_range hm]
    rfl
  have hgate_f1 : ∀ idx < k, gates[M + idx]? =
      some (Unbounded.Op.or
        ((List.range M).filter fun m => (entries.getD m (0, 0)).1 == idx).length,
        (List.range M).filter fun m => (entries.getD m (0, 0)).1 == idx) := by
    intro idx hidx
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hl2a]; exact hidx), fvsF1Gates_eq, List.getElem?_map,
      List.getElem?_range hidx]
    rfl
  have hgate_f2 : ∀ j (hj : j < B), gates[M + k + j]? =
      some (Unbounded.Op.or 2, [M + badPairs[j].1, M + badPairs[j].2]) := by
    intro j hj
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1,
      show M + k + j - M = k + j by omega,
      List.getElem?_append_right (by rw [hl2a]; omega), hl2a, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hl2b]; exact hj), fvsF2Gates_eq, List.getElem?_map,
      List.getElem?_eq_getElem hj]
    rfl
  have hgate_dp_ch : ∀ t < N, ∀ d < D, ∀ s < N,
      gates[M + k + B + (t * D + d) * (N + 1) + s]? =
        let v := (ord.getD t (0, 0)).1
        let dom := I.domains.getD d (0, 0)
        let cs := ord.getD s (0, 0)
        some (if decide (s + 1 ≤ t) && cs.2 == v && cs.1 != v then
          let ws := ((List.range D).filter fun d' =>
            let dom' := I.domains.getD d' (0, 0)
            dom'.1 == cs.1 && allowsB I v cs.1 dom.2 dom'.2).map fun d' =>
              fvsYWire base3 N D s d'
          (Unbounded.Op.or ws.length, ws)
        else (Unbounded.Op.and 0, [])) := by
    intro t ht d hd s hs
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1,
      show M + k + B + (t * D + d) * (N + 1) + s - M = k + B + (t * D + d) * (N + 1) + s by omega,
      List.getElem?_append_right (by rw [hl2a]; omega), hl2a,
      show k + B + (t * D + d) * (N + 1) + s - k = B + (t * D + d) * (N + 1) + s by omega,
      List.getElem?_append_right (by rw [hl2b]; omega), hl2b,
      show B + (t * D + d) * (N + 1) + s - B = (t * D + d) * (N + 1) + s by omega]
    have hlt_dp : (t * D + d) * (N + 1) + s < (fvsDPGates I W entries ord base3).length := by
      rw [hl3]
      have htd : t * D + d + 1 ≤ N * D := by
        have h1 : (t + 1) * D ≤ N * D := Nat.mul_le_mul_right D ht
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h2 : (t * D + d + 1) * (N + 1) ≤ N * D * (N + 1) :=
        Nat.mul_le_mul_right (N + 1) htd
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    rw [List.getElem?_append_left hlt_dp]
    simp only [fvsDPGates_eq]
    have hidx_eq : (t * D + d) * (N + 1) + s = t * (D * (N + 1)) + (d * (N + 1) + s) := by ring
    rw [hidx_eq]
    have hlt_in : d * (N + 1) + s < D * (N + 1) := by
      have h1 : (d + 1) * (N + 1) ≤ D * (N + 1) := Nat.mul_le_mul_right (N + 1) hd
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [getElem?_flatMap_range_const N (D * (N + 1)) _
      (fun t' _ => length_flatMap_range_const D (N + 1) _ fun d' _ =>
        length_fvsDPCell I W entries ord base3 t' d') ht hlt_in]
    rw [getElem?_flatMap_range_const D (N + 1) _
      (fun d' _ => length_fvsDPCell I W entries ord base3 t d') hd (by omega)]
    simp only [fvsDPCell_eq]
    rw [List.getElem?_append_left (by simp [N, hs]), List.getElem?_map, List.getElem?_range hs]
    rfl
  have hgate_dp_y : ∀ t < N, ∀ d < D,
      gates[M + k + B + (t * D + d) * (N + 1) + N]? =
        let v := (ord.getD t (0, 0)).1
        let dom := I.domains.getD d (0, 0)
        some (if dom.1 == v then
          let wBad := ((List.range M).filter fun m =>
            let e := entries.getD m (0, 0)
            let w := W.getD e.1 0
            isAdjB I.graph v w && !allowsB I v w dom.2 e.2).map fun m => M + m
          let chWires := (List.range N).map fun s => base3 + (t * D + d) * (N + 1) + s
          let ws := wBad ++ chWires
          (Unbounded.Op.and ws.length, ws)
        else (Unbounded.Op.or 0, [])) := by
    intro t ht d hd
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1,
      show M + k + B + (t * D + d) * (N + 1) + N - M = k + B + (t * D + d) * (N + 1) + N by omega,
      List.getElem?_append_right (by rw [hl2a]; omega), hl2a,
      show k + B + (t * D + d) * (N + 1) + N - k = B + (t * D + d) * (N + 1) + N by omega,
      List.getElem?_append_right (by rw [hl2b]; omega), hl2b,
      show B + (t * D + d) * (N + 1) + N - B = (t * D + d) * (N + 1) + N by omega]
    have hlt_dp : (t * D + d) * (N + 1) + N < (fvsDPGates I W entries ord base3).length := by
      rw [hl3]
      have htd : t * D + d + 1 ≤ N * D := by
        have h1 : (t + 1) * D ≤ N * D := Nat.mul_le_mul_right D ht
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h2 : (t * D + d + 1) * (N + 1) ≤ N * D * (N + 1) :=
        Nat.mul_le_mul_right (N + 1) htd
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    rw [List.getElem?_append_left hlt_dp]
    simp only [fvsDPGates_eq]
    have hidx_eq : (t * D + d) * (N + 1) + N = t * (D * (N + 1)) + (d * (N + 1) + N) := by ring
    rw [hidx_eq]
    have hlt_in : d * (N + 1) + N < D * (N + 1) := by
      have h1 : (d + 1) * (N + 1) ≤ D * (N + 1) := Nat.mul_le_mul_right (N + 1) hd
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [getElem?_flatMap_range_const N (D * (N + 1)) _
      (fun t' _ => length_flatMap_range_const D (N + 1) _ fun d' _ =>
        length_fvsDPCell I W entries ord base3 t' d') ht hlt_in]
    rw [getElem?_flatMap_range_const D (N + 1) _
      (fun d' _ => length_fvsDPCell I W entries ord base3 t d') hd (by omega)]
    simp only [fvsDPCell_eq]
    rw [List.getElem?_append_right (by simp [N]), List.length_map, List.length_range, Nat.sub_self]
    rfl
  have hgate_root : ∀ t < N,
      gates[M + k + B + N * D * (N + 1) + t]? =
        let p := ord.getD t (0, 0)
        some (if p.1 == p.2 then
          let ws := (List.range D).map fun d => fvsYWire base3 N D t d
          (Unbounded.Op.or ws.length, ws)
        else (Unbounded.Op.and 0, [])) := by
    intro t ht
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1,
      show M + k + B + N * D * (N + 1) + t - M = k + B + N * D * (N + 1) + t by omega,
      List.getElem?_append_right (by rw [hl2a]; omega), hl2a,
      show k + B + N * D * (N + 1) + t - k = B + N * D * (N + 1) + t by omega,
      List.getElem?_append_right (by rw [hl2b]; omega), hl2b,
      show B + N * D * (N + 1) + t - B = N * D * (N + 1) + t by omega,
      List.getElem?_append_right (by rw [hl3]; omega), hl3, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hl4]; exact ht), fvsRootGates_eq, List.getElem?_map,
      List.getElem?_range ht]
    rfl
  have hgate_out :
      gates[M + k + B + N * D * (N + 1) + N]? =
        let ws :=
          ((List.range k).map fun i => 2 * M + i) ++
          ((List.range B).map fun j => 2 * M + k + j) ++
          ((List.range N).map fun t => base4 + t)
        some (Unbounded.Op.and ws.length, ws) := by
    simp only [gates, fvsCircuitGatesAux_eq, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1,
      show M + k + B + N * D * (N + 1) + N - M = k + B + N * D * (N + 1) + N by omega,
      List.getElem?_append_right (by rw [hl2a]; omega), hl2a,
      show k + B + N * D * (N + 1) + N - k = B + N * D * (N + 1) + N by omega,
      List.getElem?_append_right (by rw [hl2b]; omega), hl2b,
      show B + N * D * (N + 1) + N - B = N * D * (N + 1) + N by omega,
      List.getElem?_append_right (by rw [hl3]; omega), hl3, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [hl4]), hl4, Nat.sub_self]
    simp only [fvsOutGate_eq, List.getElem?_cons_zero, List.append_assoc]
    rfl
  have hEntryDom : ∀ idx < M,
      (entries.getD idx (0, 0)).1 < k ∧
      (W.getD (entries.getD idx (0, 0)).1 0, (entries.getD idx (0, 0)).2) ∈ I.domains := by
    intro idx hidx
    rw [List.getD_eq_getElem _ _ hidx]
    have hmem : entries[idx] ∈ vcEntries W I.domains := List.getElem_mem hidx
    simp only [vcEntries_eq, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨i, hi, ⟨v, c⟩, ⟨hdom, hv⟩, heq⟩ := hmem
    rw [← heq]
    refine ⟨hi, ?_⟩
    dsimp only at hv ⊢
    rwa [← hv]
  -- Evaluate the circuit output in terms of `evalCode`
  have heval_out : ∀ x : Cslib.BitString M,
      (fvsToCircuitAux I W ord entries).2.eval Unbounded.interpretation x 0 = true ↔
        let tr := evalCode Unbounded.interpretation false (List.ofFn x) gates
        (∀ i < k, tr.getD (2 * M + i) false = true) ∧
        (∀ j < B, tr.getD (2 * M + k + j) false = true) ∧
        (∀ t < N, tr.getD (base4 + t) false = true) := by
    intro x
    have hout : ((fvsToCircuitAux I W ord entries).2.outputs 0).toNat = base4 + N :=
      congrArg (fun c => c.2.headD 0) (code_fvsToCircuitAux I W ord entries)
    have hev := Circuit.eval_eq_getD (c := (fvsToCircuitAux I W ord entries).2)
      Unbounded.interpretation false (x := x) (j := 0)
    rw [hev, hout, code_fvsToCircuitAux]
    change (evalCode Unbounded.interpretation false (List.ofFn x) gates).getD (base4 + N) false =
      true ↔ _
    have hidx : base4 + N = (List.ofFn x).length + (M + k + B + N * D * (N + 1) + N) := by
      simp only [List.length_ofFn, base4, base3]; omega
    rw [hidx, evalCode_and_eq_true (by simpa using hcode) hgate_out]
    simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · intro hall
      exact ⟨fun i hi => hall _ (Or.inl (Or.inl ⟨i, hi, rfl⟩)),
        fun j hj => hall _ (Or.inl (Or.inr ⟨j, hj, rfl⟩)),
        fun t ht => hall _ (Or.inr ⟨t, ht, rfl⟩)⟩
    · rintro ⟨h1, h2, h3⟩ w ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact h1 i hi
      · exact h2 j hj
      · exact h3 t ht
  -- Key DP invariant for any weight-`k` input `x` with unique chosen entry `mOf` per `idx < k`
  have hdp_iff : ∀ (x : Cslib.BitString M)
      (mOf : (idx : ℕ) → idx < k → ℕ)
      (hmOf_lt : ∀ idx (hidx : idx < k), mOf idx hidx < M)
      (hmOf_fst : ∀ idx (hidx : idx < k), (entries.getD (mOf idx hidx) (0, 0)).1 = idx)
      (hmOf_true : ∀ idx (hidx : idx < k), x ⟨mOf idx hidx, hmOf_lt idx hidx⟩ = true)
      (hrow_uniq : ∀ p (hp : p < M), x ⟨p, hp⟩ = true →
        p = mOf (entries.getD p (0, 0)).1 (hEntryDom p hp).1),
      let tr := evalCode Unbounded.interpretation false (List.ofFn x) gates
      ∀ t < N, ∀ d < D,
        tr.getD (fvsYWire base3 N D t d) false = true ↔
          (I.domains.getD d (0, 0)).1 = (ord.getD t (0, 0)).1 ∧
          ∃ η : ℕ → ℕ,
            η (ord.getD t (0, 0)).1 = (I.domains.getD d (0, 0)).2 ∧
            (∀ s < N, (∃ r, (upStep ord)^[r] s = t) →
              ((ord.getD s (0, 0)).1, η (ord.getD s (0, 0)).1) ∈ I.domains) ∧
            (∀ s < N, (∃ r, (upStep ord)^[r] s = t) →
              ∀ idx (hidx : idx < k),
                I.graph.toSimpleGraph.Adj (ord.getD s (0, 0)).1 (W.getD idx 0) →
                  I.allows (ord.getD s (0, 0)).1 (W.getD idx 0)
                    (η (ord.getD s (0, 0)).1) (entries.getD (mOf idx hidx) (0, 0)).2) ∧
            (∀ s₁ < N, ∀ s₂ < N, (∃ r, (upStep ord)^[r] s₁ = t) →
              (∃ r, (upStep ord)^[r] s₂ = t) →
              I.graph.toSimpleGraph.Adj (ord.getD s₁ (0, 0)).1 (ord.getD s₂ (0, 0)).1 →
                I.allows (ord.getD s₁ (0, 0)).1 (ord.getD s₂ (0, 0)).1
                  (η (ord.getD s₁ (0, 0)).1) (η (ord.getD s₂ (0, 0)).1)) := by
    intro x mOf hmOf_lt hmOf_fst hmOf_true hrow_uniq
    dsimp only
    set tr := evalCode Unbounded.interpretation false (List.ofFn x) gates
    have htr_in : ∀ m (hm : m < M), tr.getD m false = x ⟨m, hm⟩ := by
      intro m hm
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hm]),
        List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_ofFn]
    have htr_not : ∀ m (hm : m < M), tr.getD (M + m) false = !(x ⟨m, hm⟩) := by
      intro m hm
      have hidx : M + m = (List.ofFn x).length + m := by simp
      rw [hidx, evalCode_not_eq (by simpa using hcode) (hgate_not m hm), htr_in m hm]
    -- Strong induction on `t`
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht d hd
      set v := (ord.getD t (0, 0)).1
      set dom := I.domains.getD d (0, 0)
      have hidx_y : fvsYWire base3 N D t d =
          (List.ofFn x).length + (M + k + B + (t * D + d) * (N + 1) + N) := by
        simp only [fvsYWire_eq, List.length_ofFn, base3]; omega
      have hg_y := hgate_dp_y t ht d hd
      dsimp only at hg_y
      by_cases hdom_v : dom.1 = v
      · -- `dom.1 = v`
        have hbeq : (dom.1 == v) = true := beq_iff_eq.2 hdom_v
        rw [ite_eq_left_iff.2 fun h => (h hbeq).elim] at hg_y
        rw [hidx_y, evalCode_and_eq_true (by simpa using hcode) hg_y]
        have hdom_mem : (v, dom.2) ∈ I.domains := by
          rw [← hdom_v]
          dsimp only [dom]
          rw [List.getD_eq_getElem _ _ hd]
          exact List.getElem_mem hd
        -- Split the `AND` into W-compatibility and child-compatibility
        have hand_split :
            (∀ w ∈ ((List.range M).filter fun m =>
                let e := entries.getD m (0, 0)
                let w := W.getD e.1 0
                isAdjB I.graph v w && !allowsB I v w dom.2 e.2).map (M + ·) ++
              (List.range N).map fun s => base3 + (t * D + d) * (N + 1) + s,
              tr.getD w false = true) ↔
            (∀ idx (hidx : idx < k), I.graph.toSimpleGraph.Adj v (W.getD idx 0) →
              I.allows v (W.getD idx 0) dom.2 (entries.getD (mOf idx hidx) (0, 0)).2) ∧
            (∀ s < t, (ord.getD s (0, 0)).2 = v → (ord.getD s (0, 0)).1 ≠ v →
              ∃ d' < D, (I.domains.getD d' (0, 0)).1 = (ord.getD s (0, 0)).1 ∧
                I.allows v (ord.getD s (0, 0)).1 dom.2 (I.domains.getD d' (0, 0)).2 ∧
                tr.getD (fvsYWire base3 N D s d') false = true) := by
          simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
          constructor
          · intro hall
            refine ⟨?_, ?_⟩
            · intro idx hidx hadj
              by_contra hnall
              have hadjB : isAdjB I.graph v (W.getD idx 0) = true :=
                (isAdjB_eq_true_iff I.graph _ _).2 hadj
              have hnallB : allowsB I v (W.getD idx 0) dom.2
                  (entries.getD (mOf idx hidx) (0, 0)).2 = false :=
                Bool.eq_false_iff.2 fun h => hnall ((allowsB_eq_true_iff I _ _ _ _).1 h)
              have hnot := hall (M + mOf idx hidx) (Or.inl ⟨mOf idx hidx,
                ⟨hmOf_lt idx hidx, by
                  simp only [Bool.and_eq_true, Bool.not_eq_true', hmOf_fst idx hidx]
                  exact ⟨hadjB, hnallB⟩⟩, rfl⟩)
              rw [htr_not (mOf idx hidx) (hmOf_lt idx hidx), hmOf_true idx hidx] at hnot
              cases hnot
            · intro s hst hpar hne
              have hsN : s < N := lt_trans hst ht
              have hch := hall (base3 + (t * D + d) * (N + 1) + s) (Or.inr ⟨s, hsN, rfl⟩)
              have hidx_s : base3 + (t * D + d) * (N + 1) + s =
                  (List.ofFn x).length + (M + k + B + (t * D + d) * (N + 1) + s) := by
                simp only [List.length_ofFn, base3]; omega
              have hgs := hgate_dp_ch t ht d hd s hsN
              dsimp only at hgs
              have hcond : (decide (s + 1 ≤ t) && (ord.getD s (0, 0)).2 == v &&
                  (ord.getD s (0, 0)).1 != v) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
                exact ⟨⟨hst, hpar⟩, hne⟩
              dsimp only [v] at hcond
              rw [ite_eq_left_iff.2 fun h => (h hcond).elim] at hgs
              rw [hidx_s, evalCode_or_eq_true (by simpa using hcode) hgs] at hch
              simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
                beq_iff_eq] at hch
              obtain ⟨_, ⟨d', ⟨hd', hdom', hallB⟩, rfl⟩, htr'⟩ := hch
              exact ⟨d', hd', hdom', (allowsB_eq_true_iff I _ _ _ _).1 hallB, htr'⟩
          · rintro ⟨hWok, hchok⟩ w (⟨m, ⟨hm, hbad⟩, rfl⟩ | ⟨s, hsN, rfl⟩)
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
              rw [htr_not m hm]
              cases hx : x ⟨m, hm⟩ with
              | false => rfl
              | true =>
                exfalso
                have hmeq := hrow_uniq m hm hx
                set idx := (entries.getD m (0, 0)).1
                have hidx : idx < k := (hEntryDom m hm).1
                have hadj := (isAdjB_eq_true_iff I.graph _ _).1 hbad.1
                have hall := hWok idx hidx hadj
                have hallB : allowsB I v (W.getD idx 0) dom.2
                    (entries.getD (mOf idx hidx) (0, 0)).2 = true :=
                  (allowsB_eq_true_iff I _ _ _ _).2 hall
                rw [← hmeq] at hallB
                exact Bool.noConfusion (hbad.2.symm.trans hallB)
            · have hidx_s : base3 + (t * D + d) * (N + 1) + s =
                  (List.ofFn x).length + (M + k + B + (t * D + d) * (N + 1) + s) := by
                simp only [List.length_ofFn, base3]; omega
              have hgs := hgate_dp_ch t ht d hd s hsN
              dsimp only at hgs
              by_cases hcond : (decide (s + 1 ≤ t) &&
                  (ord.getD s (0, 0)).2 == (ord.getD t (0, 0)).1 &&
                  (ord.getD s (0, 0)).1 != (ord.getD t (0, 0)).1) = true
              · rw [ite_eq_left_iff.2 fun h => (h hcond).elim] at hgs
                rw [hidx_s, evalCode_or_eq_true (by simpa using hcode) hgs]
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcond
                obtain ⟨d', hd', hdom', hall, htr'⟩ := hchok s hcond.1.1 hcond.1.2 hcond.2
                refine ⟨fvsYWire base3 N D s d', ?_, htr'⟩
                simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
                  beq_iff_eq]
                exact ⟨d', ⟨hd', hdom', (allowsB_eq_true_iff I _ _ _ _).2 hall⟩, rfl⟩
              · rw [ite_eq_right_iff.2 fun h => (hcond h).elim] at hgs
                rw [hidx_s, evalCode_and_eq_true (by simpa using hcode) (ws := []) hgs]
                intro _ hw; simp at hw
        rw [hand_split]
        refine ⟨fun ⟨hWok, hchok⟩ => ⟨hdom_v, ?_⟩, fun ⟨_, hη⟩ => ?_⟩
        · -- Forward: assemble subtree assignment `η` from IH on children
          have hch_ex : ∀ c < t, upStep ord c = t →
              ∃ η_c : ℕ → ℕ,
                I.allows v (ord.getD c (0, 0)).1 dom.2 (η_c (ord.getD c (0, 0)).1) ∧
                (∀ s < N, (∃ r, (upStep ord)^[r] s = c) →
                  ((ord.getD s (0, 0)).1, η_c (ord.getD s (0, 0)).1) ∈ I.domains) ∧
                (∀ s < N, (∃ r, (upStep ord)^[r] s = c) →
                  ∀ idx (hidx : idx < k),
                    I.graph.toSimpleGraph.Adj (ord.getD s (0, 0)).1 (W.getD idx 0) →
                      I.allows (ord.getD s (0, 0)).1 (W.getD idx 0)
                        (η_c (ord.getD s (0, 0)).1) (entries.getD (mOf idx hidx) (0, 0)).2) ∧
                (∀ s₁ < N, ∀ s₂ < N, (∃ r, (upStep ord)^[r] s₁ = c) →
                  (∃ r, (upStep ord)^[r] s₂ = c) →
                  I.graph.toSimpleGraph.Adj (ord.getD s₁ (0, 0)).1 (ord.getD s₂ (0, 0)).1 →
                    I.allows (ord.getD s₁ (0, 0)).1 (ord.getD s₂ (0, 0)).1
                      (η_c (ord.getD s₁ (0, 0)).1) (η_c (ord.getD s₂ (0, 0)).1)) := by
            intro c hct hcup
            have hcN : c < N := lt_trans hct ht
            have hne_c : (ord.getD c (0, 0)).2 ≠ (ord.getD c (0, 0)).1 := by
              intro hfix
              have := hup.1 c hcN hfix
              omega
            have hcs := hup.2.1 c hcN hne_c
            have hpar : (ord.getD c (0, 0)).2 = v := by
              have h1 := hcs.2.2.1; rw [hcup] at h1; exact h1.symm
            have hne_v : (ord.getD c (0, 0)).1 ≠ v := by
              rw [← hpar]; exact hne_c.symm
            obtain ⟨d', hd', _, hall, htr'⟩ := hchok c hct hpar hne_v
            obtain ⟨_, η_c, hηc_eq, hηc_dom, hηc_W, hηc_edge⟩ := (ih c hct hcN d' hd').1 htr'
            exact ⟨η_c, hηc_eq.symm ▸ hall, hηc_dom, hηc_W, hηc_edge⟩
          classical
          choose ηOf hη_par hη_dom hη_W hη_edge using hch_ex
          let η : ℕ → ℕ := fun u =>
            if u = v then dom.2
            else if h : ∃ c, ∃ (_ : c < t) (_ : upStep ord c = t),
                ∃ s < N, (ord.getD s (0, 0)).1 = u ∧ ∃ r, (upStep ord)^[r] s = c then
              ηOf h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose u
            else 0
          have hord_inj : ∀ {s₁ s₂ : ℕ}, s₁ < N → s₂ < N →
              (ord.getD s₁ (0, 0)).1 = (ord.getD s₂ (0, 0)).1 → s₁ = s₂ := by
            intro s₁ s₂ h1 h2 heq
            rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
            have hm : (ord.map Prod.fst)[s₁]'(by simpa using h1) =
                (ord.map Prod.fst)[s₂]'(by simpa using h2) := by simp [heq]
            exact (List.Nodup.getElem_inj_iff hord_spec.1).1 hm
          have hη_sub : ∀ {c s : ℕ} (hct : c < t) (hcup : upStep ord c = t) (hs : s < N)
              (hanc : ∃ r, (upStep ord)^[r] s = c),
              η (ord.getD s (0, 0)).1 = ηOf c hct hcup (ord.getD s (0, 0)).1 := by
            intro c s hct hcup hs ⟨r, hr⟩
            have hst : s < t := lt_of_le_of_lt ((upStep_iter_le hrem_nd hrem_ac s hs r).1 |>
              fun h => hr ▸ h) hct
            have hne_sv : (ord.getD s (0, 0)).1 ≠ v := fun heq =>
              hst.ne (hord_inj hs ht heq)
            have hex : ∃ c', ∃ (_ : c' < t) (_ : upStep ord c' = t),
                ∃ s' < N, (ord.getD s' (0, 0)).1 = (ord.getD s (0, 0)).1 ∧
                  ∃ r', (upStep ord)^[r'] s' = c' := ⟨c, hct, hcup, s, hs, rfl, r, hr⟩
            simp only [η, hne_sv, ↓reduceIte, hex, ↓reduceDIte]
            obtain ⟨s', hs', heq_s, r', hr'⟩ := hex.choose_spec.choose_spec.choose_spec
            have hs_eq : s' = s := hord_inj hs' hs heq_s
            rw [hs_eq] at hr'
            have hrt : (upStep ord)^[r + 1] s = t := by
              rw [Function.iterate_succ_apply', hr, hcup]
            obtain ⟨c₀, _, _, _, huniq⟩ := upStep_unique_child hrem_nd hrem_ac hs hrt hst.ne
            have h1 := huniq c hct hcup ⟨r, hr⟩
            have h2 := huniq hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose
              ⟨r', hr'⟩
            have hceq : hex.choose = c := h2.trans h1.symm
            congr 1
          have hηv_eq : η (ord.getD t (0, 0)).1 = dom.2 := by simp [η, v]
          refine ⟨η, hηv_eq, ?_, ?_, ?_⟩
          · intro s hs ⟨r, hr⟩
            by_cases hst : s = t
            · subst hst; rw [hηv_eq]; exact hdom_mem
            · obtain ⟨c, hct, hcup, hsc, _⟩ := upStep_unique_child hrem_nd hrem_ac hs hr hst
              rw [hη_sub hct hcup hs hsc]
              exact hη_dom c hct hcup s hs hsc
          · intro s hs ⟨r, hr⟩ idx hidx hadj
            by_cases hst : s = t
            · subst hst; rw [hηv_eq]; exact hWok idx hidx hadj
            · obtain ⟨c, hct, hcup, hsc, _⟩ := upStep_unique_child hrem_nd hrem_ac hs hr hst
              rw [hη_sub hct hcup hs hsc]
              exact hη_W c hct hcup s hs hsc idx hidx hadj
          · intro s₁ hs₁ s₂ hs₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hadj
            have hne12 : s₁ ≠ s₂ := fun h => hadj.ne (by rw [h])
            -- WLOG consider `s₁ < s₂` vs `s₂ < s₁`
            rcases lt_or_gt_of_ne hne12 with hlt12 | hlt21
            · have hup12 := (hup.2.2 s₁ s₂ hlt12 hs₂ hadj).2.2
              by_cases hs2t : s₂ = t
              · subst hs2t
                rw [hη_sub hlt12 hup12 hs₁ ⟨0, rfl⟩, hηv_eq]
                rw [BinCSPInstance.allows_symm]
                exact hη_par s₁ hlt12 hup12
              · obtain ⟨c, hct, hcup, ⟨rc, hrc⟩, _⟩ :=
                  upStep_unique_child hrem_nd hrem_ac hs₂ hr₂ hs2t
                have hsc1 : ∃ r, (upStep ord)^[r] s₁ = c :=
                  ⟨rc + 1, by rw [Function.iterate_succ_apply, hup12, hrc]⟩
                rw [hη_sub hct hcup hs₁ hsc1, hη_sub hct hcup hs₂ ⟨rc, hrc⟩]
                exact hη_edge c hct hcup s₁ hs₁ s₂ hs₂ hsc1 ⟨rc, hrc⟩ hadj
            · have hup21 := (hup.2.2 s₂ s₁ hlt21 hs₁ hadj.symm).2.2
              by_cases hs1t : s₁ = t
              · subst hs1t
                rw [hη_sub hlt21 hup21 hs₂ ⟨0, rfl⟩, hηv_eq]
                exact hη_par s₂ hlt21 hup21
              · obtain ⟨c, hct, hcup, ⟨rc, hrc⟩, _⟩ :=
                  upStep_unique_child hrem_nd hrem_ac hs₁ hr₁ hs1t
                have hsc2 : ∃ r, (upStep ord)^[r] s₂ = c :=
                  ⟨rc + 1, by rw [Function.iterate_succ_apply, hup21, hrc]⟩
                rw [hη_sub hct hcup hs₁ ⟨rc, hrc⟩, hη_sub hct hcup hs₂ hsc2]
                exact hη_edge c hct hcup s₁ hs₁ s₂ hs₂ ⟨rc, hrc⟩ hsc2 hadj
        · -- Backward: witness child gates from `η`
          obtain ⟨η, hηv, hη_dom, hη_W, hη_edge⟩ := hη
          refine ⟨fun idx hidx hadj => hηv ▸ hη_W t ht ⟨0, rfl⟩ idx hidx hadj, ?_⟩
          intro s hst hpar hne
          have hsN : s < N := lt_trans hst ht
          have hne_s : (ord.getD s (0, 0)).2 ≠ (ord.getD s (0, 0)).1 := by
            rw [hpar]; exact hne.symm
          have hup_s : upStep ord s = t := by
            have h1 := hup.2.1 s hsN hne_s
            have hget_t : ord.getD t (0, 0) = ord[t] := List.getD_eq_getElem _ _ ht
            have hget_u : ord.getD (upStep ord s) (0, 0) = ord[upStep ord s]'(h1.2.1) :=
              List.getD_eq_getElem _ _ h1.2.1
            have heq : (ord.map Prod.fst)[upStep ord s]'(by simpa using h1.2.1) =
                (ord.map Prod.fst)[t]'(by simpa using ht) := by
              simp only [List.getElem_map, ← hget_u, ← hget_t]
              exact h1.2.2.1.trans hpar
            exact (List.Nodup.getElem_inj_iff hord_spec.1).1 heq
          have hanc_s : ∃ r, (upStep ord)^[r] s = t := ⟨1, by simpa using hup_s⟩
          have hdom_s := hη_dom s hsN hanc_s
          obtain ⟨d', hd', hd'_eq⟩ := List.getElem_of_mem hdom_s
          have hd'_get :
              I.domains.getD d' (0, 0) = ((ord.getD s (0, 0)).1, η (ord.getD s (0, 0)).1) := by
            rw [List.getD_eq_getElem _ _ hd', hd'_eq]
          have hadj_vs : I.graph.toSimpleGraph.Adj v (ord.getD s (0, 0)).1 := by
            have := (hup.2.1 s hsN hne_s).2.2.2
            rw [hup_s] at this
            exact this.symm
          refine ⟨d', hd', by rw [hd'_get], ?_, ?_⟩
          · rw [hd'_get, ← hηv]
            exact hη_edge t ht s hsN ⟨0, rfl⟩ hanc_s hadj_vs
          · refine (ih s hst hsN d' hd').2 ⟨by rw [hd'_get], η, by rw [hd'_get], ?_, ?_, ?_⟩
            · intro u hu ⟨ru, hru⟩
              exact hη_dom u hu ⟨ru + 1, by rw [Function.iterate_succ_apply', hru, hup_s]⟩
            · intro u hu ⟨ru, hru⟩ idx hidx hadj
              exact hη_W u hu ⟨ru + 1, by rw [Function.iterate_succ_apply', hru, hup_s]⟩
                idx hidx hadj
            · intro u₁ hu₁ u₂ hu₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hadj
              exact hη_edge u₁ hu₁ u₂ hu₂
                ⟨r₁ + 1, by rw [Function.iterate_succ_apply', hr₁, hup_s]⟩
                ⟨r₂ + 1, by rw [Function.iterate_succ_apply', hr₂, hup_s]⟩ hadj
      · -- `dom.1 ≠ v`: gate is constant `false` (`.or 0`)
        have hbeq : ((I.domains.getD d (0, 0)).1 == (ord.getD t (0, 0)).1) = false :=
          beq_false_of_ne hdom_v
        rw [ite_eq_right_iff.2 fun h => by rw [hbeq] at h; cases h] at hg_y
        rw [hidx_y, evalCode_or_eq_true (by simpa using hcode) (ws := []) hg_y]
        constructor
        · rintro ⟨_, hw, _⟩; simp at hw
        · rintro ⟨heq, _⟩; exact (hdom_v heq).elim
  -- Now prove both directions of `binCSPToWCircuit_mem_iff`!
  constructor
  · -- Forward: CSP solution `η` → weight-`k` satisfying input `x`
    rintro ⟨η, hηdom, hηcon⟩
    have hIdxEx : ∀ idx < k, ∃ p < M,
        entries.getD p (0, 0) = (idx, η (W.getD idx 0)) := by
      intro idx hidx
      have hmemW : W.getD idx 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hidx]; exact hW_sub _ (List.getElem_mem hidx)
      have hmemE : (idx, η (W.getD idx 0)) ∈ entries := by
        simp only [entries, vcEntries_eq, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter, beq_iff_eq]
        exact ⟨idx, hidx, (W.getD idx 0, η (W.getD idx 0)), ⟨hηdom _ hmemW, rfl⟩, rfl⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.1 hmemE
      exact ⟨p, hp, by rw [List.getD_eq_getElem _ _ hp, hpeq]⟩
    choose pOf hpOf_lt hpOf_eq using hIdxEx
    have hpOf_inj : ∀ i (hi : i < k) j (hj : j < k), pOf i hi = pOf j hj → i = j := by
      intro i hi j hj heq
      have h1 := hpOf_eq i hi
      have h2 := hpOf_eq j hj
      rw [heq] at h1
      exact (Prod.mk.inj (h1.symm.trans h2)).1
    let x : Cslib.BitString M := fun j =>
      decide (∃ idx : Fin k, pOf idx.val idx.isLt = j.val)
    have hwx : Cslib.BitString.weight x = k := by
      unfold Cslib.BitString.weight
      let f : Fin k → Fin M := fun idx => ⟨pOf idx.val idx.isLt, hpOf_lt idx.val idx.isLt⟩
      have hfinj : Function.Injective f := fun i j h =>
        Fin.ext (hpOf_inj i.val i.isLt j.val j.isLt (congrArg Fin.val h))
      have hfilt : (Finset.univ.filter fun j : Fin M => x j = true) = Finset.univ.image f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, x,
          decide_eq_true_eq]
        exact ⟨fun ⟨idx, h⟩ => ⟨idx, Fin.ext h⟩, fun ⟨idx, h⟩ => ⟨idx, congrArg Fin.val h⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨x, hwx, ?_⟩
    rw [heval_out x]
    set tr := evalCode Unbounded.interpretation false (List.ofFn x) gates
    have htr_in : ∀ m (hm : m < M), tr.getD m false = x ⟨m, hm⟩ := fun m hm => by
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hm]),
        List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_ofFn]
    have htr_not : ∀ m (hm : m < M), tr.getD (M + m) false = !(x ⟨m, hm⟩) := fun m hm => by
      have hidx : M + m = (List.ofFn x).length + m := by simp
      rw [hidx, evalCode_not_eq (by simpa using hcode) (hgate_not m hm), htr_in m hm]
    have hpOf_fst : ∀ idx (hidx : idx < k), (entries.getD (pOf idx hidx) (0, 0)).1 = idx :=
      fun idx hidx => by rw [hpOf_eq idx hidx]
    have hpOf_true : ∀ idx (hidx : idx < k), x ⟨pOf idx hidx, hpOf_lt idx hidx⟩ = true :=
      fun idx hidx => decide_eq_true ⟨⟨idx, hidx⟩, rfl⟩
    have hrow_uniq : ∀ p (hp : p < M), x ⟨p, hp⟩ = true →
        p = pOf (entries.getD p (0, 0)).1 (hEntryDom p hp).1 := by
      intro p hp hx
      obtain ⟨⟨idx, hidx⟩, rfl⟩ := of_decide_eq_true hx
      dsimp only
      have hfst : (entries.getD (pOf idx hidx) (0, 0)).1 = idx := by rw [hpOf_eq idx hidx]
      generalize_proofs hlt; revert hlt; rw [hfst]; intro hlt; rfl
    refine ⟨?_, ?_, ?_⟩
    · -- F1
      intro i hi
      have hidx : 2 * M + i = (List.ofFn x).length + (M + i) := by simp; omega
      rw [hidx, evalCode_or_eq_true (by simpa using hcode) (hgate_f1 i hi)]
      refine ⟨pOf i hi, List.mem_filter.2 ⟨List.mem_range.2 (hpOf_lt i hi),
        beq_iff_eq.2 (hpOf_fst i hi)⟩, ?_⟩
      rw [htr_in _ (hpOf_lt i hi)]
      exact hpOf_true i hi
    · -- F2
      intro j hj
      have hidx : 2 * M + k + j = (List.ofFn x).length + (M + k + j) := by simp; omega
      rw [hidx, evalCode_or2_eq_true (by simpa using hcode) (hgate_f2 j hj)]
      have hmem : badPairs[j] ∈ fvsBadPairs I W entries := List.getElem_mem hj
      simp only [fvsBadPairs_eq, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        Bool.and_eq_true, Bool.not_eq_true'] at hmem
      obtain ⟨m₁, hm₁, m₂, ⟨hm₂, hadjB, hnallB⟩, heq⟩ := hmem
      have h1 : badPairs[j].1 = m₁ := by rw [← heq]
      have h2 : badPairs[j].2 = m₂ := by rw [← heq]
      rw [h1, h2, htr_not m₁ hm₁, htr_not m₂ hm₂]
      by_contra hboth
      push Not at hboth
      have hx1 : x ⟨m₁, hm₁⟩ = true := by
        cases h : x ⟨m₁, hm₁⟩ with | true => rfl | false => exact (hboth.1 (by simp [h])).elim
      have hx2 : x ⟨m₂, hm₂⟩ = true := by
        cases h : x ⟨m₂, hm₂⟩ with | true => rfl | false => exact (hboth.2 (by simp [h])).elim
      have hm1_eq := hrow_uniq m₁ hm₁ hx1
      have hm2_eq := hrow_uniq m₂ hm₂ hx2
      set i₁ := (entries.getD m₁ (0, 0)).1
      set i₂ := (entries.getD m₂ (0, 0)).1
      have hi₁ : i₁ < k := (hEntryDom m₁ hm₁).1
      have hi₂ : i₂ < k := (hEntryDom m₂ hm₂).1
      have hw1V : W.getD i₁ 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hi₁]; exact hW_sub _ (List.getElem_mem hi₁)
      have hw2V : W.getD i₂ 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hi₂]; exact hW_sub _ (List.getElem_mem hi₂)
      have hadj := (isAdjB_eq_true_iff I.graph _ _).1 hadjB
      have hall := hηcon _ hw1V _ hw2V hadj
      have hc1 : (entries.getD m₁ (0, 0)).2 = η (W.getD i₁ 0) := by
        rw [hm1_eq, hpOf_eq i₁ hi₁]
      have hc2 : (entries.getD m₂ (0, 0)).2 = η (W.getD i₂ 0) := by
        rw [hm2_eq, hpOf_eq i₂ hi₂]
      have hallB : allowsB I (W.getD i₁ 0) (W.getD i₂ 0)
          (entries.getD m₁ (0, 0)).2 (entries.getD m₂ (0, 0)).2 = true := by
        rw [hc1, hc2]; exact (allowsB_eq_true_iff I _ _ _ _).2 hall
      exact Bool.noConfusion (hnallB.symm.trans hallB)
    · -- Roots
      intro t ht
      have hidx : base4 + t = (List.ofFn x).length + (M + k + B + N * D * (N + 1) + t) := by
        simp only [List.length_ofFn, base4, base3]; omega
      have hgr := hgate_root t ht
      dsimp only at hgr
      by_cases hrt : ((ord.getD t (0, 0)).1 == (ord.getD t (0, 0)).2) = true
      · rw [ite_eq_left_iff.2 fun h => (h hrt).elim] at hgr
        rw [hidx, evalCode_or_eq_true (by simpa using hcode) hgr]
        have hv_rem : (ord.getD t (0, 0)).1 ∈ rem := by
          rw [List.getD_eq_getElem _ _ ht]
          exact (hord_spec.2.1 _).1 (List.mem_map.2 ⟨ord[t], List.getElem_mem ht, rfl⟩)
        have hv_dom := hηdom _ ((hrem_iff _).1 hv_rem).1
        obtain ⟨d, hd, hd_eq⟩ := List.getElem_of_mem hv_dom
        have hd_get :
            I.domains.getD d (0, 0) = ((ord.getD t (0, 0)).1, η (ord.getD t (0, 0)).1) := by
          rw [List.getD_eq_getElem _ _ hd, hd_eq]
        refine ⟨fvsYWire base3 N D t d, List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩, ?_⟩
        refine (hdp_iff x pOf hpOf_lt hpOf_fst hpOf_true hrow_uniq t ht d hd).2
          ⟨by rw [hd_get], η, by rw [hd_get], ?_, ?_, ?_⟩
        · intro s hs _
          have hs_rem : (ord.getD s (0, 0)).1 ∈ rem := by
            rw [List.getD_eq_getElem _ _ hs]
            exact (hord_spec.2.1 _).1 (List.mem_map.2 ⟨ord[s], List.getElem_mem hs, rfl⟩)
          exact hηdom _ ((hrem_iff _).1 hs_rem).1
        · intro s hs _ idx hidx hadj
          have hs_rem : (ord.getD s (0, 0)).1 ∈ rem := by
            rw [List.getD_eq_getElem _ _ hs]
            exact (hord_spec.2.1 _).1 (List.mem_map.2 ⟨ord[s], List.getElem_mem hs, rfl⟩)
          have hwV : W.getD idx 0 ∈ I.graph.vertices := by
            rw [List.getD_eq_getElem _ _ hidx]; exact hW_sub _ (List.getElem_mem hidx)
          rw [hpOf_eq idx hidx]
          exact hηcon _ ((hrem_iff _).1 hs_rem).1 _ hwV hadj
        · intro s₁ hs₁ s₂ hs₂ _ _ hadj
          have h1_rem : (ord.getD s₁ (0, 0)).1 ∈ rem := by
            rw [List.getD_eq_getElem _ _ hs₁]
            exact (hord_spec.2.1 _).1 (List.mem_map.2 ⟨ord[s₁], List.getElem_mem hs₁, rfl⟩)
          have h2_rem : (ord.getD s₂ (0, 0)).1 ∈ rem := by
            rw [List.getD_eq_getElem _ _ hs₂]
            exact (hord_spec.2.1 _).1 (List.mem_map.2 ⟨ord[s₂], List.getElem_mem hs₂, rfl⟩)
          exact hηcon _ ((hrem_iff _).1 h1_rem).1 _ ((hrem_iff _).1 h2_rem).1 hadj
      · rw [ite_eq_right_iff.2 fun h => (hrt h).elim] at hgr
        rw [hidx, evalCode_and_eq_true (by simpa using hcode) (ws := []) hgr]
        intro _ hw; simp at hw
  · -- Backward: weight-`k` satisfying input `x` → CSP solution `η`
    rintro ⟨x0, hwx, hev⟩
    let x : Cslib.BitString M := x0
    change (fvsToCircuitAux I W ord entries).2.eval Unbounded.interpretation x 0 = true at hev
    rw [heval_out x] at hev
    obtain ⟨hF1, hF2, hRoots⟩ := hev
    set tr := evalCode Unbounded.interpretation false (List.ofFn x) gates
    have htr_in : ∀ m (hm : m < M), tr.getD m false = x ⟨m, hm⟩ := fun m hm => by
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hm]),
        List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_ofFn]
    have htr_not : ∀ m (hm : m < M), tr.getD (M + m) false = !(x ⟨m, hm⟩) := fun m hm => by
      have hidx : M + m = (List.ofFn x).length + m := by simp
      rw [hidx, evalCode_not_eq (by simpa using hcode) (hgate_not m hm), htr_in m hm]
    -- Extract unique chosen entry `mOf idx` per row `idx < k` from F1 + weight `k`
    have hrow_ex : ∀ idx < k, ∃ p, ∃ hp : p < M,
        (entries.getD p (0, 0)).1 = idx ∧ x ⟨p, hp⟩ = true := by
      intro idx hidx
      have h1 := hF1 idx hidx
      have hpos : 2 * M + idx = (List.ofFn x).length + (M + idx) := by simp; omega
      rw [hpos, evalCode_or_eq_true (by simpa using hcode) (hgate_f1 idx hidx)] at h1
      obtain ⟨p, hp_mem, hp_tr⟩ := h1
      simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hp_mem
      rw [htr_in p hp_mem.1] at hp_tr
      exact ⟨p, hp_mem.1, hp_mem.2, hp_tr⟩
    classical
    let T : Finset (Fin M) := Finset.univ.filter fun p : Fin M => x p = true
    have hTcard : T.card = k := by
      change Cslib.BitString.weight x = k at hwx
      rw [← hwx]; unfold Cslib.BitString.weight; congr 1
    let rowOf : Fin M → Fin k := fun p =>
      ⟨(entries.getD p.val (0, 0)).1, (hEntryDom p.val p.isLt).1⟩
    have hsurj : T.image rowOf = Finset.univ := by
      ext idx
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨p, hp, hfst, hxp⟩ := hrow_ex idx.val idx.isLt
      exact ⟨⟨p, hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ (⟨p, hp⟩ : Fin M), hxp⟩, Fin.ext hfst⟩
    have hinj : Set.InjOn rowOf T := by
      have hcard_eq : (T.image rowOf).card = T.card := by
        rw [hsurj, Finset.card_univ, Fintype.card_fin, hTcard]
      exact Finset.injOn_of_card_image_eq hcard_eq
    choose mOf hmOf_lt hmOf_fst hmOf_true using hrow_ex
    have hrow_uniq : ∀ p (hp : p < M), x ⟨p, hp⟩ = true →
        p = mOf (entries.getD p (0, 0)).1 (hEntryDom p hp).1 := by
      intro p hp hxp
      set idx := (entries.getD p (0, 0)).1
      have hidx := (hEntryDom p hp).1
      have heq := hinj (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨p, hp⟩ : Fin M), hxp⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨mOf idx hidx, hmOf_lt idx hidx⟩ : Fin M),
          hmOf_true idx hidx⟩)
        (Fin.ext (hmOf_fst idx hidx).symm)
      exact congrArg Fin.val heq
    let valW : (idx : ℕ) → idx < k → ℕ := fun idx hidx =>
      (entries.getD (mOf idx hidx) (0, 0)).2
    have hvalW_dom : ∀ idx (hidx : idx < k), (W.getD idx 0, valW idx hidx) ∈ I.domains := by
      intro idx hidx
      have hd := (hEntryDom (mOf idx hidx) (hmOf_lt idx hidx)).2
      rwa [hmOf_fst idx hidx] at hd
    -- Extract subtree assignment `ηRoot r` for each root `r < N`
    have hroot_ex : ∀ r < N, (ord.getD r (0, 0)).2 = (ord.getD r (0, 0)).1 →
        ∃ η_r : ℕ → ℕ,
          (∀ s < N, (∃ t, (upStep ord)^[t] s = r) →
            ((ord.getD s (0, 0)).1, η_r (ord.getD s (0, 0)).1) ∈ I.domains) ∧
          (∀ s < N, (∃ t, (upStep ord)^[t] s = r) →
            ∀ idx (hidx : idx < k),
              I.graph.toSimpleGraph.Adj (ord.getD s (0, 0)).1 (W.getD idx 0) →
                I.allows (ord.getD s (0, 0)).1 (W.getD idx 0)
                  (η_r (ord.getD s (0, 0)).1) (valW idx hidx)) ∧
          (∀ s₁ < N, ∀ s₂ < N, (∃ t, (upStep ord)^[t] s₁ = r) →
            (∃ t, (upStep ord)^[t] s₂ = r) →
            I.graph.toSimpleGraph.Adj (ord.getD s₁ (0, 0)).1 (ord.getD s₂ (0, 0)).1 →
              I.allows (ord.getD s₁ (0, 0)).1 (ord.getD s₂ (0, 0)).1
                (η_r (ord.getD s₁ (0, 0)).1) (η_r (ord.getD s₂ (0, 0)).1)) := by
      intro r hr hfix
      have h1 := hRoots r hr
      have hpos : base4 + r = (List.ofFn x).length + (M + k + B + N * D * (N + 1) + r) := by
        simp only [List.length_ofFn, base4, base3]; omega
      have hgr := hgate_root r hr
      dsimp only at hgr
      rw [ite_eq_left_iff.2 fun h => (h (beq_iff_eq.2 hfix.symm)).elim] at hgr
      rw [hpos, evalCode_or_eq_true (by simpa using hcode) hgr] at h1
      obtain ⟨_, hw, htr_y⟩ := h1
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨d, hd, rfl⟩ := hw
      obtain ⟨_, η_r, _, h1', h2', h3'⟩ :=
        (hdp_iff x mOf hmOf_lt hmOf_fst hmOf_true hrow_uniq r hr d hd).1 htr_y
      exact ⟨η_r, h1', h2', h3'⟩
    choose ηRoot hηRoot_dom hηRoot_W hηRoot_edge using hroot_ex
    -- Each `s < N` reaches a unique root `rootIdx s`
    choose rootIdx hrootIdx_lt hrootIdx_fix hrootIdx_reach using upStep_reaches_root hrem_nd hrem_ac
    have hrootIdx_eq_of_step : ∀ {s : ℕ} (hs : s < N) (hup_lt : upStep ord s < N),
        rootIdx s hs = rootIdx (upStep ord s) hup_lt := by
      intro s hs hup_lt
      obtain ⟨k₁, hk₁⟩ := hrootIdx_reach s hs
      obtain ⟨k₂, hk₂⟩ := hrootIdx_reach (upStep ord s) hup_lt
      set hmax := max k₁ (k₂ + 1)
      have h1 : (upStep ord)^[hmax] s = rootIdx s hs := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ (k₂ + 1))
        dsimp only [hmax]
        rw [ht, Nat.add_comm, Function.iterate_add_apply, hk₁]
        exact upStep_fixed_iter hrem_nd hrem_ac (hrootIdx_lt s hs) (hrootIdx_fix s hs) t
      have h2 : (upStep ord)^[hmax] s = rootIdx (upStep ord s) hup_lt := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ (k₂ + 1))
        dsimp only [hmax]
        rw [ht, Nat.add_comm, Function.iterate_add_apply, Function.iterate_succ_apply, hk₂]
        exact upStep_fixed_iter hrem_nd hrem_ac (hrootIdx_lt _ hup_lt) (hrootIdx_fix _ hup_lt) t
      exact h1.symm.trans h2
    -- Assemble global CSP assignment `η`
    let idxOfRem : (u : ℕ) → u ∈ rem → ℕ := fun u _ => (ord.map Prod.fst).idxOf u
    have hidxOfRem_lt : ∀ u (hu : u ∈ rem), idxOfRem u hu < N := fun u hu => by
      have hmem : u ∈ ord.map Prod.fst := (hord_spec.2.1 u).2 hu
      have := List.idxOf_lt_length_iff.2 hmem
      simpa [idxOfRem, N] using this
    have hidxOfRem_get : ∀ u (hu : u ∈ rem),
        (ord.getD (idxOfRem u hu) (0, 0)).1 = u := fun u hu => by
      have hlt := hidxOfRem_lt u hu
      rw [List.getD_eq_getElem _ _ hlt]
      have hmem : u ∈ ord.map Prod.fst := (hord_spec.2.1 u).2 hu
      have hget : (ord.map Prod.fst)[idxOfRem u hu]'(by simpa [idxOfRem, N] using hlt) = u :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
      simpa [List.getElem_map] using hget
    let η : ℕ → ℕ := fun u =>
      if hW : u ∈ W then
        valW (W.idxOf u) (List.idxOf_lt_length_iff.2 hW)
      else if hu : u ∈ rem then
        let s := idxOfRem u hu
        let hs := hidxOfRem_lt u hu
        ηRoot (rootIdx s hs) (hrootIdx_lt s hs) (hrootIdx_fix s hs) u
      else 0
    have hη_W : ∀ idx (hidx : idx < k), η (W.getD idx 0) = valW idx hidx := by
      intro idx hidx
      rw [List.getD_eq_getElem _ _ hidx]
      have hmem : W[idx]'hidx ∈ W := List.getElem_mem hidx
      simp only [η, hmem, ↓reduceDIte]
      have hidxEq : W.idxOf W[idx] = idx := List.Nodup.idxOf_getElem hW_nd idx hidx
      congr 1
    have hη_rem : ∀ u (hu : u ∈ rem),
        η u = ηRoot (rootIdx (idxOfRem u hu) (hidxOfRem_lt u hu))
          (hrootIdx_lt _ _) (hrootIdx_fix _ _) u := by
      intro u hu
      have hnotW : u ∉ W := ((hrem_iff u).1 hu).2
      simp only [η, hnotW, hu, ↓reduceDIte]
    refine ⟨η, ?_, ?_⟩
    · -- Domain condition
      intro u huV
      by_cases huW : u ∈ W
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 huW
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1]
        have h2 := hvalW_dom idx hidx
        rwa [List.getD_eq_getElem _ _ hidx] at h2
      · have huR : u ∈ rem := (hrem_iff u).2 ⟨huV, huW⟩
        rw [hη_rem u huR]
        have hdom := hηRoot_dom (rootIdx (idxOfRem u huR) (hidxOfRem_lt u huR))
          (hrootIdx_lt _ _) (hrootIdx_fix _ _) (idxOfRem u huR) (hidxOfRem_lt u huR)
          (hrootIdx_reach _ _)
        rwa [hidxOfRem_get u huR] at hdom
    · -- Constraint condition
      intro u huV v hvV huv
      by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
      · -- Both in `W`: from F2
        obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.1 huW
        obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.1 hvW
        have h1 := hη_W idx₁ hidx₁
        have h2 := hη_W idx₂ hidx₂
        rw [List.getD_eq_getElem _ _ hidx₁] at h1
        rw [List.getD_eq_getElem _ _ hidx₂] at h2
        rw [h1, h2]
        by_contra hnall
        have hadjB : isAdjB I.graph (W.getD idx₁ 0) (W.getD idx₂ 0) = true := by
          rw [List.getD_eq_getElem _ _ hidx₁, List.getD_eq_getElem _ _ hidx₂]
          exact (isAdjB_eq_true_iff I.graph _ _).2 huv
        have hnallB : allowsB I (W.getD idx₁ 0) (W.getD idx₂ 0)
            (valW idx₁ hidx₁) (valW idx₂ hidx₂) = false :=
          Bool.eq_false_iff.2 fun h => hnall (by
            have := (allowsB_eq_true_iff I _ _ _ _).1 h
            rwa [List.getD_eq_getElem _ _ hidx₁, List.getD_eq_getElem _ _ hidx₂] at this)
        have hmem_bp : (mOf idx₁ hidx₁, mOf idx₂ hidx₂) ∈ badPairs := by
          simp only [badPairs, fvsBadPairs_eq, List.mem_flatMap, List.mem_range, List.mem_map,
            List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨mOf idx₁ hidx₁, hmOf_lt idx₁ hidx₁, mOf idx₂ hidx₂,
            ⟨hmOf_lt idx₂ hidx₂, ?_, ?_⟩, rfl⟩
          · rw [hmOf_fst idx₁ hidx₁, hmOf_fst idx₂ hidx₂]; exact hadjB
          · rw [hmOf_fst idx₁ hidx₁, hmOf_fst idx₂ hidx₂]; exact hnallB
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_bp
        have hf2 := hF2 j hj
        have hpos : 2 * M + k + j = (List.ofFn x).length + (M + k + j) := by simp; omega
        rw [hpos, evalCode_or2_eq_true (by simpa using hcode) (hgate_f2 j hj), hj_eq] at hf2
        dsimp only at hf2
        rw [htr_not _ (hmOf_lt idx₁ hidx₁), htr_not _ (hmOf_lt idx₂ hidx₂),
          hmOf_true idx₁ hidx₁, hmOf_true idx₂ hidx₂] at hf2
        simp at hf2
      · -- `u ∈ W`, `v ∈ rem`
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 huW
        have hvR : v ∈ rem := (hrem_iff v).2 ⟨hvV, hvW⟩
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1, hη_rem v hvR, BinCSPInstance.allows_symm]
        have h3 := hηRoot_W (rootIdx (idxOfRem v hvR) (hidxOfRem_lt v hvR))
          (hrootIdx_lt _ _) (hrootIdx_fix _ _) (idxOfRem v hvR) (hidxOfRem_lt v hvR)
          (hrootIdx_reach _ _) idx hidx (by
            rw [hidxOfRem_get v hvR, List.getD_eq_getElem _ _ hidx]; exact huv.symm)
        rwa [hidxOfRem_get v hvR, List.getD_eq_getElem _ _ hidx] at h3
      · -- `u ∈ rem`, `v ∈ W`
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hvW
        have huR : u ∈ rem := (hrem_iff u).2 ⟨huV, huW⟩
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1, hη_rem u huR]
        have h3 := hηRoot_W (rootIdx (idxOfRem u huR) (hidxOfRem_lt u huR))
          (hrootIdx_lt _ _) (hrootIdx_fix _ _) (idxOfRem u huR) (hidxOfRem_lt u huR)
          (hrootIdx_reach _ _) idx hidx (by
            rw [hidxOfRem_get u huR, List.getD_eq_getElem _ _ hidx]; exact huv)
        rwa [hidxOfRem_get u huR, List.getD_eq_getElem _ _ hidx] at h3
      · -- Both in `rem`: adjacent in forest, so one is `upStep` of the other (same root!)
        have huR : u ∈ rem := (hrem_iff u).2 ⟨huV, huW⟩
        have hvR : v ∈ rem := (hrem_iff v).2 ⟨hvV, hvW⟩
        rw [hη_rem u huR, hη_rem v hvR]
        set su := idxOfRem u huR
        set sv := idxOfRem v hvR
        have hsu : su < N := hidxOfRem_lt u huR
        have hsv : sv < N := hidxOfRem_lt v hvR
        have hne : su ≠ sv := fun h => huv.ne (by
          rw [← hidxOfRem_get u huR, ← hidxOfRem_get v hvR]
          exact congrArg (fun i => (ord.getD i (0, 0)).1) h)
        have hadj_s : I.graph.toSimpleGraph.Adj (ord.getD su (0, 0)).1 (ord.getD sv (0, 0)).1 := by
          rw [hidxOfRem_get u huR, hidxOfRem_get v hvR]; exact huv
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hup_eq : upStep ord su = sv := (hup.2.2 su sv hlt hsv hadj_s).2.2
          have hreq : rootIdx su hsu = rootIdx sv hsv := by
            have := hrootIdx_eq_of_step hsu (hup_eq ▸ hsv)
            convert this using 1
            congr 1
            exact hup_eq.symm
          have hedge := hηRoot_edge (rootIdx su hsu) (hrootIdx_lt su hsu) (hrootIdx_fix su hsu)
            su hsu sv hsv (hrootIdx_reach su hsu) (hreq ▸ hrootIdx_reach sv hsv) hadj_s
          rw [hidxOfRem_get u huR, hidxOfRem_get v hvR] at hedge
          convert hedge using 2
          exact hreq.symm
        · have hup_eq : upStep ord sv = su := (hup.2.2 sv su hgt hsu hadj_s.symm).2.2
          have hreq : rootIdx sv hsv = rootIdx su hsu := by
            have := hrootIdx_eq_of_step hsv (hup_eq ▸ hsu)
            convert this using 1
            congr 1
            exact hup_eq.symm
          have hedge := hηRoot_edge (rootIdx su hsu) (hrootIdx_lt su hsu) (hrootIdx_fix su hsu)
            su hsu sv hsv (hrootIdx_reach su hsu) (hreq.symm ▸ hrootIdx_reach sv hsv) hadj_s
          rw [hidxOfRem_get u huR, hidxOfRem_get v hvR] at hedge
          convert hedge using 2

public theorem binCSPToWCircuit_mem_iff (I : BinCSPInstance) :
    I ∈ BinCSP ↔ binCSPToWCircuit I ∈ WeightedCircuitSAT := by
  have hspecW := approxFVS_spec I.graph
  have hrem_nd : (fvsRem I.graph (approxFVS I.graph)).Nodup :=
    (Graph.nodup_distinctVertices I.graph).filter _
  have hrem_iff : ∀ v, v ∈ fvsRem I.graph (approxFVS I.graph) ↔
      v ∈ I.graph.vertices ∧ v ∉ approxFVS I.graph := by
    intro v
    simp only [fvsRem_eq, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.any_eq_true]
    constructor
    · rintro ⟨hv, hnot⟩
      exact ⟨hv, fun hvW => hnot ⟨v, hvW, beq_self_eq_true v⟩⟩
    · rintro ⟨hv, hvW⟩
      refine ⟨hv, ?_⟩
      rintro ⟨w, hwW, heq⟩
      exact hvW ((beq_iff_eq.1 heq) ▸ hwW)
  have hrem_ac : (I.graph.toSimpleGraph.induce
      {v | v ∈ fvsRem I.graph (approxFVS I.graph)}).IsAcyclic := by
    let e : (I.graph.toSimpleGraph.induce {v | v ∈ fvsRem I.graph (approxFVS I.graph)}) ≃g
        (I.graph.toSimpleGraph.induce
          {v | v ∈ I.graph.distinctVertices ∧ v ∉ approxFVS I.graph}) :=
      { toFun := fun z => ⟨z.1, Graph.mem_distinctVertices.2 ((hrem_iff z.1).1 z.2).1,
          ((hrem_iff z.1).1 z.2).2⟩
        invFun := fun z => ⟨z.1, (hrem_iff z.1).2
          ⟨Graph.mem_distinctVertices.1 z.2.1, z.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    intro x w hw
    exact hspecW.2.2.1 (w.map e.toHom) (hw.map e.injective)
  exact binCSPToWCircuit_mem_iff_aux I (approxFVS I.graph) (fvsRem I.graph (approxFVS I.graph))
    hspecW.1 hspecW.2.1 hrem_nd hrem_iff hrem_ac

end FVSMemCorrectness

end Papers.arxiv_2208_12543
