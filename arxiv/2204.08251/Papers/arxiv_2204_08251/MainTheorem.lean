module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.ThresholdExtremal

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Global Extremality of the Colex Graph and Bounded-Degree Extremals

This module proves that among all finite graphs of size `m`, the colex graph `\C(m)` maximizes the
degree-entropy sum `h(G)` and (for `m > 0`) uniquely minimizes the first degree-based Shannon
entropy `I(G)` up to isolated vertices, and establishes the bounded-maximum-degree corollary in the
regime `m ≤ \binom{r + 1}{2}`.

## Main declarations

* `Papers.arxiv_2204_08251.degreeEntropySum_le_colexGraph`,
  `Papers.arxiv_2204_08251.degreeEntropy_colexGraph_le`: global maximization of
  `degreeEntropySum` and minimization of `degreeEntropy` by `colexGraph m`.
* `Papers.arxiv_2204_08251.degreeEntropySum_eq_colexGraph_iff`,
  `Papers.arxiv_2204_08251.degreeEntropy_eq_colexGraph_iff`,
  `Papers.arxiv_2204_08251.degreeEntropySum_eq_colexGraph_iff_of_pos_degree`,
  `Papers.arxiv_2204_08251.degreeEntropy_eq_colexGraph_iff_of_pos_degree`: uniqueness of
  `colexGraph m` up to isolated vertices (and up to isomorphism when isolated-free).
* `Papers.arxiv_2204_08251.colexGraph_maxDegree_le`,
  `Papers.arxiv_2204_08251.degreeEntropySum_le_colexGraph_of_maxDegree_le`,
  `Papers.arxiv_2204_08251.degreeEntropy_colexGraph_le_of_maxDegree_le`,
  `Papers.arxiv_2204_08251.degreeEntropy_eq_colexGraph_iff_of_maxDegree_le`: maximum-degree bound
  `Δ(\C(m)) ≤ r` and bounded-degree optimality when `m ≤ \binom{r + 1}{2}`.

## Source correspondence

* Section 1 & Section 3 (`arXiv:2204.08251`): Theorem 2 and its proof via
  Lemma 8, Remark 10, Lemma 11, and Theorem 12.
* Section 5 (`arXiv:2204.08251`, concluding remarks): extremality of `\C(m)` under maximum degree
  `Δ(G) ≤ r` when `m ≤ \binom{r + 1}{2}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

section GlobalColexExtremal

private lemma two_le_colexCliqueOrder_of_pos {m : ℕ} (hm : 0 < m) :
    2 ≤ colexCliqueOrder m := by
  by_contra hlt
  have hk1 := one_le_colexCliqueOrder m
  have h1 : colexCliqueOrder m = 1 := by omega
  have hlt_ch := lt_choose_two_colexCliqueOrder_succ m
  rw [h1] at hlt_ch
  have hch : (1 + 1).choose 2 = 1 := rfl
  omega

private lemma degreeEntropySum_adaptedColex_chain_le (m : ℕ) :
    ∀ k c : ℕ, 2 ≤ k → k ≤ c → c.choose 2 ≤ m →
      degreeEntropySum (adaptedColex m k) ≤ degreeEntropySum (adaptedColex m c) ∧
        (degreeEntropySum (adaptedColex m k) = degreeEntropySum (adaptedColex m c) → k = c)
  | k, c, hk, hkc, hcm => by
    rcases eq_or_lt_of_le hkc with rfl | hlt
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · have hc3 : 3 ≤ c := by omega
      have hpred_le : (c - 1).choose 2 ≤ m := (Nat.choose_le_choose 2 (by omega)).trans hcm
      obtain ⟨ih_le, _⟩ := degreeEntropySum_adaptedColex_chain_le m k (c - 1) hk (by omega) hpred_le
      have hlt_c := degreeEntropySum_adaptedColex_lt hc3 hcm
      exact ⟨ih_le.trans hlt_c.le, fun heq ↦ False.elim (by linarith)⟩
termination_by _ c => c

private lemma lift_graph_to_fin {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : ℕ) (hNV : Fintype.card V ≤ N) :
    ∃ (G' : SimpleGraph (Fin N)) (_ : DecidableRel G'.Adj),
      #G'.edgeFinset = #G.edgeFinset ∧
      degreeEntropySum G' = degreeEntropySum G ∧
      Nonempty (nonIsolatedSubgraph G' ≃g nonIsolatedSubgraph G) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V ↪ Fin N := e.toEmbedding.trans (Fin.castLEEmb hNV)
  let invOpt : Fin N → Option V := fun i ↦
    if hi : i.1 < Fintype.card V then some (e.symm ⟨i.1, hi⟩) else none
  have hinv_f : ∀ u : V, invOpt (f u) = some u := fun u ↦ by
    have hlt : (f u).1 < Fintype.card V := (e u).isLt
    simp only [invOpt, dite_eq_left hlt]
    congr 1; apply e.symm_apply_eq.mpr; ext; rfl
  have hf_inv : ∀ (i : Fin N) (u : V), invOpt i = some u → f u = i := fun i u hi ↦ by
    dsimp only [invOpt] at hi
    by_cases hlt : i.1 < Fintype.card V
    · rw [dite_eq_left hlt] at hi
      have heq := Option.some.inj hi
      ext; change (e u).1 = i.1; rw [← heq, e.apply_symm_apply]
    · rw [dite_eq_right hlt] at hi; cases hi
  let G' : SimpleGraph (Fin N) :=
    { Adj := fun i j ↦ match invOpt i, invOpt j with
        | some u, some v => G.Adj u v
        | _, _ => False
      symm := ⟨fun i j h ↦ by
        cases h1 : invOpt i <;> cases h2 : invOpt j <;> simp only [h1, h2] at h ⊢
        exact h.symm⟩
      loopless := ⟨fun i h ↦ by
        cases h1 : invOpt i <;> simp only [h1] at h
        exact G.loopless.irrefl _ h⟩ }
  have hadj_iff : ∀ u v : V, G'.Adj (f u) (f v) ↔ G.Adj u v := fun u v ↦ by
    change (match invOpt (f u), invOpt (f v) with | some x, some y => G.Adj x y | _, _ => False) ↔
      G.Adj u v
    rw [hinv_f u, hinv_f v]
  have hdeg_f : ∀ u : V, G'.degree (f u) = G.degree u := fun u ↦ by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun w hw ↦ (invOpt w).getD u)
      (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · have hadj : G'.Adj (f u) w := (G'.mem_neighborFinset (f u) w).mp hw
      change match invOpt (f u), invOpt w with | some x, some y => G.Adj x y | _, _ => False at hadj
      rw [hinv_f u] at hadj
      cases hw_eq : invOpt w with
      | none => rw [hw_eq] at hadj; exact False.elim hadj
      | some v =>
        rw [hw_eq] at hadj
        simpa [hw_eq] using (G.mem_neighborFinset u v).mpr hadj
    · have hadj1 : G'.Adj (f u) w₁ := (G'.mem_neighborFinset (f u) w₁).mp hw₁
      have hadj2 : G'.Adj (f u) w₂ := (G'.mem_neighborFinset (f u) w₂).mp hw₂
      change match invOpt (f u), invOpt w₁ with
        | some x, some y => G.Adj x y | _, _ => False at hadj1
      change match invOpt (f u), invOpt w₂ with
        | some x, some y => G.Adj x y | _, _ => False at hadj2
      rw [hinv_f u] at hadj1 hadj2
      cases h1 : invOpt w₁ <;> cases h2 : invOpt w₂ <;> rw [h1] at hadj1 <;> rw [h2] at hadj2
      · exact False.elim hadj1
      · exact False.elim hadj1
      · exact False.elim hadj2
      · rename_i v₁ v₂
        simp only [h1, h2, Option.getD_some] at heq
        rw [← hf_inv w₁ v₁ h1, ← hf_inv w₂ v₂ h2, heq]
    · exact ⟨f w, (G'.mem_neighborFinset (f u) (f w)).mpr
        ((hadj_iff u w).mpr ((G.mem_neighborFinset u w).mp hw)), by simp [hinv_f w]⟩
  have hinv_of_deg_pos : ∀ i : Fin N, 0 < G'.degree i → ∃ u : V, invOpt i = some u := fun i hi ↦ by
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_pos] at hi
    obtain ⟨j, hj⟩ := hi
    have hadj : G'.Adj i j := (G'.mem_neighborFinset i j).mp hj
    change match invOpt i, invOpt j with | some x, some y => G.Adj x y | _, _ => False at hadj
    cases hi_eq : invOpt i with
    | none => rw [hi_eq] at hadj; exact False.elim hadj
    | some u => exact ⟨u, rfl⟩
  let iso : nonIsolatedSubgraph G ≃g nonIsolatedSubgraph G' :=
    { toEquiv :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨f u, by rw [hdeg_f]; exact hu⟩
          invFun := fun ⟨i, hi⟩ ↦ by
            have hex := hinv_of_deg_pos i hi
            exact ⟨Classical.choose hex, by
              rw [← hdeg_f, hf_inv i _ (Classical.choose_spec hex)]; exact hi⟩
          left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by
            dsimp only
            have hsp := (hinv_f u).symm.trans
              (Classical.choose_spec (hinv_of_deg_pos (f u) (by rw [hdeg_f]; exact ‹_›)))
            exact Option.some.inj hsp.symm)
          right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (by
            dsimp only
            exact hf_inv i _ (Classical.choose_spec (hinv_of_deg_pos i hi))) }
      map_rel_iff' {u₁ u₂} := by simp [hadj_iff] }
  have hedge : #G'.edgeFinset = #G.edgeFinset := by
    rw [← card_edgeFinset_nonIsolatedSubgraph G', ← card_edgeFinset_nonIsolatedSubgraph G]
    exact card_edgeFinset_congr_iso iso.symm
  have hent : degreeEntropySum G' = degreeEntropySum G := by
    rw [← degreeEntropySum_nonIsolatedSubgraph G', ← degreeEntropySum_nonIsolatedSubgraph G]
    exact degreeEntropySum_congr_iso iso.symm
  exact ⟨G', Classical.decRel G'.Adj, hedge, hent, ⟨iso.symm⟩⟩

private lemma max_threshold_of_fin_edges (N m : ℕ)
    (hex : ∃ (G₀ : SimpleGraph (Fin N)) (_ : DecidableRel G₀.Adj), #G₀.edgeFinset = m) :
    ∃ (H : SimpleGraph (Fin N)) (_ : DecidableRel H.Adj),
      #H.edgeFinset = m ∧ H.IsThresholdGraph ∧
      (∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        #G.edgeFinset = m → degreeEntropySum G ≤ degreeEntropySum H) := by
  classical
  let S : Finset (SimpleGraph (Fin N)) := Finset.univ.filter fun G ↦ #G.edgeFinset = m
  have hSne : S.Nonempty := by
    rcases hex with ⟨G₀, hdec, hG₀⟩
    exact ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hG₀⟩⟩
  obtain ⟨H, hH_mem, hH_max⟩ := S.exists_max_image (fun G ↦ degreeEntropySum G) hSne
  have hH_edges : #H.edgeFinset = m := (Finset.mem_filter.mp hH_mem).2
  have hH_all : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], #G.edgeFinset = m →
      degreeEntropySum G ≤ degreeEntropySum H := fun G _ hG ↦ by
    convert hH_max G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hG⟩)
  have hH_thresh : H.IsThresholdGraph :=
    isThresholdGraph_of_maximizes_degreeEntropySum H fun G' _ hG' ↦
      hH_all G' (hG'.trans hH_edges)
  exact ⟨H, Classical.decRel H.Adj, hH_edges, hH_thresh, hH_all⟩

private lemma cliqueNum_ge_two_and_le_colex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m c : ℕ} (hm : 0 < m) (hm_lt : m < (c + 1).choose 2)
    (hG_edges : #G.edgeFinset = m) :
    2 ≤ G.cliqueNum ∧ G.cliqueNum ≤ c := by
  classical
  have hge2 : 2 ≤ G.cliqueNum := by
    by_contra hlt2
    have hle1 : G.cliqueNum ≤ 1 := by omega
    have h0_edges : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro e he
      rcases e with ⟨⟨u, v⟩⟩
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have h2c : G.IsNClique 2 ({u, v} : Finset V) := by
        refine ⟨fun x hx y hy hne ↦ ?_, Finset.card_pair hadj.ne⟩
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact False.elim (hne rfl)
        · rw [Finset.mem_singleton.mp hy']; exact hadj
        · rw [Finset.mem_singleton.mp hx']; exact hadj.symm
        · exact False.elim (hne ((Finset.mem_singleton.mp hx').trans
            (Finset.mem_singleton.mp hy').symm))
      have := h2c.card_eq ▸ h2c.isClique.card_le_cliqueNum
      omega
    omega
  have hle_c : G.cliqueNum ≤ c := by
    by_contra hgt_c
    have hge_c1 : c + 1 ≤ G.cliqueNum := by omega
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have hle_edges := choose_two_le_card_edgeFinset_of_isNClique G hS
    have hch_lt : m < G.cliqueNum.choose 2 :=
      hm_lt.trans_le (Nat.choose_le_choose 2 hge_c1)
    omega
  exact ⟨hge2, hle_c⟩

private lemma degreeEntropySum_le_and_eq_iff_colexGraph_of_pos {m : ℕ} (hm : 0 < m)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G ≤ degreeEntropySum (colexGraph m) ∧
      (degreeEntropySum G = degreeEntropySum (colexGraph m) →
        Nonempty (nonIsolatedSubgraph G ≃g colexGraph m)) := by
  classical
  let c := colexCliqueOrder m
  have hc2 : 2 ≤ c := two_le_colexCliqueOrder_of_pos hm
  have hch_le : c.choose 2 ≤ m := choose_two_colexCliqueOrder_le m
  have hlt_ch : m < (c + 1).choose 2 := lt_choose_two_colexCliqueOrder_succ m
  have hpred_ch : (c - 1).choose 2 ≤ m := (Nat.choose_le_choose 2 (by omega)).trans hch_le
  obtain ⟨e_colex⟩ := adaptedColex_iso_colexGraph hc2 hpred_ch hlt_ch
  have hent_colex : degreeEntropySum (adaptedColex m c) = degreeEntropySum (colexGraph m) :=
    degreeEntropySum_congr_iso e_colex
  let N := max (Fintype.card V) (Fintype.card (Fin (c + 1)))
  obtain ⟨G', hG'_dec, hG'_edges, hG'_ent, ⟨isoG⟩⟩ := lift_graph_to_fin G N (le_max_left _ _)
  have hG'_m : #G'.edgeFinset = m := hG'_edges.trans hG_edges
  obtain ⟨Hmax, hHmax_dec, hHmax_edges, hHmax_thresh, hHmax_all⟩ :=
    max_threshold_of_fin_edges N m ⟨G', hG'_dec, hG'_m⟩
  obtain ⟨hHmax_clique_ge2, hHmax_clique_le_c⟩ :=
    cliqueNum_ge_two_and_le_colex Hmax hm hlt_ch hHmax_edges
  have hHmax_ch : Hmax.cliqueNum.choose 2 ≤ m :=
    (Nat.choose_le_choose 2 hHmax_clique_le_c).trans hch_le
  have hle_ad := degreeEntropySum_le_adaptedColex_of_isThresholdGraph Hmax Hmax.cliqueNum m
    hHmax_clique_ge2 hHmax_ch hHmax_thresh rfl hHmax_edges
  obtain ⟨hchain_le, _⟩ := degreeEntropySum_adaptedColex_chain_le m Hmax.cliqueNum c
    hHmax_clique_ge2 hHmax_clique_le_c hch_le
  have hub : degreeEntropySum G ≤ degreeEntropySum (colexGraph m) := by
    have h1 := hHmax_all G' hG'_m
    linarith
  refine ⟨hub, fun heq ↦ ?_⟩
  have hG'_max : ∀ (G'' : SimpleGraph (Fin N)) [DecidableRel G''.Adj], #G''.edgeFinset = m →
      degreeEntropySum G'' ≤ degreeEntropySum G' := fun G'' _ hG'' ↦ by
    have h1 := (hHmax_all G'' hG'').trans (hle_ad.trans (hchain_le.trans hent_colex.le))
    linarith
  have hG'_thresh : G'.IsThresholdGraph :=
    isThresholdGraph_of_maximizes_degreeEntropySum G' fun G'' _ hG'' ↦
      hG'_max G'' (hG''.trans hG'_m)
  obtain ⟨hG'_clique_ge2, hG'_clique_le_c⟩ :=
    cliqueNum_ge_two_and_le_colex G' hm hlt_ch hG'_m
  have hG'_ch : G'.cliqueNum.choose 2 ≤ m :=
    (Nat.choose_le_choose 2 hG'_clique_le_c).trans hch_le
  have hle_ad' := degreeEntropySum_le_adaptedColex_of_isThresholdGraph G' G'.cliqueNum m
    hG'_clique_ge2 hG'_ch hG'_thresh rfl hG'_m
  obtain ⟨_, hchain_eq'⟩ := degreeEntropySum_adaptedColex_chain_le m G'.cliqueNum c
    hG'_clique_ge2 hG'_clique_le_c hch_le
  have hkc_eq : G'.cliqueNum = c := hchain_eq' (by linarith)
  have had_eq : degreeEntropySum G' = degreeEntropySum (adaptedColex m c) := by linarith
  obtain ⟨iso_ad⟩ := (degreeEntropySum_eq_adaptedColex_iff_of_isThresholdGraph G' c m
    hc2 hch_le hG'_thresh hkc_eq hG'_m).mp had_eq
  exact ⟨isoG.symm.trans (iso_ad.trans e_colex)⟩

/-- Among all finite graphs `G` of given size `m`, the colex graph `colexGraph m` maximizes
`degreeEntropySum`. -/
theorem degreeEntropySum_le_colexGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G ≤ degreeEntropySum (colexGraph m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
      by_contra hne
      have hpos : 0 < G.degree v := Nat.pos_of_ne_zero hne
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hcard_pos : 0 < #G.edgeFinset := Finset.card_pos.mpr ⟨s(v, w), G.mem_edgeFinset.mpr hadj⟩
      omega
    have hG0 : degreeEntropySum G = 0 := by
      rw [degreeEntropySum_eq_sum]
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hdeg0 v]
    have hC0 : degreeEntropySum (colexGraph 0) = 0 := by
      rw [degreeEntropySum_eq_sum]
      exact Finset.sum_eq_zero fun u _ ↦ by
        have h1 := one_le_colexCliqueOrder 0
        have hk1 : colexCliqueOrder 0 = 1 := by
          by_contra hne
          have h2 : 2 ≤ colexCliqueOrder 0 := by omega
          have := Nat.choose_le_choose 2 h2
          have := choose_two_colexCliqueOrder_le 0
          have h2ch : (2 : ℕ).choose 2 = 1 := rfl
          omega
        have hr0 : colexRem 0 = 0 := by
          have := choose_two_add_colexRem 0; omega
        rw [degree_colexGraph]
        simp [hk1, hr0]
    rw [hG0, hC0]
  · exact (degreeEntropySum_le_and_eq_iff_colexGraph_of_pos hm G hG_edges).1

/-- Among all finite graphs `G` of given positive size `m > 0`, the colex graph `colexGraph m`
minimizes the first degree-based Shannon entropy `degreeEntropy`. -/
theorem degreeEntropy_colexGraph_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m) (hG_edges : #G.edgeFinset = m) :
    degreeEntropy (colexGraph m) ≤ degreeEntropy G :=
  (degreeEntropy_le_iff_degreeEntropySum_le (card_edgeFinset_colexGraph m) hG_edges hm).mpr
    (degreeEntropySum_le_colexGraph G hG_edges)

/-- For `m > 0`, a finite graph `G` with `m` edges attains
`degreeEntropySum G = degreeEntropySum (colexGraph m)` if and only if
`nonIsolatedSubgraph G ≃g colexGraph m`. -/
theorem degreeEntropySum_eq_colexGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m) (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G = degreeEntropySum (colexGraph m) ↔
      Nonempty (nonIsolatedSubgraph G ≃g colexGraph m) :=
  ⟨(degreeEntropySum_le_and_eq_iff_colexGraph_of_pos hm G hG_edges).2,
   fun ⟨e⟩ ↦ (degreeEntropySum_nonIsolatedSubgraph G).symm.trans (degreeEntropySum_congr_iso e)⟩

/-- For `m > 0`, a finite graph `G` without isolated vertices having `m` edges attains
`degreeEntropySum G = degreeEntropySum (colexGraph m)` if and only if `G ≃g colexGraph m`. -/
theorem degreeEntropySum_eq_colexGraph_iff_of_pos_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m)
    (hG_pos : ∀ v : V, 0 < G.degree v) (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G = degreeEntropySum (colexGraph m) ↔ Nonempty (G ≃g colexGraph m) := by
  rw [degreeEntropySum_eq_colexGraph_iff G hm hG_edges]
  obtain ⟨e₀⟩ := iso_nonIsolatedSubgraph_of_pos_degree G hG_pos
  exact ⟨fun ⟨e⟩ ↦ ⟨e₀.trans e⟩, fun ⟨e⟩ ↦ ⟨e₀.symm.trans e⟩⟩

/-- For `m > 0`, a finite graph `G` with `m` edges attains
`degreeEntropy G = degreeEntropy (colexGraph m)` if and only if
`nonIsolatedSubgraph G ≃g colexGraph m`. -/
theorem degreeEntropy_eq_colexGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m) (hG_edges : #G.edgeFinset = m) :
    degreeEntropy G = degreeEntropy (colexGraph m) ↔
      Nonempty (nonIsolatedSubgraph G ≃g colexGraph m) := by
  rw [← degreeEntropySum_eq_colexGraph_iff G hm hG_edges]
  have h1 : degreeEntropy G =
      Real.log (2 * (m : ℝ)) - degreeEntropySum G / (2 * (m : ℝ)) := by
    have h := degreeEntropy_eq_log_sub_div G (hG_edges ▸ hm)
    rwa [hG_edges] at h
  have h2 : degreeEntropy (colexGraph m) =
      Real.log (2 * (m : ℝ)) - degreeEntropySum (colexGraph m) / (2 * (m : ℝ)) := by
    have h := degreeEntropy_eq_log_sub_div (colexGraph m) ((card_edgeFinset_colexGraph m).symm ▸ hm)
    rwa [card_edgeFinset_colexGraph m] at h
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  constructor
  · intro heq
    have hdiv : degreeEntropySum G / (2 * (m : ℝ)) =
        degreeEntropySum (colexGraph m) / (2 * (m : ℝ)) := by linarith
    exact (div_left_inj₀ hm_ne).mp hdiv
  · intro heq
    rw [h1, h2, heq]

/-- For `m > 0`, a finite graph `G` without isolated vertices having `m` edges attains
`degreeEntropy G = degreeEntropy (colexGraph m)` if and only if `G ≃g colexGraph m`. -/
theorem degreeEntropy_eq_colexGraph_iff_of_pos_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m)
    (hG_pos : ∀ v : V, 0 < G.degree v) (hG_edges : #G.edgeFinset = m) :
    degreeEntropy G = degreeEntropy (colexGraph m) ↔ Nonempty (G ≃g colexGraph m) := by
  rw [degreeEntropy_eq_colexGraph_iff G hm hG_edges]
  obtain ⟨e₀⟩ := iso_nonIsolatedSubgraph_of_pos_degree G hG_pos
  exact ⟨fun ⟨e⟩ ↦ ⟨e₀.trans e⟩, fun ⟨e⟩ ↦ ⟨e₀.symm.trans e⟩⟩

end GlobalColexExtremal

section BoundedMaxDegreeColex

/-- When `m ≤ \binom{r + 1}{2}`, every vertex of the colex graph `\C(m)` has degree at most `r`.
-/
theorem colexGraph_maxDegree_le {r m : ℕ} (hm : m ≤ (r + 1).choose 2)
    (u : Fin (colexCliqueOrder m + if colexRem m = 0 then 0 else 1)) :
    (colexGraph m).degree u ≤ r := by
  have hk_le : colexCliqueOrder m ≤ r + 1 := by
    by_contra hgt
    have hr2 : r + 2 ≤ colexCliqueOrder m := by omega
    have h1 := Nat.choose_le_choose 2 hr2
    rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right] at h1
    change r + 1 + (r + 1).choose 2 ≤ (colexCliqueOrder m).choose 2 at h1
    have h2 := choose_two_colexCliqueOrder_le m
    omega
  have hℓk : colexRem m < colexCliqueOrder m := colexRem_lt m
  have hu := u.isLt
  rw [degree_colexGraph]
  by_cases hrem0 : colexRem m = 0
  · have hite : (if colexRem m = 0 then 0 else 1) = 0 := ite_eq_left hrem0
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · have hite : (if colexRem m = 0 then 0 else 1) = 1 := ite_eq_right hrem0
    have hk_lt : colexCliqueOrder m ≤ r := by
      by_contra hge
      have hk_eq : colexCliqueOrder m = r + 1 := by omega
      have hm_eq := choose_two_add_colexRem m
      rw [hk_eq] at hm_eq
      omega
    rcases lt_or_ge u.val (colexRem m) with h1 | h1
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right (not_lt.mpr h1)]
      rcases lt_or_ge u.val (colexCliqueOrder m) with h2 | h2
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right (not_lt.mpr h2)]; omega

/-- When `m ≤ \binom{r + 1}{2}`, every vertex of `colexGraph m` has degree at most `r`, and every
finite graph `G` with `m` edges satisfies `degreeEntropySum G ≤ degreeEntropySum (colexGraph m)`. -/
theorem degreeEntropySum_le_colexGraph_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m : ℕ}
    (hm : m ≤ (r + 1).choose 2) (hG_edges : #G.edgeFinset = m) :
    (∀ u, (colexGraph m).degree u ≤ r) ∧
      degreeEntropySum G ≤ degreeEntropySum (colexGraph m) :=
  ⟨fun u ↦ colexGraph_maxDegree_le hm u, degreeEntropySum_le_colexGraph G hG_edges⟩

/-- When `0 < m ≤ \binom{r + 1}{2}`, every vertex of `colexGraph m` has degree at most `r`, and
every finite graph `G` with `m` edges satisfies `degreeEntropy (colexGraph m) ≤ degreeEntropy G`. -/
theorem degreeEntropy_colexGraph_le_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m : ℕ} (hm_pos : 0 < m)
    (hm : m ≤ (r + 1).choose 2) (hG_edges : #G.edgeFinset = m) :
    (∀ u, (colexGraph m).degree u ≤ r) ∧
      degreeEntropy (colexGraph m) ≤ degreeEntropy G :=
  ⟨fun u ↦ colexGraph_maxDegree_le hm u, degreeEntropy_colexGraph_le G hm_pos hG_edges⟩

/-- When `0 < m ≤ \binom{r + 1}{2}`, every vertex of `colexGraph m` has degree at most `r`, and a
finite graph `G` with `m` edges attains `degreeEntropy G = degreeEntropy (colexGraph m)` if and only
if `nonIsolatedSubgraph G ≃g colexGraph m`. -/
theorem degreeEntropy_eq_colexGraph_iff_of_maxDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r m : ℕ} (hm_pos : 0 < m)
    (hm : m ≤ (r + 1).choose 2) (hG_edges : #G.edgeFinset = m) :
    (∀ u, (colexGraph m).degree u ≤ r) ∧
      (degreeEntropy G = degreeEntropy (colexGraph m) ↔
        Nonempty (nonIsolatedSubgraph G ≃g colexGraph m)) :=
  ⟨fun u ↦ colexGraph_maxDegree_le hm u, degreeEntropy_eq_colexGraph_iff G hm_pos hG_edges⟩

end BoundedMaxDegreeColex

end Papers.arxiv_2204_08251
