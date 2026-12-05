module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09373.PolyTime
public import Papers.arxiv_2208_09373.TightExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses

This module establishes unconditional, intended-domain joint non-vacuity witnesses for every major
predicate and headline theorem in the formalization of `arXiv:2208.09373`:

* `witness_minimallyEdgeConnected_undirected`: `tightGraph 2 4` is a concrete 10-vertex, 15-edge
  minimally $3$-$st$-edge-connected simple graph (with non-uniform positive edge weights), jointly
  inhabiting the hypotheses of Lemma `l:edp`, Corollary `c:edp`, and Theorem `t3`.
* `witness_minimallyArcConnected_digraph`: a concrete 4-vertex, 4-arc minimally
  $2$-$st$-arc-connected loopless digraph (`s ≠ t`), jointly inhabiting Lemma `l:order`,
  Lemma `l:bound`, Lemma `l:edp`, and Corollary `c:edp`.
* `witness_minPowerKEDPInstance`: a concrete 5-vertex, 7-edge `Min-Power 2-EDP` instance with
  distinct non-uniform edge costs (`1, 2, 3, 4, 5, 10, 20`) jointly inhabiting `IsValid`,
  `Feasible`, and Theorem `t2` (`theorem_t2_polyTime_approx`).
-/

public section

namespace Papers.arxiv_2208_09373

open Finset Cslib.Algorithms.Lean.MaxFlow

/-! ### 1. Undirected minimally 3-st-edge-connected graph (`tightGraph 2 4`) -/

/-- Non-uniform positive edge weights on `tightGraph 2 4`: weight `5` on the edge from `tightSource`
to `main 1` and weight `2` on all other unordered pairs. -/
private noncomputable def tightSampleWeight : Sym2 (TightVert 2 4) → ℝ := by
  classical
  exact fun e ↦ if e = s(tightSource 2 4, TightVert.main ⟨1, by omega⟩) then 5 else 2

private lemma tightSampleWeight_nonneg (e : Sym2 (TightVert 2 4)) : 0 ≤ tightSampleWeight e := by
  classical
  unfold tightSampleWeight
  split_ifs <;> norm_num

/-- Concrete intended-domain witness (`k = 3`, `n = 10`, `m = 15`, non-uniform positive weights)
jointly satisfying the hypotheses of Lemma `l:edp`, Corollary `c:edp`, and Theorem `t3`. -/
theorem witness_minimallyEdgeConnected_undirected :
    ∃ (G : SimpleGraph (TightVert 2 4)) (s t : TightVert 2 4) (c : Sym2 (TightVert 2 4) → ℝ),
      s ≠ t ∧
      IsMinimallyEdgeConnected G s t 3 ∧
      (∀ e ∈ G.edgeSet, 0 ≤ c e) ∧
      (edgeFinsetOf G).card = 15 ∧
      Fintype.card (TightVert 2 4) = 10 ∧
      0 < edgeCost G c ∧
      edgeCost G c ≤ Real.sqrt (2 * (3 : ℝ)) * powerCost G c := by
  let G := tightGraph 2 4 (by omega)
  have hmin : IsMinimallyEdgeConnected G (tightSource 2 4) (tightSink 2 4) 3 := by
    simpa [G] using isMinimallyEdgeConnected_tightGraph (ℓ := 2) (q := 4) (by omega)
  have hcardE : (edgeFinsetOf G).card = 15 := by
    have h := card_edgeFinsetOf_tightGraph (ℓ := 2) (q := 4) (by omega)
    simpa [G] using h
  have hcardV : Fintype.card (TightVert 2 4) = 10 := by
    have h := card_tightVert 2 4
    omega
  have hc_nn : ∀ e ∈ G.edgeSet, 0 ≤ tightSampleWeight e := fun e _ ↦ tightSampleWeight_nonneg e
  have hcost_pos : 0 < edgeCost G tightSampleWeight := by
    rw [edgeCost_eq_sum]
    have hge : ∀ e ∈ edgeFinsetOf G, (2 : ℝ) ≤ tightSampleWeight e := by
      intro e _
      classical
      unfold tightSampleWeight
      split_ifs <;> norm_num
    have hsum : (edgeFinsetOf G).card * (2 : ℝ) ≤ ∑ e ∈ edgeFinsetOf G, tightSampleWeight e := by
      calc (edgeFinsetOf G).card * (2 : ℝ)
          = ∑ _e ∈ edgeFinsetOf G, (2 : ℝ) := by simp
        _ ≤ ∑ e ∈ edgeFinsetOf G, tightSampleWeight e := Finset.sum_le_sum hge
    rw [hcardE] at hsum
    norm_num at hsum
    linarith
  have hne_st : tightSource 2 4 ≠ tightSink 2 4 := by
    intro h
    have hbot : G = ⊥ := IsMinimallyEdgeConnected.eq_bot_of_eq (h ▸ hmin)
    have h0 : (edgeFinsetOf G).card = 0 := by
      rw [hbot]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
      induction e using Sym2.ind with
      | _ x y => exact mem_edgeFinsetOf.mp he
    omega
  have hbound : edgeCost G tightSampleWeight ≤
      Real.sqrt (2 * (3 : ℝ)) * powerCost G tightSampleWeight :=
    edgeCost_le_sqrt_two_mul_powerCost (G := G) (s := tightSource 2 4) (t := tightSink 2 4)
      (k := 3) (c := tightSampleWeight) hmin hc_nn
  exact ⟨G, tightSource 2 4, tightSink 2 4, tightSampleWeight, hne_st, hmin, hc_nn,
    hcardE, hcardV, hcost_pos, hbound⟩

/-! ### 2. Directed minimally 2-st-arc-connected loopless digraph on `Fin 4` -/

/-- Four-vertex diamond digraph: `0 → 1 → 3` and `0 → 2 → 3`. -/
private def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

private lemma diamondDigraph_loopless : ∀ u : Fin 4, ¬diamondDigraph.Adj u u := by
  intro u
  fin_cases u <;> simp [diamondDigraph]

private lemma diamondDigraph_dipath_eq {D' : Digraph (Fin 4)}
    (hsub : ∀ u v, D'.Adj u v → diamondDigraph.Adj u v)
    {p : List (Fin 4)} (hp : D'.IsDipath 0 3 p) :
    p = [0, 1, 3] ∨ p = [0, 2, 3] := by
  obtain ⟨_, hhead, hlast, hchain⟩ := hp
  cases p with
  | nil => simp at hhead
  | cons a rest =>
    have ha : a = 0 := Option.some.inj (by simpa using hhead)
    subst ha
    cases rest with
    | nil => simp at hlast
    | cons b rest' =>
      have hab : diamondDigraph.Adj 0 b := hsub 0 b (List.isChain_cons_cons.mp hchain).1
      have hchain1 : (b :: rest').IsChain D'.Adj := (List.isChain_cons_cons.mp hchain).2
      have hb : b = 1 ∨ b = 2 := by
        rcases hab with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact Or.inl rfl
        · exact absurd h (by decide)
        · exact Or.inr rfl
        · exact absurd h (by decide)
      rcases hb with rfl | rfl
      · cases rest' with
        | nil => simp at hlast
        | cons c rest'' =>
          have hbc : diamondDigraph.Adj 1 c := hsub 1 c (List.isChain_cons_cons.mp hchain1).1
          have hchain2 : (c :: rest'').IsChain D'.Adj := (List.isChain_cons_cons.mp hchain1).2
          have hc : c = 3 := by
            rcases hbc with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h (by decide)
            · rfl
            · exact absurd h (by decide)
            · exact absurd h (by decide)
          subst hc
          cases rest'' with
          | nil => exact Or.inl rfl
          | cons d _ =>
            have h3d : diamondDigraph.Adj 3 d := hsub 3 d (List.isChain_cons_cons.mp hchain2).1
            rcases h3d with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · cases rest' with
        | nil => simp at hlast
        | cons c rest'' =>
          have hbc : diamondDigraph.Adj 2 c := hsub 2 c (List.isChain_cons_cons.mp hchain1).1
          have hchain2 : (c :: rest'').IsChain D'.Adj := (List.isChain_cons_cons.mp hchain1).2
          have hc : c = 3 := by
            rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · rfl
          subst hc
          cases rest'' with
          | nil => exact Or.inr rfl
          | cons d _ =>
            have h3d : diamondDigraph.Adj 3 d := hsub 3 d (List.isChain_cons_cons.mp hchain2).1
            rcases h3d with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Concrete directed witness (`k = 2`, `n = 4`, `m = 4`, `s = 0 ≠ 3 = t`) jointly satisfying the
hypotheses of Lemma `l:order`, Lemma `l:bound`, Lemma `l:edp`, and Corollary `c:edp`. -/
theorem witness_minimallyArcConnected_digraph :
    ∃ (D : Digraph (Fin 4)) (s t : Fin 4),
      s ≠ t ∧
      (∀ u, ¬D.Adj u u) ∧
      DigraphIsMinimallyArcConnected D s t 2 ∧
      (digraphArcFinset D).card = 4 := by
  classical
  refine ⟨diamondDigraph, 0, 3, by decide, diamondDigraph_loopless, ?_, ?_⟩
  · have hconn : DigraphHasArcDisjointPaths diamondDigraph 0 3 2 := by
      rw [digraphHasArcDisjointPaths_iff]
      let P : Fin 2 → List (Fin 4) := fun i ↦ if i.val = 0 then [0, 1, 3] else [0, 2, 3]
      refine ⟨P, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        · refine ⟨by decide, rfl, rfl, ?_⟩
          simp [P, diamondDigraph]
        · refine ⟨by decide, rfl, rfl, ?_⟩
          simp [P, diamondDigraph]
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [P]
        · simp [P]
        · exact absurd rfl hij
    refine digraphIsMinimallyArcConnected_iff.mpr ⟨hconn, fun D' hsub ⟨u, v, huvD, huvD'⟩ hD' ↦ ?_⟩
    obtain ⟨P, hP, hdisj⟩ := digraphHasArcDisjointPaths_iff.mp hD'
    have hP0 := diamondDigraph_dipath_eq hsub (hP 0)
    have hP1 := diamondDigraph_dipath_eq hsub (hP 1)
    have hne : P 0 ≠ P 1 := by
      intro heq
      have hd := hdisj (show (0 : Fin 2) ≠ 1 by decide)
      rcases hP0 with h0 | h0
      · have hmem : ((0 : Fin 4), (1 : Fin 4)) ∈ (P 0).zip (P 0).tail := by simp [h0]
        exact hd (0, 1) hmem (heq ▸ hmem)
      · have hmem : ((0 : Fin 4), (2 : Fin 4)) ∈ (P 0).zip (P 0).tail := by simp [h0]
        exact hd (0, 2) hmem (heq ▸ hmem)
    have hboth : (D'.IsDipath 0 3 [0, 1, 3]) ∧ (D'.IsDipath 0 3 [0, 2, 3]) := by
      rcases hP0 with h0 | h0 <;> rcases hP1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · exact ⟨h0 ▸ hP 0, h1 ▸ hP 1⟩
      · exact ⟨h1 ▸ hP 1, h0 ▸ hP 0⟩
      · exact absurd (h0.trans h1.symm) hne
    have h1 := hboth.1.2.2.2
    have h2 := hboth.2.2.2.2
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h1 h2
    rcases huvD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huvD' h1.1
    · exact huvD' h1.2
    · exact huvD' h2.1
    · exact huvD' h2.2
  · have hEq : digraphArcFinset diamondDigraph = {(0, 1), (1, 3), (0, 2), (2, 3)} := by
      ext ⟨u, v⟩
      rw [mem_digraphArcFinset]
      fin_cases u <;> fin_cases v <;> simp [diamondDigraph]
    rw [hEq]
    decide

/-! ### 3. Concrete 5-vertex non-uniform `Min-Power 2-EDP` instance -/

/-- Concrete 5-vertex, 7-edge `Min-Power 2-EDP` instance (`s = 0`, `t = 4`, `k = 2`) with distinct
non-uniform integer edge costs `1, 2, 3, 4, 5, 10, 20`. -/
def sampleMinPowerInstance : MinPowerKEDPInstance where
  numVerts := 5
  edges :=
    [ ((0, 1), 1), ((1, 4), 2), ((0, 2), 3), ((2, 4), 5),
      ((0, 3), 10), ((3, 4), 20), ((1, 2), 4) ]
  s := 0
  t := 4
  k := 2

/-- Joint non-vacuity witness for `MinPowerKEDPInstance.IsValid`, `MinPowerKEDPInstance.Feasible`,
and Theorem `t2` (`theorem_t2_polyTime_approx`) on `sampleMinPowerInstance`. -/
theorem witness_minPowerKEDPInstance :
    sampleMinPowerInstance.IsValid ∧
    sampleMinPowerInstance.Feasible (minPowerKEDPAlgo sampleMinPowerInstance) ∧
    0 < powerCost (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
      sampleMinPowerInstance.edgeWeight ∧
    powerCost (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
      sampleMinPowerInstance.edgeWeight ≤
      2 * Real.sqrt (2 * (sampleMinPowerInstance.k : ℝ)) * sampleMinPowerInstance.optPower := by
  have hvalid : sampleMinPowerInstance.IsValid := by
    rw [MinPowerKEDPInstance.isValid_iff]
    refine ⟨by decide, by decide, ?_⟩
    rw [hasEdgeDisjointPaths_iff]
    have h01 : sampleMinPowerInstance.toGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      rw [MinPowerKEDPInstance.toGraph_adj]; decide
    have h14 : sampleMinPowerInstance.toGraph.Adj ⟨1, by decide⟩ ⟨4, by decide⟩ := by
      rw [MinPowerKEDPInstance.toGraph_adj]; decide
    have h02 : sampleMinPowerInstance.toGraph.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
      rw [MinPowerKEDPInstance.toGraph_adj]; decide
    have h24 : sampleMinPowerInstance.toGraph.Adj ⟨2, by decide⟩ ⟨4, by decide⟩ := by
      rw [MinPowerKEDPInstance.toGraph_adj]; decide
    let w0 : sampleMinPowerInstance.toGraph.Walk ⟨0, by decide⟩ ⟨4, by decide⟩ :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h14 SimpleGraph.Walk.nil)
    let w1 : sampleMinPowerInstance.toGraph.Walk ⟨0, by decide⟩ ⟨4, by decide⟩ :=
      SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h24 SimpleGraph.Walk.nil)
    refine ⟨fun i ↦ if i.val = 0 then w0 else w1, fun i ↦ ?_, fun i j hij e hei hej ↦ ?_⟩
    · fin_cases i
      · exact SimpleGraph.Walk.IsPath.mk'
          (show ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)).Nodup by decide)
      · exact SimpleGraph.Walk.IsPath.mk'
          (show ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩] : List (Fin 5)).Nodup by decide)
    · have hne_sym : ∀ {a b c d : Fin 5},
          (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) → s(a, b) ≠ s(c, d) := by
        intro a b c d h1 h2 h
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
        · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change e ∈ ([s(⟨0, by decide⟩, ⟨1, by decide⟩), s(⟨1, by decide⟩, ⟨4, by decide⟩)] :
            List (Sym2 (Fin 5))) at hei
        change e ∈ ([s(⟨0, by decide⟩, ⟨2, by decide⟩), s(⟨2, by decide⟩, ⟨4, by decide⟩)] :
            List (Sym2 (Fin 5))) at hej
        rcases List.mem_cons.mp hei with rfl | hi'
        · rcases List.mem_cons.mp hej with h | hj'
          · exact hne_sym (Or.inr (by decide)) (Or.inl (by decide)) h
          · exact hne_sym (Or.inl (by decide)) (Or.inl (by decide)) (List.mem_singleton.mp hj')
        · rw [List.mem_singleton.mp hi'] at hej
          rcases List.mem_cons.mp hej with h | hj'
          · exact hne_sym (Or.inl (by decide)) (Or.inl (by decide)) h
          · exact hne_sym (Or.inl (by decide)) (Or.inl (by decide)) (List.mem_singleton.mp hj')
      · change e ∈ ([s(⟨0, by decide⟩, ⟨2, by decide⟩), s(⟨2, by decide⟩, ⟨4, by decide⟩)] :
            List (Sym2 (Fin 5))) at hei
        change e ∈ ([s(⟨0, by decide⟩, ⟨1, by decide⟩), s(⟨1, by decide⟩, ⟨4, by decide⟩)] :
            List (Sym2 (Fin 5))) at hej
        rcases List.mem_cons.mp hei with rfl | hi'
        · rcases List.mem_cons.mp hej with h | hj'
          · exact hne_sym (Or.inr (by decide)) (Or.inl (by decide)) h
          · exact hne_sym (Or.inl (by decide)) (Or.inl (by decide)) (List.mem_singleton.mp hj')
        · rw [List.mem_singleton.mp hi'] at hej
          rcases List.mem_cons.mp hej with h | hj'
          · exact hne_sym (Or.inl (by decide)) (Or.inl (by decide)) h
          · exact hne_sym (Or.inl (by decide)) (Or.inl (by decide)) (List.mem_singleton.mp hj')
      · exact absurd rfl hij
  obtain ⟨hfeas, happrox⟩ := theorem_t2_polyTime_approx.2 sampleMinPowerInstance hvalid
  have hpos : 0 < powerCost
      (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
      sampleMinPowerInstance.edgeWeight := by
    obtain ⟨hs, ht, hpaths⟩ :=
      (MinPowerKEDPInstance.feasible_iff sampleMinPowerInstance _).mp hfeas
    have hs_mem : (⟨sampleMinPowerInstance.s, hs⟩ : Fin 5) ∈ ({⟨0, hs⟩} : Finset (Fin 5)) := by
      simp [sampleMinPowerInstance]
    have ht_nmem : (⟨sampleMinPowerInstance.t, ht⟩ : Fin 5) ∉ ({⟨0, hs⟩} : Finset (Fin 5)) := by
      simp [sampleMinPowerInstance, Fin.ext_iff]
    have hcut := hpaths.card_le_cut (S := {⟨0, hs⟩}) hs_mem ht_nmem
    have hk_pos : 0 < sampleMinPowerInstance.k := by decide
    have hne : (undirectedCutEdges
        (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
        {⟨0, hs⟩}).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hcut)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (sampleMinPowerInstance.subgraphOf
          (minPowerKEDPAlgo sampleMinPowerInstance)).Adj u v :=
        (mem_undirectedCutEdges.mp he).1
      have hadjG : sampleMinPowerInstance.toGraph.Adj u v :=
        sampleMinPowerInstance.subgraphOf_le _ hadj
      have hcost_ge : (1 : ℝ) ≤ sampleMinPowerInstance.edgeWeight s(u, v) := by
        rw [MinPowerKEDPInstance.edgeWeight_mk]
        have h1 : 1 ≤ findEdgeCost sampleMinPowerInstance u.val v.val := by
          rw [MinPowerKEDPInstance.toGraph_adj] at hadjG
          revert hadjG
          fin_cases u <;> fin_cases v <;> decide
        exact_mod_cast h1
      have hnp : (1 : ℝ) ≤ nodePower
          (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
          sampleMinPowerInstance.edgeWeight u :=
        le_trans hcost_ge (le_nodePower_of_adj hadj)
      have hle : nodePower
          (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
          sampleMinPowerInstance.edgeWeight u ≤
          powerCost (sampleMinPowerInstance.subgraphOf (minPowerKEDPAlgo sampleMinPowerInstance))
          sampleMinPowerInstance.edgeWeight := by
        rw [powerCost_eq_sum]
        exact Finset.single_le_sum (f := fun x ↦ nodePower _ _ x)
          (fun x _ ↦ nodePower_nonneg (fun e _ ↦ sampleMinPowerInstance.edgeWeight_nonneg e) x)
          (Finset.mem_univ u)
      linarith
  exact ⟨hvalid, hfeas, hpos, happrox⟩

end Papers.arxiv_2208_09373
