module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.Data.BitString.Graph
public import CslibFrontier.Computability.QueryComplexity.Connectivity
import CslibFrontier.Computability.QueryComplexity.OneSided
import CslibFrontier.Computability.QueryComplexity.Threshold
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith
import Papers.arxiv_2209_08042.Basic
import Papers.arxiv_2209_08042.Symmetric

/-!
# Query complexity of graph properties

This module formalizes Section 3 (`thm:graph_P` and `lemma:graph_key`) of `arXiv:2209.08042` on
the canonical `Cslib.BitString.Graph` representation of simple undirected graphs on `n` vertices.

## Main definitions

* `IsGraphProperty`: a Boolean function on the `n.choose 2` edge indicators of `Fin n` that is
  invariant under graph isomorphism (equivalently, under permutations of `Fin n`).

## Main results

* `isGraphProperty_iff_perm`: isomorphism invariance is equivalent to vertex-permutation
  invariance.
* `lemma_graph_key`: every non-trivial graph property `P` on `n` vertices satisfies
  `n ≤ 4 * bs(P)` and `n ≤ 4 * deg(P)`.
* `thm_graph_property`: every graph property `P` on `n` vertices satisfies
  `D(P) ≤ 8 * bs(P)^2` and `D(P) ≤ 8 * deg(P)^2`.
* `isGraphProperty_connectivity`, `not_isConst_connectivity_four`: concrete non-vacuity witness
  showing that connectivity on `4` vertices is a non-trivial graph property.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.BitString.Graph Cslib.QueryComplexity Cslib.DecisionTree Finset

/-- A Boolean function on the `n.choose 2` edge indicators of `Fin n` is a *graph property* if
it assigns the same value to any two isomorphic simple graphs. -/
def IsGraphProperty {n : ℕ} (P : BooleanFunction (edgeCount n)) : Prop :=
  ∀ x y : BitString (edgeCount n), Nonempty (graph x ≃g graph y) → P x = P y

/-- Graph isomorphism invariance is equivalent to invariance under relabelling vertices by any
permutation `π : Equiv.Perm (Fin n)`. -/
theorem isGraphProperty_iff_perm {n : ℕ} (P : BooleanFunction (edgeCount n)) :
    IsGraphProperty P ↔
      ∀ (π : Equiv.Perm (Fin n)) (x : BitString (edgeCount n)),
        P (ofGraph ((graph x).map π.toEmbedding)) = P x := by
  constructor
  · intro hP π x
    refine hP _ x ⟨?_⟩
    rw [graph_ofGraph]
    exact (SimpleGraph.Iso.map π (graph x)).symm
  · intro hperm x y ⟨e⟩
    have hmap : (graph x).map e.toEquiv.toEmbedding = graph y := by
      ext u v
      simp only [Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, a, b, hab, rfl, rfl⟩
        exact e.map_rel_iff.2 hab
      · intro huv
        refine ⟨huv.ne, e.symm u, e.symm v, ?_, e.apply_symm_apply u, e.apply_symm_apply v⟩
        exact e.symm.map_rel_iff.2 huv
    have h := hperm e.toEquiv x
    rw [hmap, ofGraph_graph] at h
    exact h.symm

/-- Negating a graph property yields a graph property. -/
theorem isGraphProperty_not {n : ℕ} {P : BooleanFunction (edgeCount n)} (hP : IsGraphProperty P) :
    IsGraphProperty (fun x ↦ !P x) :=
  fun x y h ↦ congrArg (! ·) (hP x y h)

/-- Constructing a permutation of `Fin r` sending a bitstring `z` to another bitstring `z'` of
the same Hamming weight. -/
private theorem exists_perm_of_weight_eq {r : ℕ} {z z' : BitString r} (h : weight z = weight z') :
    ∃ σ : Equiv.Perm (Fin r), ∀ j : Fin r, z' (σ j) = z j := by
  classical
  have h1 : Fintype.card {j : Fin r // z j = true} = Fintype.card {j : Fin r // z' j = true} := by
    rw [← weight_eq_card_subtype, ← weight_eq_card_subtype, h]
  have h0 : Fintype.card {j : Fin r // ¬ z j = true} =
      Fintype.card {j : Fin r // ¬ z' j = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  obtain ⟨e1⟩ := Fintype.card_eq.1 h1
  obtain ⟨e0⟩ := Fintype.card_eq.1 h0
  let f : Fin r → Fin r := fun j ↦
    if hj : z j = true then (e1 ⟨j, hj⟩).1 else (e0 ⟨j, hj⟩).1
  let g : Fin r → Fin r := fun j ↦
    if hj : z' j = true then (e1.symm ⟨j, hj⟩).1 else (e0.symm ⟨j, hj⟩).1
  refine ⟨⟨f, g, fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · by_cases hj : z j = true
    · have hf : f j = (e1 ⟨j, hj⟩).1 := by simp [f, hj]
      rw [hf]
      have hg : g (e1 ⟨j, hj⟩).1 =
          (e1.symm ⟨(e1 ⟨j, hj⟩).1, (e1 ⟨j, hj⟩).2⟩).1 := by simp [g, (e1 ⟨j, hj⟩).2]
      rw [hg, Subtype.coe_eta, Equiv.symm_apply_apply]
    · have hf : f j = (e0 ⟨j, hj⟩).1 := by simp [f, hj]
      rw [hf]
      have hg : g (e0 ⟨j, hj⟩).1 =
          (e0.symm ⟨(e0 ⟨j, hj⟩).1, (e0 ⟨j, hj⟩).2⟩).1 := by simp [g, (e0 ⟨j, hj⟩).2]
      rw [hg, Subtype.coe_eta, Equiv.symm_apply_apply]
  · by_cases hj : z' j = true
    · have hg : g j = (e1.symm ⟨j, hj⟩).1 := by simp [g, hj]
      rw [hg]
      have hf : f (e1.symm ⟨j, hj⟩).1 =
          (e1 ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2⟩).1 := by simp [f, (e1.symm ⟨j, hj⟩).2]
      rw [hf, Subtype.coe_eta, Equiv.apply_symm_apply]
    · have hg : g j = (e0.symm ⟨j, hj⟩).1 := by simp [g, hj]
      rw [hg]
      have hf : f (e0.symm ⟨j, hj⟩).1 =
          (e0 ⟨(e0.symm ⟨j, hj⟩).1, (e0.symm ⟨j, hj⟩).2⟩).1 := by simp [f, (e0.symm ⟨j, hj⟩).2]
      rw [hf, Subtype.coe_eta, Equiv.apply_symm_apply]
  · by_cases hj : z j = true
    · have hmem : z' (f j) = true := by
        rw [show f j = (e1 ⟨j, hj⟩).1 by simp [f, hj]]
        exact (e1 ⟨j, hj⟩).2
      exact hmem.trans hj.symm
    · have hmem : ¬ z' (f j) = true := by
        rw [show f j = (e0 ⟨j, hj⟩).1 by simp [f, hj]]
        exact (e0 ⟨j, hj⟩).2
      cases hzj : z j <;> cases hz' : z' (f j) <;> simp_all

/-- Core Case-1 and Case-2 proof of Lemma `lemma:graph_key` assuming `P (0) = false`. -/
private theorem lemma_graph_key_of_false {n : ℕ} {P : BooleanFunction (edgeCount n)}
    (hP : IsGraphProperty P) (hnc : ¬ Function.IsConst P) (h0 : P (fun _ ↦ false) = false) :
    n ≤ 4 * blockSensitivity P ∧ n ≤ 4 * degree P := by
  classical
  -- Step 1: Pick a graph `G` in `P` with minimum number of edges `m > 0`.
  have hpos_ne : (univ.filter fun x : BitString (edgeCount n) ↦ P x = true).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hnc
    intro x y
    have hfx : P x = false := by
      cases hx : P x with
      | false => rfl
      | true => exfalso; exact notMem_empty x (h ▸ mem_filter.2 ⟨mem_univ x, hx⟩)
    have hfy : P y = false := by
      cases hy : P y with
      | false => rfl
      | true => exfalso; exact notMem_empty y (h ▸ mem_filter.2 ⟨mem_univ y, hy⟩)
    rw [hfx, hfy]
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := exists_min_image _ weight hpos_ne
  have hx₀ : P x₀ = true := (mem_filter.1 hx₀_mem).2
  set m := weight x₀
  have hm_pos : 0 < m := by
    by_contra hm0
    have hw0 : weight x₀ = 0 := by omega
    have hx₀_false : x₀ = fun _ ↦ false := funext fun i ↦ by
      by_contra hne
      have ht : x₀ i = true := by cases h : x₀ i <;> simp_all
      have : 0 < weight x₀ := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, ht⟩⟩
      omega
    rw [hx₀_false, h0] at hx₀
    exact Bool.false_ne_true hx₀
  have hmin_false : ∀ y : BitString (edgeCount n), weight y < m → P y = false := fun y hy ↦ by
    cases hPy : P y with
    | false => rfl
    | true =>
      have := hx₀_min y (mem_filter.2 ⟨mem_univ y, hPy⟩)
      omega
  set E₀ : Finset (Fin (edgeCount n)) := univ.filter fun i ↦ x₀ i = true
  have hE₀_card : #E₀ = m := rfl
  -- Step 2: Case split on `4 * m > n` versus `4 * m ≤ n`.
  by_cases hcase : n < 4 * m
  · -- Case 1 (`m > n / 4`): restrict non-edges of `G` to `0` to obtain `AND_m`.
    let eE : E₀ ≃ Fin m := E₀.equivFin.trans (finCongr hE₀_card)
    let ψ : Fin (edgeCount n) → Bool ⊕ Fin m :=
      fun i ↦ if hi : i ∈ E₀ then .inr (eE ⟨i, hi⟩) else .inl false
    have hAND : P ∘ substInput ψ = threshold m m := by
      funext z
      simp only [Function.comp_apply, threshold_self]
      by_cases hall : ∀ r : Fin m, z r = true
      · have heq : substInput ψ z = x₀ := by
          funext i
          by_cases hi : i ∈ E₀
          · have hxi : x₀ i = true := (mem_filter.1 hi).2
            simp [substInput_apply, ψ, hi, hall, hxi]
          · have hxi : x₀ i = false := by
              have := mt (fun h ↦ mem_filter.2 ⟨mem_univ i, h⟩) hi
              cases h : x₀ i <;> simp_all
            simp [substInput_apply, ψ, hi, hxi]
        rw [heq, hx₀, decide_eq_true hall]
      · rw [decide_eq_false hall]
        refine hmin_false _ ?_
        push Not at hall
        obtain ⟨r, hr⟩ := hall
        have hr_false : z r = false := by cases h : z r <;> simp_all
        have hssub : (univ.filter fun i ↦ substInput ψ z i = true) ⊂ E₀ := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
          · have hti : substInput ψ z i = true := (mem_filter.1 hi).2
            by_contra hni
            simp [substInput_apply, ψ, hni] at hti
          · let i₀ := (eE.symm r).1
            have hi₀ : i₀ ∈ E₀ := (eE.symm r).2
            have hmem : i₀ ∈ univ.filter fun i ↦ substInput ψ z i = true := heq ▸ hi₀
            have hti : substInput ψ z i₀ = true := (mem_filter.1 hmem).2
            simp [substInput_apply, ψ, hi₀, i₀, hr_false] at hti
        exact card_lt_card hssub
    have hbs : m ≤ blockSensitivity P := by
      have h1 := blockSensitivity_comp_substInput_le P ψ
      rw [hAND, blockSensitivity_threshold hm_pos le_rfl] at h1
      omega
    have hdeg : m ≤ degree P := by
      have h1 := degree_comp_substInput_le P ψ
      rw [hAND, degree_threshold_self] at h1
      exact h1
    omega
  · -- Case 2 (`m ≤ n / 4`): construct a non-constant symmetric function on `≥ n / 2 + 1` bits.
    push Not at hcase
    set G := graph x₀
    set Vnz : Finset (Fin n) := univ.filter fun v ↦ ∃ w, G.Adj v w
    -- Every nonzero-degree vertex is an endpoint of an edge in `E₀`, so `#Vnz ≤ 2 * m`.
    have hVnz_sub : Vnz ⊆ E₀.biUnion fun i ↦ ((edgeEquiv n).symm i).1.toFinset := by
      intro v hv
      obtain ⟨w, hvw⟩ := (mem_filter.1 hv).2
      have hne : v ≠ w := hvw.ne
      let i := edgeEquiv n (Graph.edge hne)
      have hiE : i ∈ E₀ := mem_filter.2 ⟨mem_univ i, (graph_adj hne).1 hvw⟩
      refine mem_biUnion.2 ⟨i, hiE, ?_⟩
      simp [i, Graph.edge]
    have hVnz_card : #Vnz ≤ 2 * m := by
      calc #Vnz ≤ #(E₀.biUnion fun i ↦ ((edgeEquiv n).symm i).1.toFinset) :=
            card_le_card hVnz_sub
        _ ≤ ∑ i ∈ E₀, #(((edgeEquiv n).symm i).1.toFinset) := card_biUnion_le
        _ ≤ ∑ _i ∈ E₀, 2 := sum_le_sum fun i _ ↦ by
            induction ((edgeEquiv n).symm i).1 using Sym2.ind with
            | _ a b =>
              have htf : (s(a, b) : Sym2 (Fin n)).toFinset = {a, b} := by ext x; simp
              rw [htf]
              exact card_le_two
        _ = 2 * m := by simp [hE₀_card, mul_comm]
    -- Pick a nonzero-degree vertex `v₀ ∈ Vnz` and its neighborhood `N`.
    have hE₀_ne : E₀.Nonempty := card_pos.1 (by omega)
    obtain ⟨i₀, hi₀E⟩ := hE₀_ne
    have hVnz_ne : Vnz.Nonempty := by
      rcases he : (edgeEquiv n).symm i₀ with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using hs
        have hadj : G.Adj a b := (graph_adj hab).2 <| by
          have hidx : edgeEquiv n (Graph.edge hab) = i₀ := by
            have hsub : Graph.edge hab = (edgeEquiv n).symm i₀ := by
              rw [he]; rfl
            rw [hsub, Equiv.apply_symm_apply]
          rw [hidx]
          exact (mem_filter.1 hi₀E).2
        exact ⟨a, mem_filter.2 ⟨mem_univ a, b, hadj⟩⟩
    obtain ⟨v₀, hv₀_mem⟩ := hVnz_ne
    obtain ⟨w₀, hw₀_adj⟩ := (mem_filter.1 hv₀_mem).2
    set N : Finset (Fin n) := univ.filter fun w ↦ G.Adj v₀ w
    have hv₀_not_N : v₀ ∉ N := by simp [N]
    have hN_sub_Vnz : N ⊆ Vnz := fun w hw ↦
      mem_filter.2 ⟨mem_univ w, v₀, (mem_filter.1 hw).2.symm⟩
    set I : Finset (Fin n) := insert v₀ (univ \ Vnz)
    have hv₀_in_I : v₀ ∈ I := mem_insert_self v₀ _
    have hI_disj_N : Disjoint I N := by
      refine disjoint_left.2 fun u hu huN ↦ ?_
      rcases mem_insert.1 hu with rfl | hu'
      · exact hv₀_not_N huN
      · exact (mem_sdiff.1 hu').2 (hN_sub_Vnz huN)
    have hI_card : #I = n - #Vnz + 1 := by
      have hnot : v₀ ∉ univ \ Vnz := fun h ↦ (mem_sdiff.1 h).2 hv₀_mem
      rw [card_insert_of_notMem hnot, card_sdiff_of_subset (subset_univ Vnz), card_univ,
        Fintype.card_fin]
    set r := #I
    -- Define `G'` by deleting all edges incident on `v₀`.
    let G' : SimpleGraph (Fin n) :=
      { Adj := fun u w ↦ G.Adj u w ∧ u ≠ v₀ ∧ w ≠ v₀
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ ⟨h1, _, _⟩ ↦ G.loopless.irrefl _ h1⟩ }
    have hG'_not_I : ∀ u w, G'.Adj u w → u ∉ I ∧ w ∉ I := by
      intro u w ⟨h1, hu, hw⟩
      have huV : u ∈ Vnz := mem_filter.2 ⟨mem_univ u, w, h1⟩
      have hwV : w ∈ Vnz := mem_filter.2 ⟨mem_univ w, u, h1.symm⟩
      constructor <;> intro h
      · rcases mem_insert.1 h with rfl | h'
        · exact hu rfl
        · exact (mem_sdiff.1 h').2 huV
      · rcases mem_insert.1 h with rfl | h'
        · exact hw rfl
        · exact (mem_sdiff.1 h').2 hwV
    have hG'_false : P (ofGraph G') = false := by
      refine hmin_false (ofGraph G') ?_
      have hssub : (univ.filter fun i ↦ ofGraph G' i = true) ⊂ E₀ := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · have hti : ofGraph G' i = true := (mem_filter.1 hi).2
          have hmem : ((edgeEquiv n).symm i).1 ∈ G'.edgeSet := by
            rw [← graph_ofGraph G', mem_edgeSet_graph, Equiv.apply_symm_apply]
            exact hti
          have hmemG : ((edgeEquiv n).symm i).1 ∈ G.edgeSet :=
            SimpleGraph.edgeSet_mono (show G' ≤ G from fun _ _ h ↦ h.1) hmem
          have hbit : x₀ i = true := by
            simpa [G] using (mem_edgeSet_graph x₀ ((edgeEquiv n).symm i)).1 hmemG
          exact mem_filter.2 ⟨mem_univ i, hbit⟩
        · let j₀ := edgeEquiv n (Graph.edge hw₀_adj.ne)
          have hj₀E : j₀ ∈ E₀ := mem_filter.2 ⟨mem_univ j₀, (graph_adj hw₀_adj.ne).1 hw₀_adj⟩
          have hmem' : j₀ ∈ univ.filter fun i ↦ ofGraph G' i = true := heq ▸ hj₀E
          have hj₀' : ofGraph G' j₀ = true := (mem_filter.1 hmem').2
          have hmem : (Graph.edge hw₀_adj.ne).1 ∈ G'.edgeSet := by
            rw [← graph_ofGraph G', mem_edgeSet_graph]
            exact hj₀'
          have hadj' : G'.Adj v₀ w₀ := hmem
          exact hadj'.2.1 rfl
      exact card_lt_card hssub
    -- Define the substitution map `ψ` producing `G_z` from `z : BitString r`.
    let eI : I ≃ Fin r := I.equivFin
    let ψ : Fin (edgeCount n) → Bool ⊕ Fin r := fun idx ↦
      let e := (edgeEquiv n).symm idx
      if e.1 ∈ G'.edgeSet then .inl true
      else if h : ∃ u : I, ∃ w ∈ N, e.1 = s(u.1, w) then .inr (eI h.choose)
      else .inl false
    -- Characterize adjacency in `graph (substInput ψ z)`.
    have hGz_adj (z : BitString r) (a b : Fin n) :
        (graph (substInput ψ z)).Adj a b ↔
          G'.Adj a b ∨
            (∃ ha : a ∈ I, b ∈ N ∧ z (eI ⟨a, ha⟩) = true) ∨
            (∃ hb : b ∈ I, a ∈ N ∧ z (eI ⟨b, hb⟩) = true) := by
      by_cases hab : a = b
      · subst hab
        simp only [SimpleGraph.irrefl, false_iff, not_or, not_exists, not_and]
        exact ⟨not_false, fun ha haN _ ↦ disjoint_left.1 hI_disj_N ha haN,
          fun ha haN _ ↦ disjoint_left.1 hI_disj_N ha haN⟩
      · rw [graph_adj hab]
        simp only [substInput_apply, ψ, Equiv.symm_apply_apply]
        by_cases hG' : (Graph.edge hab).1 ∈ G'.edgeSet
        · have hG'adj : G'.Adj a b := hG'
          simp [hG', hG'adj]
        · have hG'nadj : ¬ G'.Adj a b := hG'
          simp only [hG', ↓reduceIte, hG'nadj, false_or]
          by_cases hex : ∃ u : I, ∃ w ∈ N, (Graph.edge hab).1 = s(u.1, w)
          · simp only [hex, ↓reduceDIte]
            obtain ⟨w, hwN, heq⟩ := hex.choose_spec
            have heq' : s(a, b) = s(hex.choose.1, w) := heq
            rcases Sym2.eq_iff.1 heq' with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
            · have haI : a ∈ I := ha_eq ▸ hex.choose.2
              have hbN : b ∈ N := hb_eq ▸ hwN
              have hbI : b ∉ I := fun hbI ↦ disjoint_left.1 hI_disj_N hbI hbN
              have hsub : (⟨a, haI⟩ : I) = hex.choose := Subtype.ext ha_eq
              exact ⟨fun hz ↦ Or.inl ⟨haI, hbN, hsub.symm ▸ hz⟩, by
                rintro (⟨_, _, hz⟩ | ⟨hb, _, _⟩)
                · exact hsub ▸ hz
                · exact absurd hb hbI⟩
            · have hbI : b ∈ I := hb_eq ▸ hex.choose.2
              have haN : a ∈ N := ha_eq ▸ hwN
              have haI : a ∉ I := fun haI ↦ disjoint_left.1 hI_disj_N haI haN
              have hsub : (⟨b, hbI⟩ : I) = hex.choose := Subtype.ext hb_eq
              exact ⟨fun hz ↦ Or.inr ⟨hbI, haN, hsub.symm ▸ hz⟩, by
                rintro (⟨ha, _, _⟩ | ⟨_, _, hz⟩)
                · exact absurd ha haI
                · exact hsub ▸ hz⟩
          · simp only [hex, ↓reduceDIte, Bool.false_eq_true, false_iff, not_or, not_exists,
              not_and]
            refine ⟨fun ha hbN _ ↦ hex ⟨⟨a, ha⟩, b, hbN, rfl⟩,
              fun hb haN _ ↦ hex ⟨⟨b, hb⟩, a, haN, Sym2.eq_swap⟩⟩
    let f : BooleanFunction r := P ∘ substInput ψ
    -- Step 2a: `f` is non-constant (`f 0 = false`, `f (e_{v₀}) = true`).
    have hf0 : f (fun _ ↦ false) = false := by
      have hg : graph (substInput ψ (fun _ ↦ false)) = G' := by
        ext a b
        rw [hGz_adj]
        simp
      have hx : substInput ψ (fun _ ↦ false) = ofGraph G' := by
        rw [← hg, ofGraph_graph]
      simpa [f, hx] using hG'_false
    have hf1 : f (Function.update (fun _ ↦ false) (eI ⟨v₀, hv₀_in_I⟩) true) = true := by
      let z₁ : BitString r := Function.update (fun _ ↦ false) (eI ⟨v₀, hv₀_in_I⟩) true
      have hg : graph (substInput ψ z₁) = G := by
        ext a b
        rw [hGz_adj]
        constructor
        · rintro (⟨h1, _, _⟩ | ⟨ha, hbN, hz⟩ | ⟨hb, haN, hz⟩)
          · exact h1
          · have ha0 : a = v₀ := by
              have hne : eI ⟨a, ha⟩ = eI ⟨v₀, hv₀_in_I⟩ := by
                by_contra hne
                simp [z₁, hne] at hz
              exact congrArg Subtype.val (eI.injective hne)
            subst ha0
            exact (mem_filter.1 hbN).2
          · have hb0 : b = v₀ := by
              have hne : eI ⟨b, hb⟩ = eI ⟨v₀, hv₀_in_I⟩ := by
                by_contra hne
                simp [z₁, hne] at hz
              exact congrArg Subtype.val (eI.injective hne)
            subst hb0
            exact (mem_filter.1 haN).2.symm
        · intro hab
          by_cases ha : a = v₀
          · subst ha
            refine Or.inr (Or.inl ⟨hv₀_in_I, mem_filter.2 ⟨mem_univ b, hab⟩, ?_⟩)
            simp [z₁]
          · by_cases hb : b = v₀
            · subst hb
              refine Or.inr (Or.inr ⟨hv₀_in_I, mem_filter.2 ⟨mem_univ a, hab.symm⟩, ?_⟩)
              simp [z₁]
            · exact Or.inl ⟨hab, ha, hb⟩
      have hx : substInput ψ z₁ = x₀ := graph_injective hg
      simpa [f, z₁, hx] using hx₀
    have hf_nc : ¬ Function.IsConst f := fun h ↦
      Bool.false_ne_true (hf0.symm.trans ((h _ _).trans hf1))
    -- Step 2b: `f` is symmetric (permutations of `I` induce graph isomorphisms).
    have hf_sym : f.IsSymmetric := by
      intro z z' hwt
      obtain ⟨σ, hσ⟩ := exists_perm_of_weight_eq hwt
      let πFun : Fin n → Fin n := fun v ↦
        if hv : v ∈ I then (eI.symm (σ (eI ⟨v, hv⟩))).1 else v
      let πInv : Fin n → Fin n := fun v ↦
        if hv : v ∈ I then (eI.symm (σ.symm (eI ⟨v, hv⟩))).1 else v
      let π : Equiv.Perm (Fin n) :=
        ⟨πFun, πInv,
         fun v ↦ by
           by_cases hv : v ∈ I
           · have h1 : πFun v = (eI.symm (σ (eI ⟨v, hv⟩))).1 := by simp [πFun, hv]
             rw [h1]
             have hmem : (eI.symm (σ (eI ⟨v, hv⟩))).1 ∈ I := (eI.symm _).2
             have h2 : πInv (eI.symm (σ (eI ⟨v, hv⟩))).1 =
                 (eI.symm (σ.symm (eI ⟨(eI.symm (σ (eI ⟨v, hv⟩))).1, hmem⟩))).1 := by
               simp [πInv, hmem]
             rw [h2, Subtype.coe_eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
               Equiv.symm_apply_apply]
           · simp only [πFun, πInv, hv, ↓reduceDIte],
         fun v ↦ by
           by_cases hv : v ∈ I
           · have h1 : πInv v = (eI.symm (σ.symm (eI ⟨v, hv⟩))).1 := by simp [πInv, hv]
             rw [h1]
             have hmem : (eI.symm (σ.symm (eI ⟨v, hv⟩))).1 ∈ I := (eI.symm _).2
             have h2 : πFun (eI.symm (σ.symm (eI ⟨v, hv⟩))).1 =
                 (eI.symm (σ (eI ⟨(eI.symm (σ.symm (eI ⟨v, hv⟩))).1, hmem⟩))).1 := by
               simp [πFun, hmem]
             rw [h2, Subtype.coe_eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
               Equiv.symm_apply_apply]
           · simp only [πFun, πInv, hv, ↓reduceDIte]⟩
      have hπ_in (v : Fin n) (hv : v ∈ I) :
          π v = (eI.symm (σ (eI ⟨v, hv⟩))).1 := by
        simp only [π, πFun, Equiv.coe_fn_mk, hv, ↓reduceDIte]
      have hπ_out (v : Fin n) (hv : v ∉ I) : π v = v := by
        simp only [π, πFun, Equiv.coe_fn_mk, hv, ↓reduceDIte]
      have hπ_mem (v : Fin n) : π v ∈ I ↔ v ∈ I := by
        by_cases hv : v ∈ I
        · simp [hv, hπ_in v hv]
        · simp [hv, hπ_out v hv]
      have hπ_eI (v : Fin n) (hv : v ∈ I) :
          eI ⟨π v, (hπ_mem v).2 hv⟩ = σ (eI ⟨v, hv⟩) := by
        apply eI.symm.injective
        apply Subtype.ext
        simp [hπ_in v hv]
      have hiso : graph (substInput ψ z) ≃g graph (substInput ψ z') :=
        { toEquiv := π
          map_rel_iff' := by
            intro a b
            rw [hGz_adj, hGz_adj]
            have hG'_iff : G'.Adj (π a) (π b) ↔ G'.Adj a b := by
              constructor
              · intro h
                obtain ⟨haI, hbI⟩ := hG'_not_I (π a) (π b) h
                have ha' : a ∉ I := mt (hπ_mem a).2 haI
                have hb' : b ∉ I := mt (hπ_mem b).2 hbI
                rwa [hπ_out a ha', hπ_out b hb'] at h
              · intro h
                obtain ⟨haI, hbI⟩ := hG'_not_I a b h
                rwa [hπ_out a haI, hπ_out b hbI]
            have hN_iff (v : Fin n) : π v ∈ N ↔ v ∈ N := by
              constructor
              · intro h
                have hnot : π v ∉ I := fun hI ↦ disjoint_left.1 hI_disj_N hI h
                have hnot' : v ∉ I := mt (hπ_mem v).2 hnot
                rwa [hπ_out v hnot'] at h
              · intro h
                have hnot : v ∉ I := fun hI ↦ disjoint_left.1 hI_disj_N hI h
                rwa [hπ_out v hnot]
            have hleft :
                (∃ ha : π a ∈ I, π b ∈ N ∧ z' (eI ⟨π a, ha⟩) = true) ↔
                (∃ ha : a ∈ I, b ∈ N ∧ z (eI ⟨a, ha⟩) = true) := by
              constructor
              · rintro ⟨ha, hbN, hz'⟩
                have ha' : a ∈ I := (hπ_mem a).1 ha
                refine ⟨ha', (hN_iff b).1 hbN, ?_⟩
                rw [hπ_eI a ha', hσ] at hz'
                exact hz'
              · rintro ⟨ha, hbN, hz⟩
                refine ⟨(hπ_mem a).2 ha, (hN_iff b).2 hbN, ?_⟩
                rw [hπ_eI a ha, hσ]
                exact hz
            have hright :
                (∃ hb : π b ∈ I, π a ∈ N ∧ z' (eI ⟨π b, hb⟩) = true) ↔
                (∃ hb : b ∈ I, a ∈ N ∧ z (eI ⟨b, hb⟩) = true) := by
              constructor
              · rintro ⟨hb, haN, hz'⟩
                have hb' : b ∈ I := (hπ_mem b).1 hb
                refine ⟨hb', (hN_iff a).1 haN, ?_⟩
                rw [hπ_eI b hb', hσ] at hz'
                exact hz'
              · rintro ⟨hb, haN, hz⟩
                refine ⟨(hπ_mem b).2 hb, (hN_iff a).2 haN, ?_⟩
                rw [hπ_eI b hb, hσ]
                exact hz
            simp only [hG'_iff, hleft, hright] }
      exact hP _ _ ⟨hiso⟩
    -- Step 2c: Conclude linear lower bounds from `Symmetric.lean` and monotonicity under `ψ`.
    have hbs_f : r + 1 ≤ 2 * blockSensitivity f := by
      have := ceil_half_succ_le_blockSensitivity_of_isSymmetric hf_sym hf_nc
      omega
    have hdeg_f : r + 1 ≤ 2 * degree f := succ_le_two_mul_degree_of_isSymmetric hf_sym hf_nc
    have hbs_le : blockSensitivity f ≤ blockSensitivity P := blockSensitivity_comp_substInput_le P ψ
    have hdeg_le : degree f ≤ degree P := degree_comp_substInput_le P ψ
    have hr_ge : n + 2 ≤ 2 * r := by omega
    omega

/-- **Lemma `lemma:graph_key`**: for any non-trivial (non-constant) graph property `P` on `n`
vertices, both `bs(P)` and `deg(P)` are linear in `n`: specifically `n ≤ 4 * bs(P)` and
`n ≤ 4 * deg(P)`. -/
theorem lemma_graph_key {n : ℕ} {P : BooleanFunction (edgeCount n)}
    (hP : IsGraphProperty P) (hnc : ¬ Function.IsConst P) :
    n ≤ 4 * blockSensitivity P ∧ n ≤ 4 * degree P := by
  cases h0 : P (fun _ ↦ false) with
  | false => exact lemma_graph_key_of_false hP hnc h0
  | true =>
    have hnc' : ¬ Function.IsConst (fun x ↦ !P x) := fun h ↦
      hnc fun x y ↦ Bool.not_inj (h x y)
    have hres := lemma_graph_key_of_false (isGraphProperty_not hP) hnc' (by simp [h0])
    rwa [blockSensitivity_not, degree_not] at hres

/-- **Theorem `thm:graph_P`**: for any graph property `P` of graphs on `n` vertices,
`D(P) ≤ 8 * bs(P)^2` and `D(P) ≤ 8 * deg(P)^2`. -/
theorem thm_graph_property {n : ℕ} {P : BooleanFunction (edgeCount n)}
    (hP : IsGraphProperty P) :
    DecisionTree.complexity P ≤ 8 * blockSensitivity P ^ 2 ∧
    DecisionTree.complexity P ≤ 8 * degree P ^ 2 := by
  by_cases hc : Function.IsConst P
  · rw [complexity_eq_zero_iff.2 hc]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · obtain ⟨hbs, hdeg⟩ := lemma_graph_key hP hc
    have hD : DecisionTree.complexity P ≤ n.choose 2 := by
      simpa only [Fintype.card_fin, edgeCount_eq_choose] using DecisionTree.complexity_le_card P
    have hchoose : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have hdiv := Nat.mul_div_le (n * (n - 1)) 2
      have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    constructor
    · have hsq : n * n ≤ 16 * blockSensitivity P ^ 2 := by
        have := Nat.mul_le_mul hbs hbs
        nlinarith
      omega
    · have hsq : n * n ≤ 16 * degree P ^ 2 := by
        have := Nat.mul_le_mul hdeg hdeg
        nlinarith
      omega

/-! ### Non-vacuity witness: graph connectivity -/

/-- Graph connectivity is a graph property. -/
theorem isGraphProperty_connectivity (n : ℕ) : IsGraphProperty (Graph.connectivity n) := by
  intro x y ⟨e⟩
  rw [Bool.eq_iff_iff, connectivity_eq_true, connectivity_eq_true]
  exact ⟨fun h ↦ e.connected_iff.1 h, fun h ↦ e.connected_iff.2 h⟩

/-- Graph connectivity on `4` vertices is non-constant, witnessing joint non-vacuity of
`lemma_graph_key` and `thm_graph_property` on a non-degenerate graph property. -/
theorem not_isConst_connectivity_four : ¬ Function.IsConst (Graph.connectivity 4) := by
  intro h
  have h1 : Graph.connectivity 4 (fun _ ↦ true) = true := by
    rw [connectivity_eq_true, graph_true]
    exact SimpleGraph.connected_top
  have h0 : Graph.connectivity 4 (fun _ ↦ false) = false := by
    rw [Bool.eq_false_iff, ne_eq, connectivity_eq_true, graph_false]
    intro hc
    have hreach := hc.preconnected (0 : Fin 4) (1 : Fin 4)
    rcases hreach with ⟨w⟩
    cases w with
    | cons hadj _ => exact hadj
  exact Bool.false_ne_true (h0.symm.trans ((h _ _).trans h1))

end Papers.arxiv_2209_08042
