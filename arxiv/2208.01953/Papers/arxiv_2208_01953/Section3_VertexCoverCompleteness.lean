module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01953.Section3_VertexCoverChecker

import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import Papers.arxiv_2208_01953.Section2_Reductions
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 3: Completeness of the Vertex-Cover FPT Checker

Proves `vcCheckMask_complete`: whenever `C` is a duplicate-free vertex cover of `G.induced` and
`(G, k) ∈ MaxMinFVS`, there exists a bitmask `mask < 2 ^ vcTotalBits C.length` accepted by
`vcCheckMask G C k mask`.

## Main results

* `Papers.arxiv_2208_01953.vcCheckMask_complete`: completeness of the Section 3 bitmask verifier.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity

/-! ### Acyclic parent-pointer orientation and leaf-invariant reachability -/

section CompletenessHelpers

/-- Every acyclic simple graph on a finite vertex type admits a parent map `par : V → Option V`
such that `par u = some v → G.Adj u v` and every edge `{u, v}` is oriented in at least one
direction. -/
private lemma exists_parent_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ par : V → Option V,
      (∀ u v, par u = some v → G.Adj u v) ∧
      (∀ u v, G.Adj u v → par u = some v ∨ par v = some u) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hmain : ∀ (n : ℕ) (A : Finset V), A.card = n →
      ∃ par : V → Option V,
        (∀ u ∈ A, ∀ v, par u = some v → v ∈ A ∧ G.Adj u v) ∧
        (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → par u = some v ∨ par v = some u) := by
    intro n
    induction n with
    | zero =>
      intro A hA
      have hAe : A = ∅ := Finset.card_eq_zero.mp hA
      subst hAe
      exact ⟨fun _ => none, fun _ hu => (Finset.notMem_empty _ hu).elim,
        fun _ hu => (Finset.notMem_empty _ hu).elim⟩
    | succ n ih =>
      intro A hA
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have : Nonempty {v : V // v ∈ (A : Set V)} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hGA : (G.induce (A : Set V)).IsAcyclic :=
        hG.embedding (SimpleGraph.Embedding.induce (A : Set V))
      obtain ⟨⟨u, huA⟩, hdeg⟩ := hGA.exists_degree_le_one
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      have huA' : u ∈ A := huA
      have hcard_er : (A.erase u).card = n := by
        rw [Finset.card_erase_of_mem huA', hA]; omega
      obtain ⟨par', hpar'_adj, hpar'_cov⟩ := ih (A.erase u) hcard_er
      let nbrs : Finset V := (A.erase u).filter fun v => G.Adj u v
      have hnbrs_le : nbrs.card ≤ 1 := by
        have hbij : nbrs.card ≤ ((G.induce (A : Set V)).neighborFinset ⟨u, huA⟩).card := by
          refine Finset.card_le_card_of_injOn
            (fun v => if hv : v ∈ A then (⟨v, hv⟩ : {x // x ∈ (A : Set V)}) else ⟨u, huA⟩)
            (fun v hv => ?_) (fun v1 hv1 v2 hv2 heq => ?_)
          · have hv' := Finset.mem_filter.mp hv
            have hvA : v ∈ A := Finset.mem_of_mem_erase hv'.1
            simp only [hvA, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
            exact hv'.2
          · have hv1A : v1 ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hv1).1
            have hv2A : v2 ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hv2).1
            simp only [hv1A, hv2A, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq
        exact hbij.trans hdeg
      let uPar : Option V := if h : nbrs.Nonempty then some h.choose else none
      let par : V → Option V := fun x => if x = u then uPar else par' x
      refine ⟨par, ?_, ?_⟩
      · intro x hx v hp
        dsimp only [par] at hp
        split_ifs at hp with hxu
        · subst hxu
          dsimp only [uPar] at hp
          split_ifs at hp with hne_n
          have hv_eq : hne_n.choose = v := Option.some.inj hp
          subst hv_eq
          have hm := Finset.mem_filter.mp hne_n.choose_spec
          exact ⟨Finset.mem_of_mem_erase hm.1, hm.2⟩
        · have hx_er : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
          obtain ⟨hv_er, hadj⟩ := hpar'_adj x hx_er v hp
          exact ⟨Finset.mem_of_mem_erase hv_er, hadj⟩
      · intro x hx y hy hxy
        by_cases hxu : x = u
        · subst hxu
          have hy_ne : y ≠ x := hxy.ne.symm
          have hy_n : y ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne, hy⟩, hxy⟩
          have hne_n : nbrs.Nonempty := ⟨y, hy_n⟩
          have hchoose_eq : hne_n.choose = y :=
            Finset.card_le_one.mp hnbrs_le _ hne_n.choose_spec _ hy_n
          left
          simp only [par, ↓reduceIte, uPar, hne_n, ↓reduceDIte, hchoose_eq]
        · by_cases hyu : y = u
          · subst hyu
            have hx_ne : x ≠ y := hxy.ne
            have hx_n : x ∈ nbrs :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne, hx⟩, hxy.symm⟩
            have hne_n : nbrs.Nonempty := ⟨x, hx_n⟩
            have hchoose_eq : hne_n.choose = x :=
              Finset.card_le_one.mp hnbrs_le _ hne_n.choose_spec _ hx_n
            right
            simp only [par, ↓reduceIte, uPar, hne_n, ↓reduceDIte, hchoose_eq]
          · have hx_er : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
            have hy_er : y ∈ A.erase u := Finset.mem_erase.mpr ⟨hyu, hy⟩
            simpa only [par, hxu, hyu, ↓reduceIte] using hpar'_cov x hx_er y hy_er hxy
  obtain ⟨par, hadj, hcov⟩ := hmain (Fintype.card V) Finset.univ rfl
  exact ⟨par, fun u v h => (hadj u (Finset.mem_univ u) v h).2,
    fun u v h => hcov u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩

/-- Removing an independent set `B` of vertices each having at most one neighbor in `A` preserves
reachability between vertices of `A`. -/
private lemma reachable_induce_of_deg_le_one {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hAB : Disjoint A B)
    (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hB_deg : ∀ u ∈ B, ∀ x ∈ A, ∀ y ∈ A, G.Adj u x → G.Adj u y → x = y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hr : (G.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩) :
    (G.induce A).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hallA : ∀ w ∈ p.support, w.1 ∈ A := by
    intro w hw
    rcases w.2 with hwA | hwB
    · exact hwA
    · exfalso
      have hw_ne_a : w ≠ ⟨a, Or.inl ha⟩ := fun h =>
        Set.disjoint_left.mp hAB ha (by cases h; exact hwB)
      have hw_ne_b : w ≠ ⟨b, Or.inl hb⟩ := fun h =>
        Set.disjoint_left.mp hAB hb (by cases h; exact hwB)
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hw
      have hsup_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
      have hi_le : i ≤ p.length := by omega
      have hw_get : p.getVert i = w := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem p hi_le] at hi_eq
        exact hi_eq
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        rw [SimpleGraph.Walk.getVert_zero] at hw_get
        exact hw_ne_a hw_get.symm
      have hi_lt : i < p.length := by
        by_contra hge
        have hil : i = p.length := by omega
        subst hil
        rw [SimpleGraph.Walk.getVert_length] at hw_get
        exact hw_ne_b hw_get.symm
      have hadj_prev : G.Adj w.1 (p.getVert (i - 1)).1 := by
        have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub, hw_get] at h1
        exact h1.symm
      have hadj_next : G.Adj w.1 (p.getVert (i + 1)).1 := by
        have h1 := p.adj_getVert_succ (i := i) hi_lt
        rw [hw_get] at h1
        exact h1
      have hprev_A : (p.getVert (i - 1)).1 ∈ A :=
        (p.getVert (i - 1)).2.resolve_right fun hB => hB_indep w.1 hwB _ hB hadj_prev
      have hnext_A : (p.getVert (i + 1)).1 ∈ A :=
        (p.getVert (i + 1)).2.resolve_right fun hB => hB_indep w.1 hwB _ hB hadj_next
      have heq_val : (p.getVert (i - 1)).1 = (p.getVert (i + 1)).1 :=
        hB_deg w.1 hwB _ hprev_A _ hnext_A hadj_prev hadj_next
      have heq_sub : p.getVert (i - 1) = p.getVert (i + 1) := Subtype.ext heq_val
      have hidx_eq := hp.getVert_injOn (by omega : i - 1 ≤ p.length)
        (by omega : i + 1 ≤ p.length) heq_sub
      omega
  have hlift : ∀ {u v : {x // x ∈ A ∪ B}} (q : (G.induce (A ∪ B)).Walk u v),
      (∀ w ∈ q.support, w.1 ∈ A) →
      ∀ (huA : u.1 ∈ A) (hvA : v.1 ∈ A), (G.induce A).Reachable ⟨u.1, huA⟩ ⟨v.1, hvA⟩ := by
    intro u v q
    induction q with
    | @nil u0 =>
      intro _ huA _
      exact SimpleGraph.Reachable.refl (⟨u0.1, huA⟩ : {x // x ∈ A})
    | @cons u1 v1 w1 hadj q1 ih =>
      intro hsup huA hwA
      have hvA : v1.1 ∈ A := hsup v1 (by simp)
      have hadjA : (G.induce A).Adj ⟨u1.1, huA⟩ ⟨v1.1, hvA⟩ := hadj
      exact hadjA.reachable.trans (ih (fun x hx => hsup x (by simp [hx])) hvA hwA)
  exact hlift p hallA ha hb

end CompletenessHelpers

/-! ### Completeness of `vcCheckMask` -/

section CheckerCompleteness

/-- Stage 1 of completeness: build the partial bitmask `m0` encoding `(C_in, C_out, s, par)` and
prove acyclicity of `F0`, inclusion `Must0 ⊆ Z2_list`, exact `C_out`-adjacency, and private-cycle
witness choices for every `C_in[i]`. -/
private lemma vcCheckMask_build_m0 {G : Graph} {C : List ℕ}
    (hC_nd : C.Nodup) (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hC_vc : G.induced.IsVertexCover {v : {u // u ∈ G.vertices} | v.1 ∈ C})
    {k : ℕ} (hx : (⟨G, k⟩ : MaxMinFVSInstance) ∈ MaxMinFVS) :
    ∃ (m0 : ℕ) (Z2_list : List ℕ),
      let C_in0 := maskSubset C m0 0
      let C_out0 := maskSubsetCompl C m0 0
      let r := C_out0.length
      let s := Z2_list.length
      let F0 := vcAbstractGraph G C m0
      let Must0 := vcMustVerts G C m0
      m0 < 2 ^ (C.length + (1 + 2 * C.length) * vcBitWidth C.length) ∧
      Z2_list.Sublist (highDegIndep G C C_out0) ∧
      Z2_list.Nodup ∧
      s ≤ r ∧
      k + s ≤ C_in0.length + (highDegIndep G C C_out0).length ∧
      vcSlotCount C.length m0 = s ∧
      isAcyclicBool F0 (List.range (r + s)) = true ∧
      (∀ u ∈ Must0, u ∈ Z2_list) ∧
      Must0.length ≤ s ∧
      (∀ (j : ℕ) (hj : j < s) (a : ℕ) (ha : a < r),
        G.adjBool (Z2_list[j]'hj) (C_out0[a]'ha) = true ↔
          vcSlotPar C.length m0 (r + j) = a ∨ vcSlotPar C.length m0 a = r + j) ∧
      (∀ i : ℕ, ∃ j1 j2 : ℕ, j1 ≤ s ∧ j2 ≤ s ∧
        (i < C_in0.length →
          ((vcHasFixedCycle G C m0 (C_in0.getD i 0) = true ∧ j1 = s ∧ j2 = s) ∨
           (j1 < s ∧ j2 = s ∧
             G.adjBool (Z2_list.getD j1 0) (C_in0.getD i 0) = true ∧
             (vcFixedAnchors G C m0).any (fun p => G.adjBool (C_in0.getD i 0) p.1 &&
               reachableBool F0 (List.range (r + s)) p.2 (r + j1)) = true) ∨
           (j1 < s ∧ j2 < s ∧ j1 ≠ j2 ∧
             G.adjBool (Z2_list.getD j1 0) (C_in0.getD i 0) = true ∧
             G.adjBool (Z2_list.getD j2 0) (C_in0.getD i 0) = true ∧
             reachableBool F0 (List.range (r + s)) (r + j1) (r + j2) = true)))) := by
  classical
  obtain ⟨S, hS_min, hk_le_S⟩ := mem_MaxMinFVS_iff.mp hx
  dsimp only at S hS_min hk_le_S
  have hSc_acyc : (G.induced.induce (S : Set {u // u ∈ G.vertices})ᶜ).IsAcyclic :=
    SimpleGraph.isFeedbackVertexSet_iff.mp (isMinimalFeedbackVertexSet_iff.mp hS_min).1
  let t : ℕ := C.length
  let w : ℕ := vcBitWidth t
  have hw_pos : 1 ≤ w := vcBitWidth_pos t
  have h2t1_lt : 2 * t + 1 < 2 ^ w := lt_two_pow_vcBitWidth t
  -- Step 1: Partition `C` into `C_in0 = S ∩ C` and `C_out0 = C \ S`.
  let fC : ℕ → Bool := fun i =>
    if hi : i < t then decide ((⟨C[i], hCV _ (List.getElem_mem hi)⟩ :
      {u // u ∈ G.vertices}) ∈ S)
    else false
  obtain ⟨mC, hmC_lt, hmC_bits⟩ := exists_nat_testBit_eq t fC
  let C_in0 : List ℕ := maskSubset C mC 0
  let C_out0 : List ℕ := maskSubsetCompl C mC 0
  let r : ℕ := C_out0.length
  have hCin0_sub : C_in0.Sublist C := maskSubset_sublist C mC 0
  have hCout0_sub : C_out0.Sublist C := maskSubsetCompl_sublist C mC 0
  have hCin0_nd : C_in0.Nodup := hC_nd.sublist hCin0_sub
  have hCout0_nd : C_out0.Nodup := hC_nd.sublist hCout0_sub
  have hr_le_t : r ≤ t := hCout0_sub.length_le
  have hCin0_mem : ∀ v, v ∈ C_in0 ↔
      ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {u // u ∈ G.vertices}) ∈ S ∧ v ∈ C := by
    intro v
    rw [mem_maskSubset_iff mC 0 v]
    constructor
    · rintro ⟨j, hj, rfl, htb⟩
      rw [zero_add, hmC_bits j hj] at htb
      have hjt : j < t := hj
      simp only [fC, hjt, ↓reduceDIte, decide_eq_true_eq] at htb
      exact ⟨hCV _ (List.getElem_mem hj), htb, List.getElem_mem hj⟩
    · rintro ⟨hv, hvS, hvC⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvC
      refine ⟨j, hj, hget, ?_⟩
      rw [zero_add, hmC_bits j hj]
      have hjt : j < t := hj
      simp only [fC, hjt, ↓reduceDIte, decide_eq_true_eq]
      exact (Subtype.ext hget : (⟨C[j], _⟩ : {u // u ∈ G.vertices}) = ⟨v, hv⟩) ▸ hvS
  have hCout0_mem : ∀ v, v ∈ C_out0 ↔
      ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {u // u ∈ G.vertices}) ∉ S ∧ v ∈ C := by
    intro v
    rw [mem_maskSubsetCompl_iff mC 0 v]
    constructor
    · rintro ⟨j, hj, rfl, htb⟩
      rw [zero_add, hmC_bits j hj] at htb
      have hjt : j < t := hj
      simp only [fC, hjt, ↓reduceDIte, decide_eq_false_iff_not] at htb
      exact ⟨hCV _ (List.getElem_mem hj), htb, List.getElem_mem hj⟩
    · rintro ⟨hv, hvS, hvC⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvC
      refine ⟨j, hj, hget, ?_⟩
      rw [zero_add, hmC_bits j hj]
      have hjt : j < t := hj
      simp only [fC, hjt, ↓reduceDIte, decide_eq_false_iff_not]
      intro hmem
      exact hvS ((Subtype.ext hget.symm : (⟨v, hv⟩ : {u // u ∈ G.vertices}) = ⟨C[j], _⟩) ▸ hmem)
  -- Step 2: Classify `I0`, `I2`, and `Z2_list = I2 \ S`; prove `s = |Z2_list| ≤ r`.
  let I0 : List ℕ := lowDegIndep G C C_out0
  let I2 : List ℕ := highDegIndep G C C_out0
  have hI2_nd : I2.Nodup := highDegIndep_nodup G C C_out0
  have hS_sub_I2 : ∀ v : {u // u ∈ G.vertices}, v ∈ S → v.1 ∉ C → v.1 ∈ I2 := by
    intro v hvS hvC
    rw [mem_highDegIndep_iff]
    refine ⟨v.2, hvC, ?_⟩
    by_contra hlt2; push Not at hlt2
    have hnotS : v ∉ (S : Set {u // u ∈ G.vertices}) := by
      refine reduction_emmfvs_4_repaired (G := G.induced)
        (C := {u : {w // w ∈ G.vertices} | u.1 ∈ C})
        (C_in := {u : {w // w ∈ G.vertices} | u.1 ∈ C_in0})
        (C_out := {u : {w // w ∈ G.vertices} | u.1 ∈ C_out0})
        hC_vc ?_ hS_min ?_ hvC ?_
      · ext u; simp only [Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim (fun h1 => hCin0_sub.subset h1) (fun h2 => hCout0_sub.subset h2),
          mem_maskSubset_or_compl mC 0 u.1⟩
      · ext u; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq]
        change (u ∈ S ∧ u.1 ∈ C) ↔ u.1 ∈ C_in0
        rw [hCin0_mem]
        exact ⟨fun ⟨h1, h2⟩ => ⟨u.2, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      · intro x hx y hy hvx hvy
        by_contra hne
        have hpair : ({x.1, y.1} : Finset ℕ) ⊆
            (C_out0.filter fun c => G.adjBool v.1 c).toFinset := by
          intro c hc
          rw [List.mem_toFinset, List.mem_filter]
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ⟨hx, (G.adjBool_eq_true_iff v.1 x.1).mpr hvx⟩
          · rw [Finset.mem_singleton.mp hc']
            exact ⟨hy, (G.adjBool_eq_true_iff v.1 y.1).mpr hvy⟩
        have hcard := Finset.card_le_card hpair
        rw [Finset.card_pair (fun h => hne (Subtype.ext h))] at hcard
        have := hcard.trans (List.toFinset_card_le _)
        omega
    exact hnotS hvS
  let Z2_list : List ℕ := I2.filter fun u =>
    !decide (∃ hu : u ∈ G.vertices, (⟨u, hu⟩ : {v // v ∈ G.vertices}) ∈ S)
  let s : ℕ := Z2_list.length
  have hZ2_sub : Z2_list.Sublist I2 := List.filter_sublist
  have hZ2_nd : Z2_list.Nodup := hI2_nd.sublist hZ2_sub
  have hs_le_I2 : s ≤ I2.length := hZ2_sub.length_le
  have hZ2_mem : ∀ u, u ∈ Z2_list ↔
      u ∈ I2 ∧ ∀ hu : u ∈ G.vertices, (⟨u, hu⟩ : {v // v ∈ G.vertices}) ∉ S := by
    intro u
    simp only [Z2_list, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
  have hs_le_r : s ≤ r := by
    let Cout_fin : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun u => u.1 ∈ C_out0
    let Z2_fin : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun u => u.1 ∈ Z2_list
    have hdisj : Disjoint Cout_fin Z2_fin := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have h1' : u.1 ∈ C_out0 := (Finset.mem_filter.mp h1).2
      have h2' : u.1 ∈ I2 := hZ2_sub.subset (Finset.mem_filter.mp h2).2
      exact (mem_highDegIndep_iff.mp h2').2.1 (hCout0_sub.subset h1')
    have hsub_Sc : ((Cout_fin ∪ Z2_fin : Finset {u // u ∈ G.vertices}) : Set _) ⊆
        (S : Set {u // u ∈ G.vertices})ᶜ := by
      intro u hu huS
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h1 | h2
      · exact ((hCout0_mem u.1).mp (Finset.mem_filter.mp h1).2).2.1 huS
      · exact ((hZ2_mem u.1).mp (Finset.mem_filter.mp h2).2).2 u.2 huS
    have hCZ_acyc :
        (G.induced.induce ((Cout_fin ∪ Z2_fin : Finset _) : Set _)).IsAcyclic :=
      hSc_acyc.embedding (G.induced.induceHomOfLE hsub_Sc)
    have hZ2_le : Z2_fin.card ≤ Cout_fin.card := by
      refine card_indep_deg_ge_two_le_acyclic hdisj hCZ_acyc fun z hz => ?_
      have hz_I2 : z.1 ∈ I2 := hZ2_sub.subset (Finset.mem_filter.mp hz).2
      have hdeg2 := (mem_highDegIndep_iff.mp hz_I2).2.2
      have hflt_nd : (C_out0.filter fun c => G.adjBool z.1 c).Nodup := hCout0_nd.filter _
      have hbij : (C_out0.filter fun c => G.adjBool z.1 c).toFinset.card =
          (Cout_fin.filter fun c => G.induced.Adj z c).card := by
        refine Finset.card_bij
          (fun c hc => ⟨c, hCV c (hCout0_sub.subset (List.mem_filter.mp
            (List.mem_toFinset.mp hc)).1)⟩) ?_ ?_ ?_
        · intro c hc
          have hc' := List.mem_filter.mp (List.mem_toFinset.mp hc)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.1⟩,
            (G.adjBool_eq_true_iff z.1 c).mp hc'.2⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          exact ⟨c.1, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc'.1).2, (G.adjBool_eq_true_iff z.1 c.1).mpr hc'.2⟩),
            Subtype.ext rfl⟩
      rw [← hbij, List.toFinset_card_of_nodup hflt_nd]
      exact hdeg2
    have hCout_card : Cout_fin.card = r := by
      change Cout_fin.card = C_out0.length
      rw [← List.toFinset_card_of_nodup hCout0_nd]
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun c hc => ?_)
      have hc' := List.mem_toFinset.mp hc
      exact ⟨⟨c, hCV c (hCout0_sub.subset hc')⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩
    have hZ2_card : Z2_fin.card = s := by
      change Z2_fin.card = Z2_list.length
      rw [← List.toFinset_card_of_nodup hZ2_nd]
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
      have hz' := List.mem_toFinset.mp hz
      exact ⟨⟨z, (mem_highDegIndep_iff.mp (hZ2_sub.subset hz')).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩, rfl⟩
    omega
  have hk_add_s_le : k + s ≤ C_in0.length + I2.length := by
    let SCin : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun u => u.1 ∈ C_in0
    let SI2 : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun u => u.1 ∈ I2
    let SZ2 : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun u => u.1 ∈ Z2_list
    have hSCin_card : SCin.card = C_in0.length := by
      rw [← List.toFinset_card_of_nodup hCin0_nd]
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun c hc => ?_)
      have hc' := List.mem_toFinset.mp hc
      exact ⟨⟨c, hCV c (hCin0_sub.subset hc')⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩
    have hSI2_card : SI2.card = I2.length := by
      rw [← List.toFinset_card_of_nodup hI2_nd]
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ?_)
      have hu' := List.mem_toFinset.mp hu
      exact ⟨⟨u, (mem_highDegIndep_iff.mp hu').1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, rfl⟩
    have hSZ2_card : SZ2.card = s := by
      change SZ2.card = Z2_list.length
      rw [← List.toFinset_card_of_nodup hZ2_nd]
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
      have hz' := List.mem_toFinset.mp hz
      exact ⟨⟨z, (mem_highDegIndep_iff.mp (hZ2_sub.subset hz')).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩, rfl⟩
    have hSZ2_sub : SZ2 ⊆ SI2 := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ2_sub.subset (Finset.mem_filter.mp hu).2⟩
    have hdisj : Disjoint SCin (SI2 \ SZ2) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (mem_highDegIndep_iff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2).2.1
        (hCin0_sub.subset (Finset.mem_filter.mp h1).2)
    have hS_eq : S = SCin ∪ (SI2 \ SZ2) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, SCin, SI2, SZ2, Finset.mem_filter,
        Finset.mem_univ, true_and, hCin0_mem, hZ2_mem]
      constructor
      · intro huS
        by_cases huC : u.1 ∈ C
        · exact Or.inl ⟨u.2, huS, huC⟩
        · exact Or.inr ⟨hS_sub_I2 u huS huC, fun h => h.2 u.2 huS⟩
      · rintro (⟨_, huS, _⟩ | ⟨huI2, hnotZ2⟩)
        · exact huS
        · by_contra huS
          exact hnotZ2 ⟨huI2, fun _ => huS⟩
    have hcard_eq : S.card + s = C_in0.length + I2.length := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSZ2_sub, hSCin_card, hSI2_card, hSZ2_card]
      omega
    omega
  -- Step 3: Build parent-pointer orientation `par0` of `G[C_out0 ∪ Z2_list]` and partial mask `m0`.
  let Aset : Set {u // u ∈ G.vertices} :=
    {u : {v // v ∈ G.vertices} | u.1 ∈ C_out0 ∨ u.1 ∈ Z2_list}
  have hA_sub_Sc : Aset ⊆ (S : Set {u // u ∈ G.vertices})ᶜ := by
    intro u hu huS
    rcases hu with h1 | h2
    · exact ((hCout0_mem u.1).mp h1).2.1 huS
    · exact ((hZ2_mem u.1).mp h2).2 u.2 huS
  let gMap : Fin (r + s) → {u // u ∈ Aset} := fun x =>
    if hx : x.1 < r then
      ⟨⟨C_out0[x.1]'hx, hCV _ (hCout0_sub.subset (List.getElem_mem hx))⟩,
        Or.inl (List.getElem_mem hx)⟩
    else
      let hj : x.1 - r < s := by omega
      ⟨⟨Z2_list[x.1 - r]'hj, (mem_highDegIndep_iff.mp (hZ2_sub.subset (List.getElem_mem hj))).1⟩,
        Or.inr (List.getElem_mem hj)⟩
  have hgMap_inj : Function.Injective gMap := by
    intro x y hxy
    dsimp only [gMap] at hxy
    split_ifs at hxy with hx hy hy
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hCout0_nd).mp (congrArg (fun z => z.1.1) hxy))
    · have hv : C_out0[x.1]'hx = Z2_list[y.1 - r]'(by omega) := congrArg (fun z => z.1.1) hxy
      exact ((mem_highDegIndep_iff.mp (hZ2_sub.subset (List.getElem_mem (by omega)))).2.1
        (hv ▸ hCout0_sub.subset (List.getElem_mem hx))).elim
    · have hv : Z2_list[x.1 - r]'(by omega) = C_out0[y.1]'hy := congrArg (fun z => z.1.1) hxy
      exact ((mem_highDegIndep_iff.mp (hZ2_sub.subset (List.getElem_mem (by omega)))).2.1
        (hv.symm ▸ hCout0_sub.subset (List.getElem_mem hy))).elim
    · have hv : Z2_list[x.1 - r]'(by omega) = Z2_list[y.1 - r]'(by omega) :=
        congrArg (fun z => z.1.1) hxy
      have hsub := (List.Nodup.getElem_inj_iff hZ2_nd).mp hv
      exact Fin.ext (by omega)
  have hgMap_surj : Function.Surjective gMap := by
    rintro ⟨u, hu | hu⟩
    · obtain ⟨a, ha, hget⟩ := List.mem_iff_getElem.mp hu
      have har : a < r := ha
      refine ⟨⟨a, by omega⟩, ?_⟩
      dsimp only [gMap]; simp only [har, ↓reduceDIte]
      exact Subtype.ext (Subtype.ext hget)
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hu
      refine ⟨⟨r + j, by omega⟩, ?_⟩
      dsimp only [gMap]
      have hnot : ¬ (r + j < r) := by omega
      simp only [hnot, ↓reduceDIte]
      apply Subtype.ext; apply Subtype.ext
      have hsub : r + j - r = j := by omega
      simpa [hsub] using hget
  let T0 : SimpleGraph (Fin (r + s)) :=
    { Adj := fun x y => (G.induced.induce Aset).Adj (gMap x) (gMap y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩ }
  let isoT0 : T0 ≃g G.induced.induce Aset :=
    { toEquiv := Equiv.ofBijective gMap ⟨hgMap_inj, hgMap_surj⟩
      map_rel_iff' := Iff.rfl }
  have hT0_acyc : T0.IsAcyclic :=
    isoT0.isAcyclic_iff.mpr (hSc_acyc.embedding (G.induced.induceHomOfLE hA_sub_Sc))
  obtain ⟨parOpt, hpar_adj, hpar_cov⟩ := exists_parent_of_isAcyclic hT0_acyc
  let par0 : ℕ → ℕ := fun a =>
    if ha : a < r + s then
      match parOpt ⟨a, ha⟩ with
      | some v => v.1
      | none => r + s
    else 0
  have hpar0_le : ∀ a, par0 a ≤ 2 * t := by
    have hrs_le : r + s ≤ 2 * t := by omega
    intro a; dsimp only [par0]
    split_ifs with ha
    · cases h : parOpt ⟨a, ha⟩ with
      | none => exact hrs_le
      | some v => exact le_trans (Nat.le_of_lt v.2) hrs_le
    · exact Nat.zero_le _
  -- Pack `fC`, `s`, `par0` into `m0 < 2 ^ A_bits`, where `A_bits = t + (1 + 2 * t) * w`.
  let A_bits : ℕ := t + (1 + 2 * t) * w
  let fBits0 : ℕ → Bool := fun bit =>
    if bit < t then fC bit
    else if bit < t + w then s.testBit (bit - t)
    else
      let d := bit - (t + w)
      (par0 (d / w)).testBit (d % w)
  obtain ⟨m0, hm0_lt, hm0_bits⟩ := exists_nat_testBit_eq A_bits fBits0
  have hm0_C : ∀ i < t, m0.testBit i = fC i := fun i hi => by
    rw [hm0_bits i (by omega)]
    simp only [fBits0, hi, ↓reduceIte]
  have hm0_Cin : maskSubset C m0 0 = C_in0 :=
    maskSubset_eq_of_testBit_eq fun i hi => by rw [zero_add, hm0_C i hi, hmC_bits i hi]
  have hm0_Cout : maskSubsetCompl C m0 0 = C_out0 :=
    maskSubsetCompl_eq_of_testBit_eq fun i hi => by rw [zero_add, hm0_C i hi, hmC_bits i hi]
  have hm0_s : vcSlotCount C.length m0 = s := by
    refine extractField_eq_of_testBit (by omega) (by change s < 2 ^ w; omega) fun j hj => ?_
    have hjw : j < w := hj
    rw [hm0_bits (t + j) (by dsimp only [A_bits]; nlinarith)]
    have h1 : ¬ (t + j < t) := by omega
    have h2 : t + j < t + w := by omega
    simp only [fBits0, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  have hm0_par : ∀ a < 2 * t, vcSlotPar C.length m0 a = par0 a := by
    intro a ha
    have hpa_le : par0 a ≤ 2 * t := hpar0_le a
    refine extractField_eq_of_testBit (by omega) (by change par0 a < 2 ^ w; omega) fun j hj => ?_
    have hlt : t + (1 + a) * w + j < A_bits := by
      dsimp only [A_bits]; nlinarith
    rw [hm0_bits _ hlt]
    have h1 : ¬ (t + (1 + a) * w + j < t) := by omega
    have h2 : ¬ (t + (1 + a) * w + j < t + w) := by nlinarith
    have hd : t + (1 + a) * w + j - (t + w) = a * w + j := by
      have : (1 + a) * w = w + a * w := by ring
      omega
    simp only [fBits0, h1, h2, ↓reduceIte, hd]
    rw [Nat.mul_comm a w, Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt hj, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  -- Step 4: Verify `F0 := vcAbstractGraph G C m0` satisfies `F0.induced ≃g T0 ≃g G[Aset]`.
  let F0 : Graph := vcAbstractGraph G C m0
  have hF0_verts : F0.vertices = List.range (r + s) := by
    rw [vcAbstractGraph_vertices, hm0_Cout, hm0_s]
  let isoF0T0 : F0.induced ≃g T0 :=
    { toFun := fun x => ⟨x.1, List.mem_range.mp (hF0_verts ▸ x.2)⟩
      invFun := fun x => ⟨x.1, hF0_verts.symm ▸ List.mem_range.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro x y
        change T0.Adj ⟨x.1, _⟩ ⟨y.1, _⟩ ↔ F0.induced.Adj x y
        have hiff := vcAbstractGraph_adj_iff G C m0 (x := x) (y := y)
        dsimp only at hiff
        rw [hiff]
        have hx_lt : x.1 < r + s := List.mem_range.mp (hF0_verts ▸ x.2)
        have hy_lt : y.1 < r + s := List.mem_range.mp (hF0_verts ▸ y.2)
        simp only [hm0_Cout]
        change (G.induced.induce Aset).Adj (gMap ⟨x.1, hx_lt⟩) (gMap ⟨y.1, hy_lt⟩) ↔ _
        have hpx : vcSlotPar C.length m0 x.1 = par0 x.1 := hm0_par x.1 (by omega)
        have hpy : vcSlotPar C.length m0 y.1 = par0 y.1 := hm0_par y.1 (by omega)
        rw [hpx, hpy]
        have hpar_iff : ∀ u v : Fin (r + s),
            (par0 u.1 = v.1 ∨ par0 v.1 = u.1) ↔ T0.Adj u v := by
          intro u v
          constructor
          · rintro (h | h)
            · dsimp only [par0] at h
              simp only [u.2, ↓reduceDIte] at h
              cases hp : parOpt u with
              | none => rw [hp] at h; dsimp only at h; have := v.2; omega
              | some w0 =>
                rw [hp] at h
                have hwv : w0 = v := Fin.ext h
                exact hpar_adj u v (hwv ▸ hp)
            · dsimp only [par0] at h
              simp only [v.2, ↓reduceDIte] at h
              cases hp : parOpt v with
              | none => rw [hp] at h; dsimp only at h; have := u.2; omega
              | some w0 =>
                rw [hp] at h
                have hwu : w0 = u := Fin.ext h
                exact (hpar_adj v u (hwu ▸ hp)).symm
          · intro hadj
            rcases hpar_cov u v hadj with h | h
            · left; dsimp only [par0]; simp only [u.2, ↓reduceDIte, h]
            · right; dsimp only [par0]; simp only [v.2, ↓reduceDIte, h]
        dsimp only [gMap]
        split_ifs with hx hy hy
        · have hxget : C_out0.getD x.1 0 = C_out0[x.1]'hx := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
          have hyget : C_out0.getD y.1 0 = C_out0[y.1]'hy := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, Option.getD_some]
          constructor
          · intro hadj
            exact Or.inl ⟨hx, hy, by rw [hxget, hyget]; exact (G.adjBool_eq_true_iff _ _).mpr hadj⟩
          · rintro (⟨_, _, hadj⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
            · rw [hxget, hyget] at hadj; exact (G.adjBool_eq_true_iff _ _).mp hadj
            · omega
            · omega
        · have hyr : r ≤ y.1 := Nat.le_of_not_lt hy
          have hpar := hpar_iff ⟨y.1, hy_lt⟩ ⟨x.1, hx_lt⟩
          constructor
          · intro hadj
            have hT : T0.Adj ⟨y.1, hy_lt⟩ ⟨x.1, hx_lt⟩ := by
              change (G.induced.induce Aset).Adj (gMap ⟨y.1, hy_lt⟩) (gMap ⟨x.1, hx_lt⟩)
              dsimp only [gMap]; simp only [hx, hy, ↓reduceDIte]; exact hadj.symm
            exact Or.inr (Or.inl ⟨hx, hyr, hpar.mpr hT⟩)
          · rintro (⟨_, h, _⟩ | ⟨_, _, hp⟩ | ⟨h, _, _⟩)
            · omega
            · have hT := hpar.mp hp
              change (G.induced.induce Aset).Adj (gMap ⟨y.1, hy_lt⟩) (gMap ⟨x.1, hx_lt⟩) at hT
              dsimp only [gMap] at hT; simp only [hx, hy, ↓reduceDIte] at hT
              exact hT.symm
            · omega
        · have hxr : r ≤ x.1 := Nat.le_of_not_lt hx
          have hpar := hpar_iff ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩
          constructor
          · intro hadj
            have hT : T0.Adj ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ := by
              change (G.induced.induce Aset).Adj (gMap ⟨x.1, hx_lt⟩) (gMap ⟨y.1, hy_lt⟩)
              dsimp only [gMap]; simp only [hx, hy, ↓reduceDIte]; exact hadj
            exact Or.inr (Or.inr ⟨hxr, hy, hpar.mpr hT⟩)
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hp⟩)
            · omega
            · omega
            · have hT := hpar.mp hp
              change (G.induced.induce Aset).Adj (gMap ⟨x.1, hx_lt⟩) (gMap ⟨y.1, hy_lt⟩) at hT
              dsimp only [gMap] at hT; simp only [hx, hy, ↓reduceDIte] at hT
              exact hT
        · constructor
          · intro hadj
            rcases hC_vc hadj with h | h
            · exact ((mem_highDegIndep_iff.mp (hZ2_sub.subset (List.getElem_mem _))).2.1 h).elim
            · exact ((mem_highDegIndep_iff.mp (hZ2_sub.subset (List.getElem_mem _))).2.1 h).elim
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) <;> omega }
  let isoF0A : F0.induced ≃g G.induced.induce Aset := isoF0T0.trans isoT0
  have hF0_acyc : isAcyclicBool F0 (List.range (r + s)) = true := by
    rw [isAcyclicBool_eq_true_iff]
    let he : F0.toSimpleGraph.induce {v | v ∈ List.range (r + s)} ≃g F0.induced :=
      { toFun := fun x => ⟨x.1, hF0_verts.symm ▸ x.2⟩
        invFun := fun x => ⟨x.1, hF0_verts ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact he.isAcyclic_iff.mpr (isoF0T0.isAcyclic_iff.mpr hT0_acyc)
  have hZ2_par_adj : ∀ (j : ℕ) (hj : j < s) (a : ℕ) (ha : a < r),
      G.adjBool (Z2_list[j]'hj) (C_out0[a]'ha) = true ↔
        vcSlotPar C.length m0 (r + j) = a ∨ vcSlotPar C.length m0 a = r + j := by
    intro j hj a ha
    have hF0_adj := vcAbstractGraph_adj_iff G C m0
      (x := ⟨r + j, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩)
      (y := ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩)
    dsimp only at hF0_adj
    have hT0_iff :
        (G.induced.induce Aset).Adj (gMap ⟨r + j, by omega⟩) (gMap ⟨a, by omega⟩) ↔
          F0.induced.Adj ⟨r + j, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩
            ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩ :=
      isoF0A.map_rel_iff'
        (a := ⟨r + j, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩)
        (b := ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩)
    have h1 : (G.induced.induce Aset).Adj (gMap ⟨r + j, by omega⟩) (gMap ⟨a, by omega⟩) ↔
        G.adjBool (Z2_list[j]'hj) (C_out0[a]'ha) = true := by
      dsimp only [gMap]
      have hnot : ¬ (r + j < r) := by omega
      simp only [hnot, ha, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact (G.adjBool_eq_true_iff _ _).symm
    rw [← h1, hT0_iff, hF0_adj]
    simp only [hm0_Cout]
    constructor
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hp⟩)
      · omega
      · omega
      · exact hp
    · intro hp; exact Or.inr (Or.inr ⟨by omega, ha, hp⟩)
  -- Step 5: Prove `Sᶜ = Aset ∪ I0` and reachability transport `G[Sᶜ] → F0`.
  let Bset : Set {u // u ∈ G.vertices} := {u : {v // v ∈ G.vertices} | u.1 ∈ I0}
  have hSc_eq : (S : Set {u // u ∈ G.vertices})ᶜ = Aset ∪ Bset := by
    ext u
    simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_union, Aset, Bset, Set.mem_ofPred_eq]
    constructor
    · intro huS
      by_cases huC : u.1 ∈ C
      · exact Or.inl (Or.inl ((hCout0_mem u.1).mpr ⟨u.2, huS, huC⟩))
      · by_cases huI2 : u.1 ∈ I2
        · exact Or.inl (Or.inr ((hZ2_mem u.1).mpr ⟨huI2, fun _ => huS⟩))
        · right
          rw [mem_lowDegIndep_iff]
          refine ⟨u.2, huC, ?_⟩
          by_contra hge; push Not at hge
          exact huI2 (mem_highDegIndep_iff.mpr ⟨u.2, huC, hge⟩)
    · rintro ((hCout | hZ2) | hI0)
      · exact ((hCout0_mem u.1).mp hCout).2.1
      · exact ((hZ2_mem u.1).mp hZ2).2 u.2
      · intro huS
        have huI2 := hS_sub_I2 u huS (mem_lowDegIndep_iff.mp hI0).2.1
        have h1 := (mem_lowDegIndep_iff.mp hI0).2.2
        have h2 := (mem_highDegIndep_iff.mp huI2).2.2
        omega
  have hAB_disj : Disjoint Aset Bset := by
    rw [Set.disjoint_left]
    intro u hA hB
    have hB' := mem_lowDegIndep_iff.mp hB
    rcases hA with h1 | h2
    · exact hB'.2.1 (hCout0_sub.subset h1)
    · have := (mem_highDegIndep_iff.mp (hZ2_sub.subset h2)).2.2
      omega
  have hB_indep : ∀ u ∈ Bset, ∀ v ∈ Bset, ¬ G.induced.Adj u v := by
    intro u hu v hv huv
    rcases hC_vc huv with h | h
    · exact (mem_lowDegIndep_iff.mp hu).2.1 h
    · exact (mem_lowDegIndep_iff.mp hv).2.1 h
  have hB_deg : ∀ u ∈ Bset, ∀ x ∈ Aset, ∀ y ∈ Aset,
      G.induced.Adj u x → G.induced.Adj u y → x = y := by
    intro u hu x hx y hy hux huy
    have hu' := mem_lowDegIndep_iff.mp hu
    have hxC : x.1 ∈ C_out0 := by
      rcases hx with h | h
      · exact h
      · rcases hC_vc hux with h1 | h2
        · exact (hu'.2.1 h1).elim
        · exact ((mem_highDegIndep_iff.mp (hZ2_sub.subset h)).2.1 h2).elim
    have hyC : y.1 ∈ C_out0 := by
      rcases hy with h | h
      · exact h
      · rcases hC_vc huy with h1 | h2
        · exact (hu'.2.1 h1).elim
        · exact ((mem_highDegIndep_iff.mp (hZ2_sub.subset h)).2.1 h2).elim
    by_contra hne
    have hpair : ({x.1, y.1} : Finset ℕ) ⊆ (C_out0.filter fun c => G.adjBool u.1 c).toFinset := by
      intro c hc
      rw [List.mem_toFinset, List.mem_filter]
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact ⟨hxC, (G.adjBool_eq_true_iff u.1 x.1).mpr hux⟩
      · rw [Finset.mem_singleton.mp hc']
        exact ⟨hyC, (G.adjBool_eq_true_iff u.1 y.1).mpr huy⟩
    have hcard := Finset.card_le_card hpair
    rw [Finset.card_pair (fun h => hne (Subtype.ext h))] at hcard
    have := hcard.trans (List.toFinset_card_le _)
    omega
  have hreach_Sc_to_F0 : ∀ a b : ℕ, (ha : a < r + s) → (hb : b < r + s) →
      (G.induced.induce (S : Set {u // u ∈ G.vertices})ᶜ).Reachable
        ⟨(gMap ⟨a, ha⟩).1, hA_sub_Sc (gMap ⟨a, ha⟩).2⟩
        ⟨(gMap ⟨b, hb⟩).1, hA_sub_Sc (gMap ⟨b, hb⟩).2⟩ →
      reachableBool F0 (List.range (r + s)) a b = true := by
    intro a b ha hb hrSc
    let heSc : G.induced.induce (S : Set {u // u ∈ G.vertices})ᶜ ≃g
        G.induced.induce (Aset ∪ Bset) :=
      { toFun := fun x => ⟨x.1, hSc_eq ▸ x.2⟩
        invFun := fun x => ⟨x.1, hSc_eq.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hrAB : (G.induced.induce (Aset ∪ Bset)).Reachable
        ⟨(gMap ⟨a, ha⟩).1, Or.inl (gMap ⟨a, ha⟩).2⟩
        ⟨(gMap ⟨b, hb⟩).1, Or.inl (gMap ⟨b, hb⟩).2⟩ :=
      (heSc.reachable_iff (u := ⟨(gMap ⟨a, ha⟩).1, hA_sub_Sc (gMap ⟨a, ha⟩).2⟩)
        (v := ⟨(gMap ⟨b, hb⟩).1, hA_sub_Sc (gMap ⟨b, hb⟩).2⟩)).mpr hrSc
    have hrA := reachable_induce_of_deg_le_one hAB_disj hB_indep hB_deg
      (gMap ⟨a, ha⟩).2 (gMap ⟨b, hb⟩).2 hrAB
    have hrF0 : F0.induced.Reachable
        ⟨a, hF0_verts.symm ▸ List.mem_range.mpr ha⟩
        ⟨b, hF0_verts.symm ▸ List.mem_range.mpr hb⟩ :=
      (isoF0A.reachable_iff).mp hrA
    rw [reachableBool_eq_true_iff F0 (List.range (r + s))
      (List.mem_range.mpr ha) (List.mem_range.mpr hb)]
    let he : F0.induced ≃g F0.toSimpleGraph.induce {x | x ∈ List.range (r + s)} :=
      { toFun := fun x => ⟨x.1, hF0_verts ▸ x.2⟩
        invFun := fun x => ⟨x.1, hF0_verts.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact (he.reachable_iff (u := ⟨a, hF0_verts.symm ▸ List.mem_range.mpr ha⟩)
      (v := ⟨b, hF0_verts.symm ▸ List.mem_range.mpr hb⟩)).mpr hrF0
  -- Step 6: Show `Must0 := vcMustVerts G C m0 ⊆ Z2_list` and private-cycle choices for `C_in0`.
  let Must0 : List ℕ := vcMustVerts G C m0
  have hMust0_sub_Z2 : ∀ u ∈ Must0, u ∈ Z2_list := by
    intro u huM
    obtain ⟨huI2, hnoCyc⟩ := mem_vcMustVerts_iff.mp huM
    rw [hm0_Cout] at huI2
    rw [hZ2_mem]
    refine ⟨huI2, fun huV huS => ?_⟩
    have hnotAcyc :
        ¬ (G.induced.induce (insert ⟨u, huV⟩ (S : Set {v // v ∈ G.vertices})ᶜ)).IsAcyclic := by
      intro hA
      have hcompl : ((S : Set {v // v ∈ G.vertices}) \ {⟨u, huV⟩})ᶜ =
          insert ⟨u, huV⟩ (S : Set {v // v ∈ G.vertices})ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
          Finset.mem_coe]
        by_cases h1 : x ∈ S <;> by_cases h2 : x = ⟨u, huV⟩ <;> simp [h1, h2]
      exact (isMinimalFeedbackVertexSet_iff.mp hS_min).2 ⟨u, huV⟩ huS
        (SimpleGraph.isFeedbackVertexSet_iff.mpr (hcompl ▸ hA))
    rw [isAcyclic_induce_insert_iff hSc_acyc (fun h => h huS)] at hnotAcyc
    push Not at hnotAcyc
    obtain ⟨x, hxSc, y, hySc, hxy, hux, huy, hrxy⟩ := hnotAcyc
    have hxC : x.1 ∈ C_out0 := by
      have hxC' : x.1 ∈ C := (hC_vc hux).resolve_left (mem_highDegIndep_iff.mp huI2).2.1
      exact (hCout0_mem x.1).mpr ⟨x.2, hxSc, hxC'⟩
    have hyC : y.1 ∈ C_out0 := by
      have hyC' : y.1 ∈ C := (hC_vc huy).resolve_left (mem_highDegIndep_iff.mp huI2).2.1
      exact (hCout0_mem y.1).mpr ⟨y.2, hySc, hyC'⟩
    obtain ⟨a, ha, hget_a⟩ := List.mem_iff_getElem.mp hxC
    obtain ⟨b, hb, hget_b⟩ := List.mem_iff_getElem.mp hyC
    have har : a < r := ha
    have hbr : b < r := hb
    have hab : a ≠ b := fun h => by subst h; exact hxy (Subtype.ext (hget_a.symm.trans hget_b))
    have hga : (gMap ⟨a, by omega⟩).1 = x := by
      dsimp only [gMap]; simp only [har, ↓reduceDIte]; exact Subtype.ext hget_a
    have hgb : (gMap ⟨b, by omega⟩).1 = y := by
      dsimp only [gMap]; simp only [hbr, ↓reduceDIte]; exact Subtype.ext hget_b
    have hrb : reachableBool F0 (List.range (r + s)) a b = true :=
      hreach_Sc_to_F0 a b (by omega) (by omega) (by
        have he1 : (⟨(gMap ⟨a, by omega⟩).1, hA_sub_Sc (gMap ⟨a, by omega⟩).2⟩ :
            {v // v ∈ (S : Set _)ᶜ}) = ⟨x, hxSc⟩ := Subtype.ext hga
        have he2 : (⟨(gMap ⟨b, by omega⟩).1, hA_sub_Sc (gMap ⟨b, by omega⟩).2⟩ :
            {v // v ∈ (S : Set _)ᶜ}) = ⟨y, hySc⟩ := Subtype.ext hgb
        rw [he1, he2]; exact hrxy)
    have hcyc_true : vcHasCycleInF0 G C m0 u = true := by
      rw [vcHasCycleInF0_eq_true_iff, hm0_Cout, hm0_s]
      refine ⟨a, har, b, hbr, hab, ?_, ?_, hrb⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem har, Option.getD_some, hget_a]
        exact (G.adjBool_eq_true_iff u x.1).mpr hux
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbr, Option.getD_some, hget_b]
        exact (G.adjBool_eq_true_iff u y.1).mpr huy
    rw [hcyc_true] at hnoCyc
    exact nomatch hnoCyc
  have hMust0_nd : Must0.Nodup :=
    (by rw [hm0_Cout]; exact hI2_nd : (highDegIndep G C (maskSubsetCompl C m0 0)).Nodup).sublist
      (vcMustVerts_sublist G C m0)
  have hMust0_le_s : Must0.length ≤ s := by
    change Must0.length ≤ Z2_list.length
    rw [← List.toFinset_card_of_nodup hMust0_nd, ← List.toFinset_card_of_nodup hZ2_nd]
    exact Finset.card_le_card fun u hu =>
      List.mem_toFinset.mpr (hMust0_sub_Z2 u (List.mem_toFinset.mp hu))
  have hCin_choice : ∀ i : ℕ, ∃ j1 j2 : ℕ, j1 ≤ s ∧ j2 ≤ s ∧
      (i < C_in0.length →
        ((vcHasFixedCycle G C m0 (C_in0.getD i 0) = true ∧ j1 = s ∧ j2 = s) ∨
         (j1 < s ∧ j2 = s ∧
           G.adjBool (Z2_list.getD j1 0) (C_in0.getD i 0) = true ∧
           (vcFixedAnchors G C m0).any (fun p => G.adjBool (C_in0.getD i 0) p.1 &&
             reachableBool F0 (List.range (r + s)) p.2 (r + j1)) = true) ∨
         (j1 < s ∧ j2 < s ∧ j1 ≠ j2 ∧
           G.adjBool (Z2_list.getD j1 0) (C_in0.getD i 0) = true ∧
           G.adjBool (Z2_list.getD j2 0) (C_in0.getD i 0) = true ∧
           reachableBool F0 (List.range (r + s)) (r + j1) (r + j2) = true))) := by
    intro i
    by_cases hi : i < C_in0.length
    · have hget_i : C_in0.getD i 0 = C_in0[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      by_cases hfix : vcHasFixedCycle G C m0 (C_in0.getD i 0) = true
      · exact ⟨s, s, le_rfl, le_rfl, fun _ => Or.inl ⟨hfix, rfl, rfl⟩⟩
      · obtain ⟨hwV, hwS, _⟩ := (hCin0_mem C_in0[i]).mp (List.getElem_mem hi)
        let wv : {u // u ∈ G.vertices} := ⟨C_in0[i], hwV⟩
        have hnotAcyc :
            ¬ (G.induced.induce (insert wv (S : Set {u // u ∈ G.vertices})ᶜ)).IsAcyclic := by
          intro hA
          have hcompl : ((S : Set {u // u ∈ G.vertices}) \ {wv})ᶜ =
              insert wv (S : Set {u // u ∈ G.vertices})ᶜ := by
            ext x
            simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
              Finset.mem_coe]
            by_cases h1 : x ∈ S <;> by_cases h2 : x = wv <;> simp [h1, h2]
          exact (isMinimalFeedbackVertexSet_iff.mp hS_min).2 wv hwS
            (SimpleGraph.isFeedbackVertexSet_iff.mpr (hcompl ▸ hA))
        rw [isAcyclic_induce_insert_iff hSc_acyc (fun h => h hwS)] at hnotAcyc
        push Not at hnotAcyc
        obtain ⟨x, hxSc, y, hySc, hxy, hwx, hwy, hrxy⟩ := hnotAcyc
        have hclassify : ∀ u : {v // v ∈ G.vertices}, (huSc : u ∈ (S : Set _)ᶜ) →
            (∃ v : {v // v ∈ G.vertices}, ∃ hvSc : v ∈ (S : Set _)ᶜ,
              u ≠ v ∧ (G.induced.induce (S : Set _)ᶜ).Reachable ⟨u, huSc⟩ ⟨v, hvSc⟩) →
            (∃ j, ∃ hj : j < s, Z2_list[j]'hj = u.1) ∨
            (∃ a, ∃ ha : a < r, (u.1, a) ∈ vcFixedAnchors G C m0 ∧
              (G.induced.induce (S : Set _)ᶜ).Reachable ⟨u, huSc⟩
                ⟨(gMap ⟨a, by omega⟩).1, hA_sub_Sc (gMap ⟨a, by omega⟩).2⟩) := by
          intro u huSc ⟨v, hvSc, huv, hruv⟩
          have huAB : u ∈ Aset ∪ Bset := hSc_eq ▸ huSc
          rcases huAB with (huCout | huZ2) | huI0
          · obtain ⟨a, ha, hget_a⟩ := List.mem_iff_getElem.mp huCout
            have har : a < r := ha
            right
            refine ⟨a, har, ?_, ?_⟩
            · rw [mem_vcFixedAnchors_iff, hm0_Cout]
              left
              refine ⟨a, har, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem har, Option.getD_some,
                hget_a]
            · have heq : (⟨u, huSc⟩ : {z // z ∈ (S : Set _)ᶜ}) =
                  ⟨(gMap ⟨a, by omega⟩).1, hA_sub_Sc (gMap ⟨a, by omega⟩).2⟩ := by
                apply Subtype.ext; dsimp only [gMap]; simp only [har, ↓reduceDIte]
                exact Subtype.ext hget_a.symm
              rw [heq]
          · left
            exact List.mem_iff_getElem.mp huZ2
          · obtain ⟨p⟩ := hruv
            cases p with
            | nil => exact (huv rfl).elim
            | @cons _ z _ hadj _ =>
              have hzC : z.1.1 ∈ C :=
                (hC_vc hadj).resolve_left (mem_lowDegIndep_iff.mp huI0).2.1
              have hzCout : z.1.1 ∈ C_out0 := (hCout0_mem z.1.1).mpr ⟨z.1.2, z.2, hzC⟩
              obtain ⟨a, ha, hget_a⟩ := List.mem_iff_getElem.mp hzCout
              have har : a < r := ha
              right
              refine ⟨a, har, ?_, ?_⟩
              · rw [mem_vcFixedAnchors_iff, hm0_Cout]
                right
                refine ⟨u.1, huI0, a, har, ?_, rfl⟩
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem har, Option.getD_some,
                  hget_a]
                exact (G.adjBool_eq_true_iff u.1 z.1.1).mpr hadj
              · have heq : z = ⟨(gMap ⟨a, by omega⟩).1, hA_sub_Sc (gMap ⟨a, by omega⟩).2⟩ := by
                  apply Subtype.ext; dsimp only [gMap]; simp only [har, ↓reduceDIte]
                  exact Subtype.ext hget_a.symm
                rw [← heq]
                exact hadj.reachable
        rcases hclassify x hxSc ⟨y, hySc, hxy, hrxy⟩ with
            ⟨jx, hjx, hx_eq⟩ | ⟨ax, hax, hx_anc, hrx_anc⟩ <;>
          rcases hclassify y hySc ⟨x, hxSc, hxy.symm, hrxy.symm⟩ with
            ⟨jy, hjy, hy_eq⟩ | ⟨ay, hay, hy_anc, hry_anc⟩
        · have hjne : jx ≠ jy := fun h => by
            subst h; exact hxy (Subtype.ext (hx_eq.symm.trans hy_eq))
          have hgx : (⟨(gMap ⟨r + jx, by omega⟩).1,
              hA_sub_Sc (gMap ⟨r + jx, by omega⟩).2⟩ : {z // z ∈ (S : Set _)ᶜ}) = ⟨x, hxSc⟩ := by
            apply Subtype.ext; dsimp only [gMap]
            have hnot : ¬ (r + jx < r) := by omega
            simp only [hnot, ↓reduceDIte]
            apply Subtype.ext; simp [hx_eq]
          have hgy : (⟨(gMap ⟨r + jy, by omega⟩).1,
              hA_sub_Sc (gMap ⟨r + jy, by omega⟩).2⟩ : {z // z ∈ (S : Set _)ᶜ}) = ⟨y, hySc⟩ := by
            apply Subtype.ext; dsimp only [gMap]
            have hnot : ¬ (r + jy < r) := by omega
            simp only [hnot, ↓reduceDIte]
            apply Subtype.ext; simp [hy_eq]
          have hrb := hreach_Sc_to_F0 (r + jx) (r + jy) (by omega) (by omega)
            (by rw [hgx, hgy]; exact hrxy)
          refine ⟨jx, jy, hjx.le, hjy.le, fun _ => Or.inr (Or.inr ⟨hjx, hjy, hjne, ?_, ?_, hrb⟩)⟩
          · rw [hget_i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx, Option.getD_some,
              hx_eq]
            exact (G.adjBool_eq_true_iff x.1 wv.1).mpr hwx.symm
          · rw [hget_i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some,
              hy_eq]
            exact (G.adjBool_eq_true_iff y.1 wv.1).mpr hwy.symm
        · have hgx : (⟨(gMap ⟨r + jx, by omega⟩).1,
              hA_sub_Sc (gMap ⟨r + jx, by omega⟩).2⟩ : {z // z ∈ (S : Set _)ᶜ}) = ⟨x, hxSc⟩ := by
            apply Subtype.ext; dsimp only [gMap]
            have hnot : ¬ (r + jx < r) := by omega
            simp only [hnot, ↓reduceDIte]
            apply Subtype.ext; simp [hx_eq]
          have hrb := hreach_Sc_to_F0 ay (r + jx) (by omega) (by omega)
            (by rw [hgx]; exact hry_anc.symm.trans hrxy.symm)
          refine ⟨jx, s, hjx.le, le_rfl, fun _ => Or.inr (Or.inl ⟨hjx, rfl, ?_, ?_⟩)⟩
          · rw [hget_i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx, Option.getD_some,
              hx_eq]
            exact (G.adjBool_eq_true_iff x.1 wv.1).mpr hwx.symm
          · rw [List.any_eq_true]
            refine ⟨(y.1, ay), hy_anc, (Bool.and_eq_true _ _).mpr ⟨?_, hrb⟩⟩
            rw [hget_i]; exact (G.adjBool_eq_true_iff wv.1 y.1).mpr hwy
        · have hgy : (⟨(gMap ⟨r + jy, by omega⟩).1,
              hA_sub_Sc (gMap ⟨r + jy, by omega⟩).2⟩ : {z // z ∈ (S : Set _)ᶜ}) = ⟨y, hySc⟩ := by
            apply Subtype.ext; dsimp only [gMap]
            have hnot : ¬ (r + jy < r) := by omega
            simp only [hnot, ↓reduceDIte]
            apply Subtype.ext; simp [hy_eq]
          have hrb := hreach_Sc_to_F0 ax (r + jy) (by omega) (by omega)
            (by rw [hgy]; exact hrx_anc.symm.trans hrxy)
          refine ⟨jy, s, hjy.le, le_rfl, fun _ => Or.inr (Or.inl ⟨hjy, rfl, ?_, ?_⟩)⟩
          · rw [hget_i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some,
              hy_eq]
            exact (G.adjBool_eq_true_iff y.1 wv.1).mpr hwy.symm
          · rw [List.any_eq_true]
            refine ⟨(x.1, ax), hx_anc, (Bool.and_eq_true _ _).mpr ⟨?_, hrb⟩⟩
            rw [hget_i]; exact (G.adjBool_eq_true_iff wv.1 x.1).mpr hwx
        · exfalso
          apply hfix
          rw [vcHasFixedCycle_eq_true_iff, hm0_Cout, hm0_s]
          refine ⟨(x.1, ax), hx_anc, (y.1, ay), hy_anc, ?_, ?_, ?_, ?_⟩
          · exact fun h => hxy (Subtype.ext h)
          · rw [hget_i]; exact (G.adjBool_eq_true_iff wv.1 x.1).mpr hwx
          · rw [hget_i]; exact (G.adjBool_eq_true_iff wv.1 y.1).mpr hwy
          · exact hreach_Sc_to_F0 ax ay (by omega) (by omega)
              ((hrx_anc.symm.trans hrxy).trans hry_anc)
    · exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, fun h => (hi h).elim⟩
  refine ⟨m0, Z2_list, ?_⟩
  dsimp only
  simp only [hm0_Cin, hm0_Cout]
  exact ⟨hm0_lt, hZ2_sub, hZ2_nd, hs_le_r, hk_add_s_le, hm0_s, hF0_acyc, hMust0_sub_Z2,
    hMust0_le_s, hZ2_par_adj, hCin_choice⟩

/-- Stage 2 helper: if every free slot `j ∈ freeS` realizes a valid candidate `Z2_list[j] ∈ freeI`
and `Z2_list` is duplicate-free, then `vcBipartiteGraph` has a maximum matching of size
`freeS.length`. -/
private lemma vcCheckMask_matching_eq {G : Graph} {C : List ℕ} {mask : ℕ} {Z2_list : List ℕ}
    (hZ2_nd : Z2_list.Nodup)
    (hfreeS_mem : ∀ j ∈ vcFreeSlots G C mask,
      ∃ hj : j < Z2_list.length,
        Z2_list[j]'hj ∈ vcFreeIndep G C mask ∧
        vcValidCand G C mask j (Z2_list[j]'hj) = true) :
    (vcBipartiteGraph G C mask).maximumMatching.length = (vcFreeSlots G C mask).length := by
  classical
  let freeS := vcFreeSlots G C mask
  let freeI := vcFreeIndep G C mask
  let H := vcBipartiteGraph G C mask
  have hfreeS_nd : freeS.Nodup := List.nodup_range.filter _
  let idxOfJ : ℕ → ℕ := fun j => freeI.idxOf (Z2_list.getD j 0)
  have hidx_lt : ∀ j ∈ freeS, idxOfJ j < freeI.length := fun j hj => by
    obtain ⟨hj_lt, hmem, _⟩ := hfreeS_mem j hj
    have hget : Z2_list.getD j 0 = Z2_list[j]'hj_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    dsimp only [idxOfJ]; rw [hget]
    exact List.idxOf_lt_length_iff.mpr hmem
  have hidx_get : ∀ j ∈ freeS, freeI.getD (idxOfJ j) 0 = Z2_list.getD j 0 := fun j hj => by
    obtain ⟨hj_lt, hmem, _⟩ := hfreeS_mem j hj
    have hget : Z2_list.getD j 0 = Z2_list[j]'hj_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    have hlt := hidx_lt j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only [idxOfJ]
    exact List.getElem_idxOf (hget ▸ List.idxOf_lt_length_iff.mpr hmem)
  have hidx_inj : ∀ j1 ∈ freeS, ∀ j2 ∈ freeS, idxOfJ j1 = idxOfJ j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    obtain ⟨h1, _, _⟩ := hfreeS_mem j1 hj1
    obtain ⟨h2, _, _⟩ := hfreeS_mem j2 hj2
    have hg1 : Z2_list.getD j1 0 = Z2_list[j1]'h1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    have hg2 : Z2_list.getD j2 0 = Z2_list[j2]'h2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    have hval : Z2_list[j1]'h1 = Z2_list[j2]'h2 := by
      rw [← hg1, ← hg2, ← hidx_get j1 hj1, ← hidx_get j2 hj2, heq]
    exact (List.Nodup.getElem_inj_iff hZ2_nd).mp hval
  have hH_left : ∀ j ∈ freeS, 2 * j ∈ H.vertices := fun j hj =>
    (mem_vcBipartiteGraph_vertices_iff (G := G) (C := C) (mask := mask)).mpr (Or.inl ⟨j, hj, rfl⟩)
  have hH_right : ∀ j ∈ freeS, 2 * idxOfJ j + 1 ∈ H.vertices := fun j hj =>
    (mem_vcBipartiteGraph_vertices_iff (G := G) (C := C) (mask := mask)).mpr
      (Or.inr ⟨idxOfJ j, hidx_lt j hj, rfl⟩)
  have hH_edge : ∀ j ∈ freeS, (2 * j, 2 * idxOfJ j + 1) ∈ H.edges := fun j hj => by
    rw [mem_vcBipartiteGraph_edges_iff]
    refine ⟨j, hj, idxOfJ j, hidx_lt j hj, ?_, rfl⟩
    rw [hidx_get j hj]
    obtain ⟨hj_lt, _, hval⟩ := hfreeS_mem j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    exact hval
  let M : H.induced.Subgraph :=
    { verts := {v : {u // u ∈ H.vertices} |
        (∃ j ∈ freeS, v.1 = 2 * j) ∨ (∃ j ∈ freeS, v.1 = 2 * idxOfJ j + 1)}
      Adj := fun u v => ∃ j ∈ freeS,
        (u.1 = 2 * j ∧ v.1 = 2 * idxOfJ j + 1) ∨ (v.1 = 2 * j ∧ u.1 = 2 * idxOfJ j + 1)
      adj_sub := by
        rintro u v ⟨j, hj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
        · change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ H.edges ∨ (v.1, u.1) ∈ H.edges)
          exact ⟨by omega, Or.inl (by rw [hu, hv]; exact hH_edge j hj)⟩
        · change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ H.edges ∨ (v.1, u.1) ∈ H.edges)
          exact ⟨by omega, Or.inr (by rw [hu, hv]; exact hH_edge j hj)⟩
      edge_vert := by
        rintro u v ⟨j, hj, ⟨hu, _⟩ | ⟨_, hu⟩⟩
        · exact Or.inl ⟨j, hj, hu⟩
        · exact Or.inr ⟨j, hj, hu⟩
      symm := ⟨fun _ _ ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩ }
  have hM_match : M.IsMatching := by
    rintro u (⟨j, hj, hu⟩ | ⟨j, hj, hu⟩)
    · refine ⟨⟨2 * idxOfJ j + 1, hH_right j hj⟩, ⟨j, hj, Or.inl ⟨hu, rfl⟩⟩, ?_⟩
      rintro w ⟨j', hj', ⟨hu', hw'⟩ | ⟨_, hu'⟩⟩
      · have hj_eq : j' = j := by omega
        subst hj_eq; exact Subtype.ext hw'
      · omega
    · refine ⟨⟨2 * j, hH_left j hj⟩, ⟨j, hj, Or.inr ⟨rfl, hu⟩⟩, ?_⟩
      rintro w ⟨j', hj', ⟨hu', _⟩ | ⟨hw', hu'⟩⟩
      · omega
      · have hidx_eq : idxOfJ j' = idxOfJ j := by omega
        have hj_eq : j' = j := hidx_inj j' hj' j hj hidx_eq
        subst hj_eq; exact Subtype.ext hw'
  have hM_card : M.edgeSet.ncard = freeS.length := by
    rw [Set.ncard_eq_toFinset_card', ← List.toFinset_card_of_nodup hfreeS_nd]
    refine (Finset.card_bij
      (fun j hj => s((⟨2 * j, hH_left j (List.mem_toFinset.mp hj)⟩ : {v // v ∈ H.vertices}),
        ⟨2 * idxOfJ j + 1, hH_right j (List.mem_toFinset.mp hj)⟩))
      ?_ ?_ ?_).symm
    · intro j hj
      rw [Set.mem_toFinset]
      exact ⟨j, List.mem_toFinset.mp hj, Or.inl ⟨rfl, rfl⟩⟩
    · intro j1 _ j2 _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Subtype.val h1; dsimp only at this; omega
      · have := congrArg Subtype.val h1; dsimp only at this; omega
    · intro e he
      have he' : e ∈ M.edgeSet := Set.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨j, hj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := he'
        · refine ⟨j, List.mem_toFinset.mpr hj, ?_⟩
          congr 1
          · exact Subtype.ext ha.symm
          · exact Subtype.ext hb.symm
        · refine ⟨j, List.mem_toFinset.mpr hj, ?_⟩
          rw [Sym2.eq_swap]
          congr 1
          · exact Subtype.ext ha.symm
          · exact Subtype.ext hb.symm
  have hge : freeS.length ≤ H.maximumMatching.length :=
    hM_card ▸ Graph.maximumMatching_cardinality H M hM_match
  have hle : H.maximumMatching.length ≤ freeS.length := by
    rw [Graph.length_maximumMatching, Set.ncard_eq_toFinset_card',
      ← List.toFinset_card_of_nodup hfreeS_nd]
    have hM_mem : ∀ e ∈ H.maximumMatching,
        ∃ j ∈ freeS, ∃ idx < freeI.length, e = (2 * j, 2 * idx + 1) := by
      intro e he
      have heE := (mem_vcBipartiteGraph_edges_iff (G := G) (C := C) (mask := mask)).mp
        (Graph.of_mem_maximumMatching he).1
      obtain ⟨j, hj, idx, hidx, _, rfl⟩ := heE
      exact ⟨j, hj, idx, hidx, rfl⟩
    have hM_isM := (Graph.maximumMatchingSubgraph_isMaximumMatching H).isMatching
    let Efin : Finset (Sym2 {v // v ∈ H.vertices}) :=
      H.maximumMatchingSubgraph.edgeSet.toFinset
    have hedge_rep : ∀ e ∈ Efin,
        ∃ (j : ℕ) (_ : j ∈ freeS) (idx : ℕ) (_ : idx < freeI.length),
          (2 * j, 2 * idx + 1) ∈ H.maximumMatching ∧
          ∀ a b : {v // v ∈ H.vertices}, e = s(a, b) →
            (a.1 = 2 * j ∧ b.1 = 2 * idx + 1) ∨ (b.1 = 2 * j ∧ a.1 = 2 * idx + 1) := by
      intro e he
      have he' : e ∈ H.maximumMatchingSubgraph.edgeSet := Set.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (Graph.maximumMatchingSubgraph_adj_iff H u v).mp he' with h1 | h2
        · obtain ⟨j, hj, idx, hidx, heq⟩ := hM_mem (u.1, v.1) h1
          have hu : u.1 = 2 * j := congrArg Prod.fst heq
          have hv : v.1 = 2 * idx + 1 := congrArg Prod.snd heq
          refine ⟨j, hj, idx, hidx, by rwa [← hu, ← hv], fun a b hab => ?_⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
        · obtain ⟨j, hj, idx, hidx, heq⟩ := hM_mem (v.1, u.1) h2
          have hv : v.1 = 2 * j := congrArg Prod.fst heq
          have hu : u.1 = 2 * idx + 1 := congrArg Prod.snd heq
          refine ⟨j, hj, idx, hidx, by rwa [← hv, ← hu], fun a b hab => ?_⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hv, hu⟩
          · exact Or.inl ⟨hv, hu⟩
    refine Finset.card_le_card_of_injOn
      (fun e => if he : e ∈ Efin then (hedge_rep e he).choose else 0)
      (fun e he => by
        have he' : e ∈ Efin := Finset.mem_coe.mp he
        simp only [he', ↓reduceDIte, Finset.mem_coe]
        exact List.mem_toFinset.mpr (hedge_rep e he').choose_spec.choose)
      (fun e1 he1 e2 he2 hEq => by
        have he1' : e1 ∈ Efin := Finset.mem_coe.mp he1
        have he2' : e2 ∈ Efin := Finset.mem_coe.mp he2
        simp only [he1', he2', ↓reduceDIte] at hEq
        obtain ⟨hj1, idx1, hidx1, hM1, hrep1⟩ := (hedge_rep e1 he1').choose_spec
        obtain ⟨hj2, idx2, hidx2, hM2, hrep2⟩ := (hedge_rep e2 he2').choose_spec
        have hj_eq : (hedge_rep e1 he1').choose = (hedge_rep e2 he2').choose := hEq
        have hadj1 : H.maximumMatchingSubgraph.Adj
            ⟨2 * (hedge_rep e1 he1').choose, hH_left _ hj1⟩
            ⟨2 * idx1 + 1, (mem_vcBipartiteGraph_vertices_iff (G := G) (C := C)
              (mask := mask)).mpr (Or.inr ⟨idx1, hidx1, rfl⟩)⟩ :=
          (Graph.maximumMatchingSubgraph_adj_iff H _ _).mpr (Or.inl hM1)
        have hadj2 : H.maximumMatchingSubgraph.Adj
            ⟨2 * (hedge_rep e1 he1').choose, hH_left _ hj1⟩
            ⟨2 * idx2 + 1, (mem_vcBipartiteGraph_vertices_iff (G := G) (C := C)
              (mask := mask)).mpr (Or.inr ⟨idx2, hidx2, rfl⟩)⟩ :=
          (Graph.maximumMatchingSubgraph_adj_iff H _ _).mpr
            (Or.inl (by dsimp only; rw [hj_eq]; exact hM2))
        obtain ⟨w, _, huniq⟩ := hM_isM (H.maximumMatchingSubgraph.edge_vert hadj1)
        have hidx_eq : idx1 = idx2 := by
          have := congrArg Subtype.val ((huniq _ hadj1).trans (huniq _ hadj2).symm)
          dsimp only at this; omega
        induction e1 using Sym2.ind with
        | _ a1 b1 =>
          induction e2 using Sym2.ind with
          | _ a2 b2 =>
            rcases hrep1 a1 b1 rfl with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;>
              rcases hrep2 a2 b2 rfl with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
            · congr 1 <;> exact Subtype.ext (by omega)
            · rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by omega)
            · rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by omega)
            · congr 1 <;> exact Subtype.ext (by omega))
  exact le_antisymm hle hge

/-- **Completeness of `vcCheckMask`**: if `C` is a duplicate-free vertex cover of `G.induced` and
`(G, k) ∈ MaxMinFVS`, then there exists `mask < 2 ^ vcTotalBits C.length` with
`vcCheckMask G C k mask = true`. -/
theorem vcCheckMask_complete {G : Graph} {C : List ℕ}
    (hC_nd : C.Nodup) (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hC_vc : G.induced.IsVertexCover {v : {u // u ∈ G.vertices} | v.1 ∈ C})
    {k : ℕ} (hx : (⟨G, k⟩ : MaxMinFVSInstance) ∈ MaxMinFVS) :
    ∃ mask < 2 ^ vcTotalBits C.length, vcCheckMask G C k mask = true := by
  classical
  obtain ⟨m0, Z2_list, hm0_lt, hZ2_sub, hZ2_nd, hs_le_r, hk_add_s_le, hm0_s, hF0_acyc,
    hMust0_sub_Z2, hMust0_le_s, hZ2_par_adj, hCin_choice⟩ :=
    vcCheckMask_build_m0 hC_nd hCV hC_vc hx
  let t : ℕ := C.length
  let w : ℕ := vcBitWidth t
  have hw_pos : 1 ≤ w := vcBitWidth_pos t
  have h2t1_lt : 2 * t + 1 < 2 ^ w := lt_two_pow_vcBitWidth t
  let C_in0 : List ℕ := maskSubset C m0 0
  let C_out0 : List ℕ := maskSubsetCompl C m0 0
  let r : ℕ := C_out0.length
  let s : ℕ := Z2_list.length
  let I2 : List ℕ := highDegIndep G C C_out0
  let F0 : Graph := vcAbstractGraph G C m0
  let Must0 : List ℕ := vcMustVerts G C m0
  have hCin0_len_le : C_in0.length ≤ t := (maskSubset_sublist C m0 0).length_le
  have hr_le_t : r ≤ t := (maskSubsetCompl_sublist C m0 0).length_le
  have hs_le_I2 : s ≤ I2.length := hZ2_sub.length_le
  have hMust0_nd : Must0.Nodup := (highDegIndep_nodup G C C_out0).filter _
  let mslot0 : ℕ → ℕ := fun i =>
    if hi : i < Must0.length then Z2_list.idxOf Must0[i] else 0
  have hmslot0_lt : ∀ i < Must0.length, mslot0 i < s := fun i hi => by
    simp only [mslot0, hi, ↓reduceDIte]
    exact List.idxOf_lt_length_iff.mpr (hMust0_sub_Z2 _ (List.getElem_mem hi))
  have hmslot0_get : ∀ i (hi : i < Must0.length), Z2_list[mslot0 i]'(hmslot0_lt i hi) = Must0[i] :=
    fun i hi => by
      simp only [mslot0, hi, ↓reduceDIte]
      exact List.getElem_idxOf
        (List.idxOf_lt_length_iff.mpr (hMust0_sub_Z2 _ (List.getElem_mem hi)))
  let j1_0 : ℕ → ℕ := fun i => (hCin_choice i).choose
  let j2_0 : ℕ → ℕ := fun i => (hCin_choice i).choose_spec.choose
  have hj1_le : ∀ i, j1_0 i ≤ s := fun i => (hCin_choice i).choose_spec.choose_spec.1
  have hj2_le : ∀ i, j2_0 i ≤ s := fun i => (hCin_choice i).choose_spec.choose_spec.2.1
  have hCin_spec : ∀ i < C_in0.length, _ := fun i hi =>
    (hCin_choice i).choose_spec.choose_spec.2.2 hi
  -- Pack `(j1_0, j2_0, mslot0)` into `m1 < 2 ^ (3 * t * w)` and form `mask = m0 + 2^A * m1`.
  let A_bits : ℕ := t + (1 + 2 * t) * w
  let fBits1 : ℕ → Bool := fun bit =>
    let q := bit / w
    let rem := bit % w
    if q < 2 * t then
      (if q % 2 = 0 then j1_0 (q / 2) else j2_0 (q / 2)).testBit rem
    else
      (mslot0 (q - 2 * t)).testBit rem
  obtain ⟨m1, hm1_lt, hm1_bits⟩ := exists_nat_testBit_eq (3 * t * w) fBits1
  let mask : ℕ := m0 + 2 ^ A_bits * m1
  have hm0_lt' : m0 < 2 ^ A_bits := hm0_lt
  have hmask_lt : mask < 2 ^ vcTotalBits t := by
    have hsum : A_bits + 3 * t * w = vcTotalBits t := vcTotalBits_split t
    rw [← hsum, pow_add]
    have h1 : m0 + 2 ^ A_bits * m1 < 2 ^ A_bits + 2 ^ A_bits * m1 := by omega
    have h2 : 2 ^ A_bits + 2 ^ A_bits * m1 = 2 ^ A_bits * (m1 + 1) := by ring
    have h3 : 2 ^ A_bits * (m1 + 1) ≤ 2 ^ A_bits * 2 ^ (3 * t * w) :=
      Nat.mul_le_mul_left _ hm1_lt
    omega
  have hmask_lt_A : ∀ b < A_bits, mask.testBit b = m0.testBit b := fun b hb =>
    testBit_add_mul_two_pow_lt hb
  have hmask_Cin : maskSubset C mask 0 = C_in0 :=
    maskSubset_eq_of_testBit_eq fun i hi => by
      rw [zero_add]; exact hmask_lt_A i (by dsimp only [A_bits]; omega)
  have hmask_Cout : maskSubsetCompl C mask 0 = C_out0 :=
    maskSubsetCompl_eq_of_testBit_eq fun i hi => by
      rw [zero_add]; exact hmask_lt_A i (by dsimp only [A_bits]; omega)
  have hm0_s' : vcSlotCount C.length m0 = s := hm0_s
  have hmask_s : vcSlotCount C.length mask = s := by
    rw [← hm0_s']
    exact extractField_congr_mask fun j hj =>
      hmask_lt_A (t + j) (by dsimp only [A_bits]; nlinarith)
  have hmask_par : ∀ a < r + s, vcSlotPar C.length mask a = vcSlotPar C.length m0 a := fun a ha =>
    extractField_congr_mask fun j hj =>
      hmask_lt_A (t + (1 + a) * w + j) (by dsimp only [A_bits]; nlinarith)
  have hmask_F0 : vcAbstractGraph G C mask = F0 :=
    vcAbstractGraph_congr hmask_Cout (hmask_s.trans hm0_s'.symm) (fun a ha =>
      hmask_par a (by rwa [hm0_s'] at ha))
  have hmask_hasCyc : ∀ u, vcHasCycleInF0 G C mask u = vcHasCycleInF0 G C m0 u := fun u =>
    vcHasCycleInF0_congr hmask_Cout (hmask_s.trans hm0_s'.symm) hmask_F0
  have hmask_Must : vcMustVerts G C mask = Must0 :=
    vcMustVerts_congr hmask_Cout hmask_hasCyc
  have hmask_fixed : vcFixedAnchors G C mask = vcFixedAnchors G C m0 :=
    vcFixedAnchors_congr hmask_Cout
  have hmask_hasFixed : ∀ u, vcHasFixedCycle G C mask u = vcHasFixedCycle G C m0 u := fun u =>
    vcHasFixedCycle_congr hmask_Cout (hmask_s.trans hm0_s'.symm) hmask_F0
  have hs_le_t : s ≤ t := le_trans hs_le_r hr_le_t
  have hmask_j1 : ∀ i < C_in0.length, vcWitJ1 C.length mask i = j1_0 i := by
    intro i hi
    have hle : j1_0 i ≤ s := hj1_le i
    refine extractField_eq_of_testBit (by change j1_0 i ≤ 2 * t + 1; omega)
      (by change j1_0 i < 2 ^ w; omega) fun j hj => ?_
    have hoff : t + (1 + 2 * t + 2 * i) * w + j = A_bits + (2 * i * w + j) := by
      dsimp only [A_bits]; ring
    rw [hoff, testBit_add_mul_two_pow_ge hm0_lt', hm1_bits _ (by nlinarith)]
    dsimp only [fBits1]
    have hdiv : (2 * i * w + j) / w = 2 * i := by
      rw [Nat.mul_comm (2 * i) w, Nat.mul_add_div (by omega : 0 < w),
        Nat.div_eq_of_lt hj, add_zero]
    have hmod : (2 * i * w + j) % w = j := by
      rw [Nat.mul_comm (2 * i) w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hlt2t : 2 * i < 2 * t := by omega
    have heven : 2 * i % 2 = 0 := by omega
    have hhalf : 2 * i / 2 = i := by omega
    simp only [hdiv, hmod, hlt2t, ↓reduceIte, heven, hhalf]
  have hmask_j2 : ∀ i < C_in0.length, vcWitJ2 C.length mask i = j2_0 i := by
    intro i hi
    have hle : j2_0 i ≤ s := hj2_le i
    refine extractField_eq_of_testBit (by change j2_0 i ≤ 2 * t + 1; omega)
      (by change j2_0 i < 2 ^ w; omega) fun j hj => ?_
    have hoff : t + (1 + 2 * t + 2 * i + 1) * w + j = A_bits + ((2 * i + 1) * w + j) := by
      dsimp only [A_bits]; ring
    rw [hoff, testBit_add_mul_two_pow_ge hm0_lt', hm1_bits _ (by nlinarith)]
    dsimp only [fBits1]
    have hdiv : ((2 * i + 1) * w + j) / w = 2 * i + 1 := by
      rw [Nat.mul_comm (2 * i + 1) w, Nat.mul_add_div (by omega : 0 < w),
        Nat.div_eq_of_lt hj, add_zero]
    have hmod : ((2 * i + 1) * w + j) % w = j := by
      rw [Nat.mul_comm (2 * i + 1) w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hlt2t : 2 * i + 1 < 2 * t := by omega
    have hodd : ¬ ((2 * i + 1) % 2 = 0) := by omega
    have hhalf : (2 * i + 1) / 2 = i := by omega
    simp only [hdiv, hmod, hlt2t, ↓reduceIte, hodd, hhalf]
  have hmask_ms : ∀ i < Must0.length, vcMustSlot C.length mask i = mslot0 i := by
    intro i hi
    have hlt_s : mslot0 i < s := hmslot0_lt i hi
    refine extractField_eq_of_testBit (by change mslot0 i ≤ 2 * t + 1; omega)
      (by change mslot0 i < 2 ^ w; omega) fun j hj => ?_
    have hoff : t + (1 + 4 * t + i) * w + j = A_bits + ((2 * t + i) * w + j) := by
      dsimp only [A_bits]; ring
    rw [hoff, testBit_add_mul_two_pow_ge hm0_lt', hm1_bits _ (by nlinarith)]
    dsimp only [fBits1]
    have hdiv : ((2 * t + i) * w + j) / w = 2 * t + i := by
      rw [Nat.mul_comm (2 * t + i) w, Nat.mul_add_div (by omega : 0 < w),
        Nat.div_eq_of_lt hj, add_zero]
    have hmod : ((2 * t + i) * w + j) % w = j := by
      rw [Nat.mul_comm (2 * t + i) w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hnot : ¬ (2 * t + i < 2 * t) := by omega
    simp only [hdiv, hmod, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  have hZ2_valid : ∀ (j : ℕ) (hj : j < s), vcValidCand G C mask j (Z2_list[j]'hj) = true := by
    intro j hj
    rw [vcValidCand_eq_true_iff, hmask_Cin, hmask_Cout]
    constructor
    · intro a ha
      rw [hmask_par (r + j) (by omega), hmask_par a (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have hiff := hZ2_par_adj j hj a ha
      cases hB : G.adjBool (Z2_list[j]'hj) (C_out0[a]'ha)
      · rw [eq_comm, decide_eq_false_iff_not]
        intro hp
        have := hiff.mpr hp
        rw [hB] at this; exact nomatch this
      · rw [eq_comm, decide_eq_true_eq]
        exact hiff.mp hB
    · intro i hi
      rw [hmask_j1 i hi, hmask_j2 i hi]
      by_cases hmatch : j1_0 i = j ∨ j2_0 i = j
      · right
        have hgetZ : Z2_list.getD j 0 = Z2_list[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have hsp := hCin_spec i hi
        change (vcHasFixedCycle G C m0 (C_in0.getD i 0) = true ∧ j1_0 i = s ∧ j2_0 i = s) ∨
          (j1_0 i < s ∧ j2_0 i = s ∧ G.adjBool (Z2_list.getD (j1_0 i) 0) (C_in0.getD i 0) = true ∧
            _) ∨
          (j1_0 i < s ∧ j2_0 i < s ∧ j1_0 i ≠ j2_0 i ∧
            G.adjBool (Z2_list.getD (j1_0 i) 0) (C_in0.getD i 0) = true ∧
            G.adjBool (Z2_list.getD (j2_0 i) 0) (C_in0.getD i 0) = true ∧ _) at hsp
        rcases hsp with ⟨_, hj1s, hj2s⟩ | ⟨_, hj2s, hadj1, _⟩ |
            ⟨_, _, _, hadj1, hadj2, _⟩
        · omega
        · rcases hmatch with h1 | h2
          · rw [← hgetZ, ← h1]; exact hadj1
          · omega
        · rcases hmatch with h1 | h2
          · rw [← hgetZ, ← h1]; exact hadj1
          · rw [← hgetZ, ← h2]; exact hadj2
      · exact Or.inl hmatch
  have hH_match_len :
      (vcBipartiteGraph G C mask).maximumMatching.length = (vcFreeSlots G C mask).length := by
    refine vcCheckMask_matching_eq hZ2_nd fun j hj => ?_
    have hj' := List.mem_filter.mp hj
    have hj_lt : j < s := by rw [List.mem_range, hmask_s] at hj'; exact hj'.1
    have hnotUsed : j ∉ vcUsedSlots G C mask := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hj'.2
    have hnotMust : Z2_list[j]'hj_lt ∉ Must0 := by
      intro hM
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hM
      have hms_eq : vcMustSlot C.length mask i = j := by
        rw [hmask_ms i hi]
        have heq := hmslot0_get i hi
        rw [hget] at heq
        exact (List.Nodup.getElem_inj_iff hZ2_nd).mp heq
      apply hnotUsed
      rw [mem_vcUsedSlots_iff, hmask_Must]
      exact ⟨i, hi, hms_eq⟩
    have hcyc_true : vcHasCycleInF0 G C mask (Z2_list[j]'hj_lt) = true := by
      rw [hmask_hasCyc]
      by_contra hf
      have hbf : vcHasCycleInF0 G C m0 (Z2_list[j]'hj_lt) = false := Bool.eq_false_iff.mpr hf
      exact hnotMust (mem_vcMustVerts_iff.mpr ⟨hZ2_sub.subset (List.getElem_mem hj_lt), hbf⟩)
    refine ⟨hj_lt, ?_, hZ2_valid j hj_lt⟩
    rw [mem_vcFreeIndep_iff, hmask_Cout]
    exact ⟨hZ2_sub.subset (List.getElem_mem hj_lt), hcyc_true⟩
  refine ⟨mask, hmask_lt, ?_⟩
  rw [vcCheckMask_eq_true_iff, hmask_Cin, hmask_Cout, hmask_s, hmask_F0, hmask_Must]
  refine ⟨hs_le_r, hs_le_I2, hk_add_s_le, hF0_acyc, hMust0_le_s, ?_, ?_, ?_, ?_, hH_match_len⟩
  · intro i hi
    rw [hmask_ms i hi]; exact hmslot0_lt i hi
  · intro i1 hi1 i2 hi2
    by_cases heq : i1 = i2
    · exact Or.inl heq
    · right
      rw [hmask_ms i1 hi1, hmask_ms i2 hi2]
      intro hms_eq
      have h1 := hmslot0_get i1 hi1
      have h2 := hmslot0_get i2 hi2
      have hMeq : Must0[i1] = Must0[i2] := by
        rw [← h1, ← h2]
        congr 1
      exact heq ((List.Nodup.getElem_inj_iff hMust0_nd).mp hMeq)
  · intro i hi
    rw [hmask_ms i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      ← hmslot0_get i hi]
    exact hZ2_valid (mslot0 i) (hmslot0_lt i hi)
  · intro i hi
    rw [vcCinWitnessOk_eq_true_iff, hmask_Cin, hmask_Cout, hmask_s, hmask_F0, hmask_fixed,
      hmask_hasFixed, hmask_j1 i hi, hmask_j2 i hi]
    rcases hCin_spec i hi with ⟨hfix, _, _⟩ | ⟨hj1, hj2, _, hany⟩ |
        ⟨hj1, hj2, hjne, _, _, hrb⟩
    · exact Or.inl hfix
    · rw [List.any_eq_true] at hany
      obtain ⟨p, hp, hand⟩ := hany
      rw [Bool.and_eq_true] at hand
      exact Or.inr (Or.inl ⟨hj1, hj2, p, hp, hand.1, hand.2⟩)
    · exact Or.inr (Or.inr ⟨hj1, hj2, hjne, hrb⟩)

end CheckerCompleteness

end Papers.arxiv_2208_01953
