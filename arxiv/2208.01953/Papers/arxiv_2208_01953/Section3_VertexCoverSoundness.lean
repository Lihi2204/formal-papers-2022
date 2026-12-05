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
# Section 3: Soundness of the Vertex-Cover FPT Checker

Proves `vcCheckMask_sound`: whenever `C` is a duplicate-free vertex cover of `G.induced` and
`vcCheckMask G C k mask = true`, the instance `(G, k)` belongs to `MaxMinFVS`.

## Main results

* `Papers.arxiv_2208_01953.vcCheckMask_sound`: soundness of the Section 3 bitmask verifier.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity

/-- Step 1 of soundness: extract an injective slot realization `φ : Fin s → I₂` covering `Must`
and satisfying `vcValidCand` at every slot `j < s`. -/
private lemma vcCheckMask_extract_slot {G : Graph} {C : List ℕ} {mask : ℕ}
    (hms_lt : ∀ i < (vcMustVerts G C mask).length,
      vcMustSlot C.length mask i < vcSlotCount C.length mask)
    (hms_inj : ∀ i1 < (vcMustVerts G C mask).length, ∀ i2 < (vcMustVerts G C mask).length,
      i1 = i2 ∨ vcMustSlot C.length mask i1 ≠ vcMustSlot C.length mask i2)
    (hms_valid : ∀ i < (vcMustVerts G C mask).length,
      vcValidCand G C mask (vcMustSlot C.length mask i)
        ((vcMustVerts G C mask).getD i 0) = true)
    (hmatch_len : (vcBipartiteGraph G C mask).maximumMatching.length =
      (vcFreeSlots G C mask).length) :
    ∃ φ : Fin (vcSlotCount C.length mask) → ℕ,
      (∀ j, φ j ∈ highDegIndep G C (maskSubsetCompl C mask 0)) ∧
      (∀ j, vcValidCand G C mask j.1 (φ j) = true) ∧
      Function.Injective φ ∧
      (∀ u ∈ vcMustVerts G C mask, ∃ j, φ j = u) := by
  classical
  set C_out := maskSubsetCompl C mask 0
  set t := C.length
  set s := vcSlotCount t mask
  set I2 := highDegIndep G C C_out
  set Must := vcMustVerts G C mask
  set used := vcUsedSlots G C mask
  set freeS := vcFreeSlots G C mask
  set freeI := vcFreeIndep G C mask
  set H := vcBipartiteGraph G C mask
  have hM_mem : ∀ e ∈ H.maximumMatching,
      ∃ j ∈ freeS, ∃ idx < freeI.length,
        e = (2 * j, 2 * idx + 1) ∧ vcValidCand G C mask j (freeI.getD idx 0) = true := by
    intro e he
    have heE := (mem_vcBipartiteGraph_edges_iff (G := G) (C := C) (mask := mask)).mp
      (Graph.of_mem_maximumMatching he).1
    obtain ⟨j, hj, idx, hidx, hval, rfl⟩ := heE
    exact ⟨j, hj, idx, hidx, rfl, hval⟩
  have hH_leftV : ∀ j ∈ freeS, 2 * j ∈ H.vertices := fun j hj =>
    (mem_vcBipartiteGraph_vertices_iff (G := G) (C := C) (mask := mask)).mpr (Or.inl ⟨j, hj, rfl⟩)
  have hH_rightV : ∀ idx < freeI.length, 2 * idx + 1 ∈ H.vertices := fun idx hidx =>
    (mem_vcBipartiteGraph_vertices_iff (G := G) (C := C) (mask := mask)).mpr
      (Or.inr ⟨idx, hidx, rfl⟩)
  have hM_isMatch := (Graph.maximumMatchingSubgraph_isMaximumMatching H).isMatching
  have hM_left_inj : ∀ e1 ∈ H.maximumMatching, ∀ e2 ∈ H.maximumMatching,
      e1.1 = e2.1 → e1 = e2 := by
    intro e1 he1 e2 he2 hfst
    obtain ⟨j1, hj1, idx1, hidx1, rfl, _⟩ := hM_mem e1 he1
    obtain ⟨j2, hj2, idx2, hidx2, rfl, _⟩ := hM_mem e2 he2
    dsimp only at hfst
    have hj_eq : j1 = j2 := by omega
    subst hj_eq
    have hadj1 : H.maximumMatchingSubgraph.Adj ⟨2 * j1, hH_leftV j1 hj1⟩
        ⟨2 * idx1 + 1, hH_rightV idx1 hidx1⟩ :=
      (Graph.maximumMatchingSubgraph_adj_iff H _ _).mpr (Or.inl he1)
    have hadj2 : H.maximumMatchingSubgraph.Adj ⟨2 * j1, hH_leftV j1 hj1⟩
        ⟨2 * idx2 + 1, hH_rightV idx2 hidx2⟩ :=
      (Graph.maximumMatchingSubgraph_adj_iff H _ _).mpr (Or.inl he2)
    have hv : (⟨2 * j1, hH_leftV j1 hj1⟩ : {v // v ∈ H.vertices}) ∈
        H.maximumMatchingSubgraph.verts :=
      H.maximumMatchingSubgraph.edge_vert hadj1
    obtain ⟨w, _, huniq⟩ := hM_isMatch hv
    have h1 : (⟨2 * idx1 + 1, hH_rightV idx1 hidx1⟩ : {v // v ∈ H.vertices}) = w :=
      huniq _ hadj1
    have h2 : (⟨2 * idx2 + 1, hH_rightV idx2 hidx2⟩ : {v // v ∈ H.vertices}) = w :=
      huniq _ hadj2
    have hidx_eq : idx1 = idx2 := by
      have := congrArg Subtype.val (h1.trans h2.symm)
      dsimp only at this; omega
    subst hidx_eq; rfl
  have hM_right_inj : ∀ e1 ∈ H.maximumMatching, ∀ e2 ∈ H.maximumMatching,
      e1.2 = e2.2 → e1 = e2 := by
    intro e1 he1 e2 he2 hsnd
    obtain ⟨j1, hj1, idx1, hidx1, rfl, _⟩ := hM_mem e1 he1
    obtain ⟨j2, hj2, idx2, hidx2, rfl, _⟩ := hM_mem e2 he2
    dsimp only at hsnd
    have hidx_eq : idx1 = idx2 := by omega
    subst hidx_eq
    have hadj1 : H.maximumMatchingSubgraph.Adj ⟨2 * idx1 + 1, hH_rightV idx1 hidx1⟩
        ⟨2 * j1, hH_leftV j1 hj1⟩ :=
      (Graph.maximumMatchingSubgraph_adj_iff H _ _).mpr (Or.inr he1)
    have hadj2 : H.maximumMatchingSubgraph.Adj ⟨2 * idx1 + 1, hH_rightV idx1 hidx1⟩
        ⟨2 * j2, hH_leftV j2 hj2⟩ :=
      (Graph.maximumMatchingSubgraph_adj_iff H _ _).mpr (Or.inr he2)
    have hv : (⟨2 * idx1 + 1, hH_rightV idx1 hidx1⟩ : {v // v ∈ H.vertices}) ∈
        H.maximumMatchingSubgraph.verts :=
      H.maximumMatchingSubgraph.edge_vert hadj1
    obtain ⟨w, _, huniq⟩ := hM_isMatch hv
    have h1 := huniq _ hadj1
    have h2 := huniq _ hadj2
    have hj_eq : j1 = j2 := by
      have := congrArg Subtype.val (h1.trans h2.symm)
      dsimp only at this; omega
    subst hj_eq; rfl
  let matchedL : Finset ℕ :=
    freeS.toFinset.filter fun j => ∃ idx < freeI.length, (2 * j, 2 * idx + 1) ∈ H.maximumMatching
  have hmatchedL_eq : matchedL = freeS.toFinset := by
    have hsub : matchedL ⊆ freeS.toFinset := Finset.filter_subset _ _
    have hcard_ge : freeS.toFinset.card ≤ matchedL.card := by
      have hfs_nd : freeS.Nodup := List.nodup_range.filter _
      rw [List.toFinset_card_of_nodup hfs_nd, ← hmatch_len, Graph.length_maximumMatching]
      let Efin : Finset (Sym2 {v // v ∈ H.vertices}) :=
        H.maximumMatchingSubgraph.edgeSet.toFinset
      have hEcard : H.maximumMatchingSubgraph.edgeSet.ncard = Efin.card := by
        rw [Set.ncard_eq_toFinset_card']
      rw [hEcard]
      have hedge_rep : ∀ e ∈ Efin, ∃ (j : ℕ) (hjM : j ∈ matchedL) (idx : ℕ)
          (hidx : idx < freeI.length),
          (2 * j, 2 * idx + 1) ∈ H.maximumMatching ∧
          e = s((⟨2 * j, hH_leftV j (List.mem_toFinset.mp (Finset.mem_filter.mp hjM).1)⟩ :
            {v // v ∈ H.vertices}), ⟨2 * idx + 1, hH_rightV idx hidx⟩) := by
        intro e he
        have he' : e ∈ H.maximumMatchingSubgraph.edgeSet := Set.mem_toFinset.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : H.maximumMatchingSubgraph.Adj a b := he'
          rcases (Graph.maximumMatchingSubgraph_adj_iff H a b).mp hadj with h1 | h2
          · obtain ⟨j, hj, idx, hidx, heq, _⟩ := hM_mem (a.1, b.1) h1
            have ha : a.1 = 2 * j := congrArg Prod.fst heq
            have hb : b.1 = 2 * idx + 1 := congrArg Prod.snd heq
            have hmemM : (2 * j, 2 * idx + 1) ∈ H.maximumMatching := by rwa [← ha, ← hb]
            have hjM : j ∈ matchedL :=
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj, idx, hidx, hmemM⟩
            refine ⟨j, hjM, idx, hidx, hmemM, ?_⟩
            congr 1 <;> exact Subtype.ext (by assumption)
          · obtain ⟨j, hj, idx, hidx, heq, _⟩ := hM_mem (b.1, a.1) h2
            have hb : b.1 = 2 * j := congrArg Prod.fst heq
            have ha : a.1 = 2 * idx + 1 := congrArg Prod.snd heq
            have hmemM : (2 * j, 2 * idx + 1) ∈ H.maximumMatching := by rwa [← hb, ← ha]
            have hjM : j ∈ matchedL :=
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj, idx, hidx, hmemM⟩
            refine ⟨j, hjM, idx, hidx, hmemM, ?_⟩
            rw [Sym2.eq_swap]
            congr 1 <;> exact Subtype.ext (by assumption)
      refine Finset.card_le_card_of_injOn
        (fun e => if he : e ∈ Efin then (hedge_rep e he).choose else 0)
        (fun e he => by
          have he' : e ∈ Efin := Finset.mem_coe.mp he
          simp only [he', ↓reduceDIte, Finset.mem_coe]
          exact (hedge_rep e he').choose_spec.choose)
        (fun e1 he1 e2 he2 hEq => by
          have he1' : e1 ∈ Efin := Finset.mem_coe.mp he1
          have he2' : e2 ∈ Efin := Finset.mem_coe.mp he2
          simp only [he1', he2', ↓reduceDIte] at hEq
          obtain ⟨hjM1, idx1, hidx1, hM1, he1_eq⟩ := (hedge_rep e1 he1').choose_spec
          obtain ⟨hjM2, idx2, hidx2, hM2, he2_eq⟩ := (hedge_rep e2 he2').choose_spec
          have hpair := hM_left_inj _ hM1 _ hM2 (by dsimp only; omega)
          have hidx_eq : idx1 = idx2 := by
            have := congrArg Prod.snd hpair; dsimp only at this; omega
          rw [he1_eq, he2_eq]
          congr 1
          · exact Subtype.ext (by dsimp only; omega)
          · exact Subtype.ext (by dsimp only; omega))
    exact Finset.eq_of_subset_of_card_le hsub hcard_ge
  have hfree_matched : ∀ j ∈ freeS,
      ∃ idx < freeI.length, (2 * j, 2 * idx + 1) ∈ H.maximumMatching ∧
        vcValidCand G C mask j (freeI.getD idx 0) = true := by
    intro j hj
    have hjM : j ∈ matchedL := hmatchedL_eq ▸ List.mem_toFinset.mpr hj
    obtain ⟨idx, hidx, hmem⟩ := (Finset.mem_filter.mp hjM).2
    obtain ⟨j', _, idx', hidx', heq, hval⟩ := hM_mem _ hmem
    have hjj : j = j' := by have := congrArg Prod.fst heq; dsimp only at this; omega
    have hii : idx = idx' := by have := congrArg Prod.snd heq; dsimp only at this; omega
    subst hjj; subst hii
    exact ⟨idx, hidx, hmem, hval⟩
  have hMust_nd : Must.Nodup := (highDegIndep_nodup G C C_out).filter _
  have hfreeI_nd : freeI.Nodup := (highDegIndep_nodup G C C_out).filter _
  have hMust_disj_freeI : ∀ u, u ∈ Must → u ∉ freeI := fun u h1 h2 => by
    have b1 := (List.mem_filter.mp h1).2
    have b2 := (List.mem_filter.mp h2).2
    simp only [Bool.not_eq_true'] at b1
    rw [b1] at b2
    exact nomatch b2
  have hslot_spec : ∀ j : Fin s,
      ∃ u : ℕ, u ∈ I2 ∧ vcValidCand G C mask j.1 u = true ∧
        ((j.1 ∈ used → ∃ i < Must.length, vcMustSlot t mask i = j.1 ∧ u = Must.getD i 0) ∧
         (j.1 ∉ used → ∃ idx < freeI.length,
            (2 * j.1, 2 * idx + 1) ∈ H.maximumMatching ∧ u = freeI.getD idx 0)) := by
    intro j
    by_cases hju : j.1 ∈ used
    · obtain ⟨i, hi, hms_eq⟩ := mem_vcUsedSlots_iff.mp hju
      have hget : Must.getD i 0 = Must[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      refine ⟨Must.getD i 0, (mem_vcMustVerts_iff.mp (hget ▸ List.getElem_mem hi)).1,
        hms_eq ▸ hms_valid i hi, ⟨fun _ => ⟨i, hi, hms_eq, rfl⟩, fun h => (h (
          mem_vcUsedSlots_iff.mpr ⟨i, hi, hms_eq⟩)).elim⟩⟩
    · have hjf : j.1 ∈ freeS := mem_vcFreeSlots_iff.mpr ⟨j.2, hju⟩
      obtain ⟨idx, hidx, hmemM, hval⟩ := hfree_matched j.1 hjf
      have hget : freeI.getD idx 0 = freeI[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      refine ⟨freeI.getD idx 0, (List.mem_filter.mp (hget ▸ List.getElem_mem hidx)).1, hval,
        ⟨fun h => (hju h).elim, fun _ => ⟨idx, hidx, hmemM, rfl⟩⟩⟩
  let φ : Fin s → ℕ := fun j => (hslot_spec j).choose
  refine ⟨φ, fun j => (hslot_spec j).choose_spec.1, fun j => (hslot_spec j).choose_spec.2.1, ?_, ?_⟩
  · intro j1 j2 heq
    by_cases h1 : j1.1 ∈ used <;> by_cases h2 : j2.1 ∈ used
    · obtain ⟨i1, hi1, hms1, hu1⟩ := (hslot_spec j1).choose_spec.2.2.1 h1
      obtain ⟨i2, hi2, hms2, hu2⟩ := (hslot_spec j2).choose_spec.2.2.1 h2
      have hg1 : Must.getD i1 0 = Must[i1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
      have hg2 : Must.getD i2 0 = Must[i2] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      have hMeq : Must[i1] = Must[i2] := by rw [← hg1, ← hg2, ← hu1, ← hu2]; exact heq
      have hi_eq : i1 = i2 := (List.Nodup.getElem_inj_iff hMust_nd).mp hMeq
      exact Fin.ext (by rw [← hms1, ← hms2, hi_eq])
    · obtain ⟨i1, hi1, _, hu1⟩ := (hslot_spec j1).choose_spec.2.2.1 h1
      obtain ⟨idx2, hidx2, _, hu2⟩ := (hslot_spec j2).choose_spec.2.2.2 h2
      have hM1 : φ j1 ∈ Must := by
        dsimp only [φ]
        rw [hu1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
        exact List.getElem_mem hi1
      have hF2 : φ j2 ∈ freeI := by
        dsimp only [φ]
        rw [hu2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2, Option.getD_some]
        exact List.getElem_mem hidx2
      exact (hMust_disj_freeI (φ j1) hM1 (heq ▸ hF2)).elim
    · obtain ⟨idx1, hidx1, _, hu1⟩ := (hslot_spec j1).choose_spec.2.2.2 h1
      obtain ⟨i2, hi2, _, hu2⟩ := (hslot_spec j2).choose_spec.2.2.1 h2
      have hF1 : φ j1 ∈ freeI := by
        dsimp only [φ]
        rw [hu1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1, Option.getD_some]
        exact List.getElem_mem hidx1
      have hM2 : φ j2 ∈ Must := by
        dsimp only [φ]
        rw [hu2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
        exact List.getElem_mem hi2
      exact (hMust_disj_freeI (φ j2) hM2 (heq.symm ▸ hF1)).elim
    · obtain ⟨idx1, hidx1, hM1, hu1⟩ := (hslot_spec j1).choose_spec.2.2.2 h1
      obtain ⟨idx2, hidx2, hM2, hu2⟩ := (hslot_spec j2).choose_spec.2.2.2 h2
      have hg1 : freeI.getD idx1 0 = freeI[idx1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1, Option.getD_some]
      have hg2 : freeI.getD idx2 0 = freeI[idx2] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2, Option.getD_some]
      have hFeq : freeI[idx1] = freeI[idx2] := by rw [← hg1, ← hg2, ← hu1, ← hu2]; exact heq
      have hidx_eq : idx1 = idx2 := (List.Nodup.getElem_inj_iff hfreeI_nd).mp hFeq
      have hpair := hM_right_inj _ hM1 _ hM2 (by dsimp only; omega)
      have hj_eq : j1.1 = j2.1 := by have := congrArg Prod.fst hpair; dsimp only at this; omega
      exact Fin.ext hj_eq
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    let j : Fin s := ⟨vcMustSlot t mask i, hms_lt i hi⟩
    have hju : j.1 ∈ used := mem_vcUsedSlots_iff.mpr ⟨i, hi, rfl⟩
    obtain ⟨i', hi', hms', hφ_eq⟩ := (hslot_spec j).choose_spec.2.2.1 hju
    have hi_eq : i' = i := by
      rcases hms_inj i' hi' i hi with h | h
      · exact h
      · exact (h hms').elim
    subst hi_eq
    refine ⟨j, ?_⟩
    dsimp only [φ]
    rw [hφ_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Soundness of `vcCheckMask`**: if `C` is a duplicate-free vertex cover of `G.induced` and
`vcCheckMask G C k mask = true`, then `(G, k) ∈ MaxMinFVS`. -/
theorem vcCheckMask_sound {G : Graph} {C : List ℕ}
    (hC_nd : C.Nodup) (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hC_vc : G.induced.IsVertexCover {v : {u // u ∈ G.vertices} | v.1 ∈ C})
    {k mask : ℕ} (hchk : vcCheckMask G C k mask = true) :
    (⟨G, k⟩ : MaxMinFVSInstance) ∈ MaxMinFVS := by
  classical
  set C_in := maskSubset C mask 0
  set C_out := maskSubsetCompl C mask 0
  set r := C_out.length
  set t := C.length
  set s := vcSlotCount t mask
  set I0 := lowDegIndep G C C_out
  set I2 := highDegIndep G C C_out
  set F0 := vcAbstractGraph G C mask
  set Must := vcMustVerts G C mask
  have hF0_verts : F0.vertices = List.range (r + s) := vcAbstractGraph_vertices G C mask
  obtain ⟨hs_le_r, hs_le_I2, hk_le, hF0_acyc_b, hMust_le_s, hms_lt, hms_inj, hms_valid,
    hCin_wit, hmatch_len⟩ := vcCheckMask_eq_true_iff.mp hchk
  change s ≤ r at hs_le_r
  change s ≤ I2.length at hs_le_I2
  change k + s ≤ C_in.length + I2.length at hk_le
  change isAcyclicBool F0 (List.range (r + s)) = true at hF0_acyc_b
  change Must.length ≤ s at hMust_le_s
  obtain ⟨φ, hφ_I2, hφ_valid, hφ_inj, hMust_covered⟩ :=
    vcCheckMask_extract_slot hms_lt hms_inj hms_valid hmatch_len
  have hφ_V : ∀ j : Fin s, φ j ∈ G.vertices := fun j => (mem_highDegIndep_iff.mp (hφ_I2 j)).1
  have hφ_notC : ∀ j : Fin s, φ j ∉ C := fun j => (mem_highDegIndep_iff.mp (hφ_I2 j)).2.1
  -- Step 2: Construct the candidate minimal FVS `S` and verify `k ≤ S.card`.
  let Z2 : Finset {v // v ∈ G.vertices} :=
    Finset.univ.image fun j : Fin s => (⟨φ j, hφ_V j⟩ : {v // v ∈ G.vertices})
  have hZ2_card : Z2.card = s := by
    rw [Finset.card_image_of_injective _ (fun a b h => hφ_inj (congrArg Subtype.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hZ2_I2 : ∀ v ∈ Z2, v.1 ∈ I2 := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hφ_I2 j
  let S : Finset {v // v ∈ G.vertices} :=
    Finset.univ.filter fun v => v.1 ∈ C_in ∨ (v.1 ∈ I2 ∧ v ∉ Z2)
  have hCin_nd : C_in.Nodup := hC_nd.sublist (maskSubset_sublist C mask 0)
  have hCout_nd : C_out.Nodup := hC_nd.sublist (maskSubsetCompl_sublist C mask 0)
  have hI2_nd : I2.Nodup := highDegIndep_nodup G C C_out
  have hS_card : S.card + s = C_in.length + I2.length := by
    let SCin : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ C_in
    let SI2 : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ I2
    have hSCin_card : SCin.card = C_in.length := by
      rw [← List.toFinset_card_of_nodup hCin_nd]
      refine Finset.card_bij (fun v _ => v.1)
        (fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      have hw' := List.mem_toFinset.mp hw
      exact ⟨⟨w, hCV w ((maskSubset_sublist C mask 0).subset hw')⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩
    have hSI2_card : SI2.card = I2.length := by
      rw [← List.toFinset_card_of_nodup hI2_nd]
      refine Finset.card_bij (fun v _ => v.1)
        (fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      have hw' := List.mem_toFinset.mp hw
      exact ⟨⟨w, (mem_highDegIndep_iff.mp hw').1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩
    have hZ2_sub : Z2 ⊆ SI2 := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ2_I2 v hv⟩
    have hdisj : Disjoint SCin (SI2 \ Z2) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hvC : v.1 ∈ C := (maskSubset_sublist C mask 0).subset (Finset.mem_filter.mp h1).2
      have hvI2 : v.1 ∈ I2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
      exact (mem_highDegIndep_iff.mp hvI2).2.1 hvC
    have hS_eq : S = SCin ∪ (SI2 \ Z2) := by
      ext v; simp [S, SCin, SI2]
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hZ2_sub, hSCin_card, hSI2_card, hZ2_card]
    have hle : s ≤ I2.length := hs_le_I2
    omega
  -- Step 3: Characterize `Sᶜ = C_out ∪ I₀ ∪ Z₂` and build `isoF0 : F0.induced ≃g G[C_out ∪ Z₂]`.
  let Aset : Set {v // v ∈ G.vertices} :=
    {v : {u // u ∈ G.vertices} | v.1 ∈ C_out} ∪ (Z2 : Set _)
  let Bfin : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ I0
  have hSc_eq : (S : Set {v // v ∈ G.vertices})ᶜ = Aset ∪ (Bfin : Set _) := by
    ext v
    simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and, not_not, Set.mem_union, Aset, Set.mem_ofPred_eq, Bfin]
    constructor
    · rintro ⟨hnotCin, hI2Z2⟩
      by_cases hvC : v.1 ∈ C
      · exact Or.inl (Or.inl ((mem_maskSubset_or_compl mask 0 v.1 hvC).resolve_left hnotCin))
      · by_cases hvI2 : v.1 ∈ I2
        · exact Or.inl (Or.inr (hI2Z2 hvI2))
        · right
          rw [mem_lowDegIndep_iff]
          refine ⟨v.2, hvC, ?_⟩
          by_contra hge; push Not at hge
          exact hvI2 (mem_highDegIndep_iff.mpr ⟨v.2, hvC, hge⟩)
    · rintro ((hvCout | hvZ2) | hvI0)
      · have hvC : v.1 ∈ C := (maskSubsetCompl_sublist C mask 0).subset hvCout
        exact ⟨fun h => maskSubset_disjoint_compl hC_nd mask 0 v.1 h hvCout,
          fun hI2 => ((mem_highDegIndep_iff.mp hI2).2.1 hvC).elim⟩
      · have hvnotC : v.1 ∉ C := (mem_highDegIndep_iff.mp (hZ2_I2 v hvZ2)).2.1
        exact ⟨fun h => hvnotC ((maskSubset_sublist C mask 0).subset h), fun _ => hvZ2⟩
      · have hv' := mem_lowDegIndep_iff.mp hvI0
        refine ⟨fun h => hv'.2.1 ((maskSubset_sublist C mask 0).subset h), fun hI2 => ?_⟩
        have := (mem_highDegIndep_iff.mp hI2).2.2
        omega
  have hCout_disj_Z2 : ∀ (a : ℕ) (ha : a < r), ∀ j : Fin s, C_out[a]'ha ≠ φ j := fun a ha j heq =>
    hφ_notC j (heq ▸ (maskSubsetCompl_sublist C mask 0).subset (List.getElem_mem ha))
  let fF0 : {x // x ∈ F0.vertices} → {v // v ∈ Aset} := fun x =>
    if hx : x.1 < r then
      ⟨⟨C_out[x.1]'hx, hCV _ ((maskSubsetCompl_sublist C mask 0).subset (List.getElem_mem hx))⟩,
        Or.inl (List.getElem_mem hx)⟩
    else
      let j : Fin s := ⟨x.1 - r, by
        have hx' : x.1 < r + s := List.mem_range.mp (hF0_verts ▸ x.2)
        omega⟩
      ⟨⟨φ j, hφ_V j⟩, Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hfF0_inj : Function.Injective fF0 := by
    intro x y hxy
    dsimp only [fF0] at hxy
    split_ifs at hxy with hx hy hy
    · have hval : C_out[x.1]'hx = C_out[y.1]'hy := congrArg (fun z => z.1.1) hxy
      exact Subtype.ext ((List.Nodup.getElem_inj_iff hCout_nd).mp hval)
    · exact (hCout_disj_Z2 x.1 hx ⟨y.1 - r, _⟩ (congrArg (fun z => z.1.1) hxy)).elim
    · exact (hCout_disj_Z2 y.1 hy ⟨x.1 - r, _⟩ (congrArg (fun z => z.1.1) hxy).symm).elim
    · have hval : φ ⟨x.1 - r, _⟩ = φ ⟨y.1 - r, _⟩ := congrArg (fun z => z.1.1) hxy
      have := congrArg Fin.val (hφ_inj hval)
      dsimp only at this
      exact Subtype.ext (by omega)
  have hfF0_surj : Function.Surjective fF0 := by
    rintro ⟨v, hv | hv⟩
    · obtain ⟨a, ha, hget⟩ := List.mem_iff_getElem.mp hv
      have haV : a ∈ F0.vertices := hF0_verts.symm ▸ List.mem_range.mpr (by omega)
      refine ⟨⟨a, haV⟩, ?_⟩
      dsimp only [fF0]
      have har : a < r := ha
      simp only [har, ↓reduceDIte]
      exact Subtype.ext (Subtype.ext hget)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hjV : r + j.1 ∈ F0.vertices := hF0_verts.symm ▸ List.mem_range.mpr (by omega)
      refine ⟨⟨r + j.1, hjV⟩, ?_⟩
      dsimp only [fF0]
      have hnot : ¬ (r + j.1 < r) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨r + j.1 - r, by omega⟩ : Fin s) = j := Fin.ext (Nat.add_sub_cancel_left r j.1)
      exact Subtype.ext (Subtype.ext (congrArg φ hsub))
  have hvalid_out : ∀ (j : Fin s) (a : ℕ) (ha : a < r),
      G.adjBool (φ j) (C_out[a]'ha) = true ↔
        vcSlotPar t mask (r + j.1) = a ∨ vcSlotPar t mask a = r + j.1 := by
    intro j a ha
    have h1 := (vcValidCand_eq_true_iff.mp (hφ_valid j)).1 a ha
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some] at h1
    change G.adjBool (φ j) (C_out[a]'ha) = decide (vcSlotPar t mask (r + j.1) = a ∨
      vcSlotPar t mask a = r + j.1) at h1
    rw [h1, decide_eq_true_eq]
  have hvalid_in : ∀ (j : Fin s) (i : ℕ) (hi : i < C_in.length),
      (vcWitJ1 t mask i = j.1 ∨ vcWitJ2 t mask i = j.1) →
      G.adjBool (φ j) (C_in[i]) = true := by
    intro j i hi hmatch
    have h2 := (vcValidCand_eq_true_iff.mp (hφ_valid j)).2 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h2
    exact h2.resolve_left (fun h => h hmatch)
  let isoF0 : F0.induced ≃g G.induced.induce Aset :=
    { toEquiv := Equiv.ofBijective fF0 ⟨hfF0_inj, hfF0_surj⟩
      map_rel_iff' := by
        intro x y
        change (G.induced.induce Aset).Adj (fF0 x) (fF0 y) ↔ F0.induced.Adj x y
        have hiff := vcAbstractGraph_adj_iff G C mask (x := x) (y := y)
        dsimp only at hiff
        change F0.induced.Adj x y ↔
            (x.1 < r ∧ y.1 < r ∧ G.adjBool (C_out.getD x.1 0) (C_out.getD y.1 0) = true) ∨
            (x.1 < r ∧ r ≤ y.1 ∧ (vcSlotPar t mask y.1 = x.1 ∨ vcSlotPar t mask x.1 = y.1)) ∨
            (r ≤ x.1 ∧ y.1 < r ∧ (vcSlotPar t mask x.1 = y.1 ∨ vcSlotPar t mask y.1 = x.1)) at hiff
        rw [hiff]
        dsimp only [fF0]
        split_ifs with hx hy hy
        · have hxget : C_out.getD x.1 0 = C_out[x.1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
          have hyget : C_out.getD y.1 0 = C_out[y.1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, Option.getD_some]
          constructor
          · intro hadj
            exact Or.inl ⟨hx, hy, by rw [hxget, hyget]; exact (G.adjBool_eq_true_iff _ _).mpr hadj⟩
          · rintro (⟨_, _, hadj⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
            · rw [hxget, hyget] at hadj
              exact (G.adjBool_eq_true_iff _ _).mp hadj
            · omega
            · omega
        · have hyr : r ≤ y.1 := Nat.le_of_not_lt hy
          have hsub : r + (y.1 - r) = y.1 := by omega
          constructor
          · intro hadj
            have hadjB : G.adjBool (φ ⟨y.1 - r, _⟩) C_out[x.1] = true :=
              (G.adjBool_eq_true_iff _ _).mpr hadj.symm
            have hpar := (hvalid_out ⟨y.1 - r, _⟩ x.1 hx).mp hadjB
            rw [hsub] at hpar
            exact Or.inr (Or.inl ⟨hx, hyr, hpar⟩)
          · rintro (⟨_, h, _⟩ | ⟨_, _, hpar⟩ | ⟨h, _, _⟩)
            · omega
            · rw [← hsub] at hpar
              have hyj : y.1 - r < s := by
                have := List.mem_range.mp (by rw [← hF0_verts]; exact y.2); omega
              have hadjB := (hvalid_out ⟨y.1 - r, hyj⟩ x.1 hx).mpr hpar
              exact ((G.adjBool_eq_true_iff _ _).mp hadjB).symm
            · omega
        · have hxr : r ≤ x.1 := Nat.le_of_not_lt hx
          have hsub : r + (x.1 - r) = x.1 := by omega
          constructor
          · intro hadj
            have hadjB : G.adjBool (φ ⟨x.1 - r, _⟩) C_out[y.1] = true :=
              (G.adjBool_eq_true_iff _ _).mpr hadj
            have hpar := (hvalid_out ⟨x.1 - r, _⟩ y.1 hy).mp hadjB
            rw [hsub] at hpar
            exact Or.inr (Or.inr ⟨hxr, hy, hpar⟩)
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hpar⟩)
            · omega
            · omega
            · rw [← hsub] at hpar
              have hxj : x.1 - r < s := by
                have := List.mem_range.mp (by rw [← hF0_verts]; exact x.2); omega
              have hadjB := (hvalid_out ⟨x.1 - r, hxj⟩ y.1 hy).mpr hpar
              exact (G.adjBool_eq_true_iff _ _).mp hadjB
        · constructor
          · intro hadj
            rcases hC_vc hadj with h | h
            · exact (hφ_notC _ h).elim
            · exact (hφ_notC _ h).elim
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) <;> omega }
  -- Step 4: `S` is a feedback vertex set of `G.induced`.
  have hF0_acyc : F0.induced.IsAcyclic := by
    have h1 := (isAcyclicBool_eq_true_iff F0 (List.range (r + s))).mp hF0_acyc_b
    let emb : F0.induced ↪g F0.toSimpleGraph.induce {v | v ∈ List.range (r + s)} :=
      { toFun := fun v => ⟨v.1, v.2⟩
        inj' := fun _ _ h => Subtype.ext (congrArg Subtype.val h)
        map_rel_iff' := Iff.rfl }
    exact h1.embedding emb
  have hA_acyc : (G.induced.induce Aset).IsAcyclic := isoF0.isAcyclic_iff.mp hF0_acyc
  have hSc_acyc : (G.induced.induce (S : Set {v // v ∈ G.vertices})ᶜ).IsAcyclic := by
    rw [hSc_eq]
    refine isAcyclic_induce_union_indep_deg_le_one hA_acyc ?_ ?_
    · intro u hu v hv huv
      have huI0 := mem_lowDegIndep_iff.mp (Finset.mem_filter.mp hu).2
      have hvI0 := mem_lowDegIndep_iff.mp (Finset.mem_filter.mp hv).2
      rcases hC_vc huv with h | h
      · exact huI0.2.1 h
      · exact hvI0.2.1 h
    · intro u hu x hx y hy hux huy
      have huI0 := mem_lowDegIndep_iff.mp (Finset.mem_filter.mp hu).2
      have hxC : x.1 ∈ C_out := by
        rcases hx with h | h
        · exact h
        · rcases hC_vc hux with h1 | h2
          · exact (huI0.2.1 h1).elim
          · exact ((mem_highDegIndep_iff.mp (hZ2_I2 x h)).2.1 h2).elim
      have hyC : y.1 ∈ C_out := by
        rcases hy with h | h
        · exact h
        · rcases hC_vc huy with h1 | h2
          · exact (huI0.2.1 h1).elim
          · exact ((mem_highDegIndep_iff.mp (hZ2_I2 y h)).2.1 h2).elim
      by_contra hne
      have hpair : ({x.1, y.1} : Finset ℕ) ⊆ (C_out.filter fun c => G.adjBool u.1 c).toFinset := by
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
  have hA_sub_Sc : Aset ⊆ (S : Set {v // v ∈ G.vertices})ᶜ := by
    rw [hSc_eq]; exact Set.subset_union_left
  have hreach_F0_to_Sc : ∀ a b : ℕ, (ha : a < r + s) → (hb : b < r + s) →
      reachableBool F0 (List.range (r + s)) a b = true →
      (G.induced.induce (S : Set {v // v ∈ G.vertices})ᶜ).Reachable
        ⟨(fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr ha⟩).1,
          hA_sub_Sc (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr ha⟩).2⟩
        ⟨(fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr hb⟩).1,
          hA_sub_Sc (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr hb⟩).2⟩ := by
    intro a b ha hb hrb
    have hreach_top := (reachableBool_eq_true_iff F0 (List.range (r + s))
      (List.mem_range.mpr ha) (List.mem_range.mpr hb)).mp hrb
    let he : F0.toSimpleGraph.induce {x | x ∈ List.range (r + s)} ≃g F0.induced :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hreach_F0 : F0.induced.Reachable ⟨a, hF0_verts.symm ▸ List.mem_range.mpr ha⟩
        ⟨b, hF0_verts.symm ▸ List.mem_range.mpr hb⟩ :=
      (he.reachable_iff (u := ⟨a, List.mem_range.mpr ha⟩) (v := ⟨b, List.mem_range.mpr hb⟩)).mp
        hreach_top
    have hreach_A : (G.induced.induce Aset).Reachable
        (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr ha⟩)
        (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr hb⟩) :=
      (isoF0.reachable_iff).mpr hreach_F0
    let inc : G.induced.induce Aset →g G.induced.induce (S : Set {v // v ∈ G.vertices})ᶜ :=
      { toFun := fun v => ⟨v.1, hA_sub_Sc v.2⟩
        map_rel' := id }
    obtain ⟨w⟩ := hreach_A
    exact ⟨w.map inc⟩
  have hfixed_spec : ∀ p ∈ vcFixedAnchors G C mask,
      ∃ (huV : p.1 ∈ G.vertices) (ha : p.2 < r)
        (huSc : (⟨p.1, huV⟩ : {v // v ∈ G.vertices}) ∈ (S : Set _)ᶜ),
        (p.1 ∈ C_out ∨ p.1 ∈ I0) ∧
        (G.induced.induce (S : Set {v // v ∈ G.vertices})ᶜ).Reachable
          ⟨⟨p.1, huV⟩, huSc⟩
          ⟨(fF0 ⟨p.2, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1,
            hA_sub_Sc (fF0 ⟨p.2, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2⟩ := by
    intro p hp
    rcases mem_vcFixedAnchors_iff.mp hp with ⟨a, ha, rfl⟩ | ⟨u, huI0, a, ha, hadjB, rfl⟩
    · have har : a < r := ha
      have hget : C_out.getD a 0 = C_out[a]'har := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem har, Option.getD_some]
      have hmemCout : C_out.getD a 0 ∈ C_out := by rw [hget]; exact List.getElem_mem har
      have huV : C_out.getD a 0 ∈ G.vertices :=
        hCV _ ((maskSubsetCompl_sublist C mask 0).subset hmemCout)
      have huSc : (⟨C_out.getD a 0, huV⟩ : {v // v ∈ G.vertices}) ∈ (S : Set _)ᶜ :=
        hA_sub_Sc (Or.inl hmemCout)
      refine ⟨huV, har, huSc, Or.inl hmemCout, ?_⟩
      have heq : (⟨⟨C_out.getD a 0, huV⟩, huSc⟩ : {v // v ∈ (S : Set _)ᶜ}) =
          ⟨(fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1,
            hA_sub_Sc (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2⟩ := by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [fF0]; simp only [har, ↓reduceDIte]; exact hget
      rw [heq]
    · have har : a < r := ha
      have huV : u ∈ G.vertices := (mem_lowDegIndep_iff.mp huI0).1
      have huSc : (⟨u, huV⟩ : {v // v ∈ G.vertices}) ∈ (S : Set _)ᶜ := by
        rw [hSc_eq]; exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huI0⟩)
      have hget : C_out.getD a 0 = C_out[a]'har := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem har, Option.getD_some]
      refine ⟨huV, har, huSc, Or.inr huI0, ?_⟩
      apply SimpleGraph.Adj.reachable
      change G.induced.Adj ⟨u, huV⟩ (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1
      dsimp only [fF0]; simp only [har, ↓reduceDIte]
      rw [hget] at hadjB
      exact (G.adjBool_eq_true_iff u (C_out[a]'har)).mp hadjB
  -- Step 5: Verify minimality of `S` and conclude `(G, k) ∈ MaxMinFVS`.
  rw [mem_MaxMinFVS_iff]
  refine ⟨S, ?_, by dsimp only; omega⟩
  rw [isMinimalFeedbackVertexSet_iff]
  refine ⟨SimpleGraph.isFeedbackVertexSet_iff.mpr hSc_acyc, fun v hvS hFVS' => ?_⟩
  rw [SimpleGraph.isFeedbackVertexSet_iff] at hFVS'
  have hcompl_eq : ((S : Set {u // u ∈ G.vertices}) \ {v})ᶜ = insert v (S : Set _)ᶜ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Finset.mem_coe]
    by_cases h1 : w ∈ S <;> by_cases h2 : w = v <;> simp [h1, h2]
  rw [hcompl_eq, isAcyclic_induce_insert_iff hSc_acyc (fun h => h hvS)] at hFVS'
  have hvS' := (Finset.mem_filter.mp hvS).2
  rcases hvS' with hvCin | ⟨hvI2, hv_notZ2⟩
  · obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp hvCin
    have hwit := vcCinWitnessOk_eq_true_iff.mp (hCin_wit i hi)
    have hgetD_i : (maskSubset C mask 0).getD i 0 = v.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget_i]
    rcases hwit with hfixed_cyc | ⟨hj1, _, p, hp, hadj_p, hreach_p⟩ |
        ⟨hj1, hj2, hne12, hreach12⟩
    · obtain ⟨p, hp, q, hq, hne_pq, hadj_p, hadj_q, hreach_pq⟩ :=
        vcHasFixedCycle_eq_true_iff.mp hfixed_cyc
      rw [hgetD_i] at hadj_p hadj_q
      obtain ⟨hpV, hpa, hpSc, _, hreach_pa⟩ := hfixed_spec p hp
      obtain ⟨hqV, hqa, hqSc, _, hreach_qa⟩ := hfixed_spec q hq
      have hreach_ab := hreach_F0_to_Sc p.2 q.2 (by omega) (by omega) hreach_pq
      exact hFVS' ⟨p.1, hpV⟩ hpSc ⟨q.1, hqV⟩ hqSc
        (fun h => hne_pq (congrArg Subtype.val h))
        ((G.adjBool_eq_true_iff v.1 p.1).mp hadj_p)
        ((G.adjBool_eq_true_iff v.1 q.1).mp hadj_q)
        ((hreach_pa.trans hreach_ab).trans hreach_qa.symm)
    · rw [hgetD_i] at hadj_p
      obtain ⟨hpV, hpa, hpSc, hp_cls, hreach_pa⟩ := hfixed_spec p hp
      let j1f : Fin s := ⟨vcWitJ1 t mask i, hj1⟩
      have hj1_Sc : (⟨φ j1f, hφ_V j1f⟩ : {u // u ∈ G.vertices}) ∈ (S : Set _)ᶜ :=
        hA_sub_Sc (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j1f)))
      have hne_pj1 : (⟨p.1, hpV⟩ : {u // u ∈ G.vertices}) ≠ ⟨φ j1f, hφ_V j1f⟩ := by
        intro heq
        have hval : p.1 = φ j1f := congrArg Subtype.val heq
        rcases hp_cls with hCout | hI0
        · exact hφ_notC j1f (hval ▸ (maskSubsetCompl_sublist C mask 0).subset hCout)
        · have h1 : (C_out.filter fun c => G.adjBool p.1 c).length < 2 :=
            (mem_lowDegIndep_iff.mp hI0).2.2
          have h2 : 2 ≤ (C_out.filter fun c => G.adjBool (φ j1f) c).length :=
            (mem_highDegIndep_iff.mp (hφ_I2 j1f)).2.2
          rw [hval] at h1; omega
      have hadj_j1 : G.induced.Adj v ⟨φ j1f, hφ_V j1f⟩ := by
        have hB := hvalid_in j1f i hi (Or.inl rfl)
        rw [hget_i] at hB
        exact ((G.adjBool_eq_true_iff (φ j1f) v.1).mp hB).symm
      have hreach_ab := hreach_F0_to_Sc p.2 (r + j1f.1) (by omega) (by omega) hreach_p
      have hfF0_j1 : (⟨(fF0 ⟨r + j1f.1, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1,
            hA_sub_Sc (fF0 ⟨r + j1f.1, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2⟩ :
          {u // u ∈ (S : Set _)ᶜ}) = ⟨⟨φ j1f, hφ_V j1f⟩, hj1_Sc⟩ := by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [fF0]
        have hnot : ¬ (r + j1f.1 < r) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg φ (Fin.ext (Nat.add_sub_cancel_left r j1f.1))
      rw [hfF0_j1] at hreach_ab
      exact hFVS' ⟨p.1, hpV⟩ hpSc ⟨φ j1f, hφ_V j1f⟩ hj1_Sc hne_pj1
        ((G.adjBool_eq_true_iff v.1 p.1).mp hadj_p) hadj_j1 (hreach_pa.trans hreach_ab)
    · let j1f : Fin s := ⟨vcWitJ1 t mask i, hj1⟩
      let j2f : Fin s := ⟨vcWitJ2 t mask i, hj2⟩
      have hj1_Sc : (⟨φ j1f, hφ_V j1f⟩ : {u // u ∈ G.vertices}) ∈ (S : Set _)ᶜ :=
        hA_sub_Sc (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j1f)))
      have hj2_Sc : (⟨φ j2f, hφ_V j2f⟩ : {u // u ∈ G.vertices}) ∈ (S : Set _)ᶜ :=
        hA_sub_Sc (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j2f)))
      have hne_12 : (⟨φ j1f, hφ_V j1f⟩ : {u // u ∈ G.vertices}) ≠ ⟨φ j2f, hφ_V j2f⟩ := fun h =>
        hne12 (congrArg Fin.val (hφ_inj (congrArg Subtype.val h)))
      have hadj_1 : G.induced.Adj v ⟨φ j1f, hφ_V j1f⟩ := by
        have hB := hvalid_in j1f i hi (Or.inl rfl)
        rw [hget_i] at hB
        exact ((G.adjBool_eq_true_iff (φ j1f) v.1).mp hB).symm
      have hadj_2 : G.induced.Adj v ⟨φ j2f, hφ_V j2f⟩ := by
        have hB := hvalid_in j2f i hi (Or.inr rfl)
        rw [hget_i] at hB
        exact ((G.adjBool_eq_true_iff (φ j2f) v.1).mp hB).symm
      have hreach_12 := hreach_F0_to_Sc (r + j1f.1) (r + j2f.1) (by omega) (by omega) hreach12
      have hf1 : (⟨(fF0 ⟨r + j1f.1, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1,
            hA_sub_Sc (fF0 ⟨r + j1f.1, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2⟩ :
          {u // u ∈ (S : Set _)ᶜ}) = ⟨⟨φ j1f, hφ_V j1f⟩, hj1_Sc⟩ := by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [fF0]
        have hnot : ¬ (r + j1f.1 < r) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg φ (Fin.ext (Nat.add_sub_cancel_left r j1f.1))
      have hf2 : (⟨(fF0 ⟨r + j2f.1, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1,
            hA_sub_Sc (fF0 ⟨r + j2f.1, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2⟩ :
          {u // u ∈ (S : Set _)ᶜ}) = ⟨⟨φ j2f, hφ_V j2f⟩, hj2_Sc⟩ := by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [fF0]
        have hnot : ¬ (r + j2f.1 < r) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg φ (Fin.ext (Nat.add_sub_cancel_left r j2f.1))
      rw [hf1, hf2] at hreach_12
      exact hFVS' ⟨φ j1f, hφ_V j1f⟩ hj1_Sc ⟨φ j2f, hφ_V j2f⟩ hj2_Sc hne_12 hadj_1 hadj_2 hreach_12
  · have hv_notMust : v.1 ∉ Must := by
      intro hM
      obtain ⟨j, hj⟩ := hMust_covered v.1 hM
      exact hv_notZ2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Subtype.ext hj⟩)
    have hcyc : vcHasCycleInF0 G C mask v.1 = true := by
      by_contra hf
      have hbf : vcHasCycleInF0 G C mask v.1 = false := Bool.eq_false_iff.mpr hf
      exact hv_notMust (mem_vcMustVerts_iff.mpr ⟨hvI2, hbf⟩)
    obtain ⟨a, ha, b, hb, hab, hadj_a, hadj_b, hreach_ab⟩ := vcHasCycleInF0_eq_true_iff.mp hcyc
    have har : a < r := ha
    have hbr : b < r := hb
    have hget_a : C_out.getD a 0 = C_out[a]'har := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem har, Option.getD_some]
    have hget_b : C_out.getD b 0 = C_out[b]'hbr := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbr, Option.getD_some]
    rw [hget_a] at hadj_a
    rw [hget_b] at hadj_b
    have hreach := hreach_F0_to_Sc a b (by omega) (by omega) hreach_ab
    have hfa_val :
        (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1.1 = C_out[a]'har := by
      dsimp only [fF0]; simp only [har, ↓reduceDIte]
    have hfb_val :
        (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1.1 = C_out[b]'hbr := by
      dsimp only [fF0]; simp only [hbr, ↓reduceDIte]
    have hne : (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1 ≠
        (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1 := fun h =>
      hab ((List.Nodup.getElem_inj_iff hCout_nd).mp (by
        rw [← hfa_val, ← hfb_val]; exact congrArg Subtype.val h))
    have hadj_a' : G.induced.Adj v (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1 :=
      (G.adjBool_eq_true_iff v.1 (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1.1).mp
        (by rw [hfa_val]; exact hadj_a)
    have hadj_b' : G.induced.Adj v (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1 :=
      (G.adjBool_eq_true_iff v.1 (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).1.1).mp
        (by rw [hfb_val]; exact hadj_b)
    exact hFVS' _ (hA_sub_Sc (fF0 ⟨a, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2)
      _ (hA_sub_Sc (fF0 ⟨b, hF0_verts.symm ▸ List.mem_range.mpr (by omega)⟩).2)
      hne hadj_a' hadj_b' hreach

end Papers.arxiv_2208_01953
