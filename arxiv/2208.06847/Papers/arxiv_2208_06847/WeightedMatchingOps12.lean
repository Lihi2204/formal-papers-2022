module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.WeightedMatchingDualCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Operations 1 & 2 (Blossom Contraction and `A`-Blossom Expansion)

Proves `DualInv` preservation and strict `totalPotential` progress for:
* **Operation 1 (`op1_preserves_and_progress`)**: contracting a non-singleton Gallai–Edmonds
  component `K ⊆ D(G_tilde)` (`|K| ≥ 3`, odd) into a new zero-dual blossom `BK`.
* **Operation 2 (`op2_preserves_and_progress`)**: expanding an outermost `A`-blossom with dual
  variable `z = 0`.
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper: `2 * numVD - D.length` as Sum Over Fibers -/

private theorem two_mul_numVD_sub_len_eq_sum {G : WeightedGraph} {st : DualState}
    (hV : BlossomFamilyValid G.numVerts st.blossoms) :
    2 * numVD G st - (computeD (contractedTightGraph G st.y st.blossoms)).length =
      ∑ r ∈ (computeD (contractedTightGraph G st.y st.blossoms)).toFinset,
        (2 * (fiberNodes G.numVerts st.blossoms r).length - 1) := by
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  have hge1 : ∀ r ∈ D.toFinset, 1 ≤ (fiberNodes G.numVerts st.blossoms r).length := fun r hr ↦ by
    have hrS := H.toSimpleGraph.gallaiEdmondsD_subset H.vertices.toFinset
      ((mem_computeD_iff H r).mp (List.mem_toFinset.mp hr))
    obtain ⟨q, hq⟩ := odd_length_fiberNodes hV (List.mem_toFinset.mp hrS)
    omega
  have hsum :
      (∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts st.blossoms r).length - 1)) + D.toFinset.card =
        2 * ∑ r ∈ D.toFinset, (fiberNodes G.numVerts st.blossoms r).length := by
    have hcard : D.toFinset.card = ∑ _ ∈ D.toFinset, 1 := by simp
    rw [Finset.mul_sum, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have h1 := hge1 r hr; omega
  have hlenD : D.length = D.toFinset.card := (List.toFinset_card_of_nodup (nodup_computeD H)).symm
  have hVD : numVD G st = ∑ r ∈ D.toFinset, (fiberNodes G.numVerts st.blossoms r).length :=
    numVD_eq_sum_fiber
  rw [hlenD, hVD]
  omega

/-! ### Operation 1: Blossom Contraction -/

/-- **Operation 1**: contracting a non-singleton `D`-component `K` into a new zero-dual blossom
`BK` preserves `DualInv G` and strictly increases `totalPotential G`. -/
theorem op1_preserves_and_progress {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st) (hdone0 : st.done = 0)
    {K : List ℕ} (hK : K ∈ computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))) (hKlen : 1 < K.length) :
    let BK := (List.range G.numVerts).filter fun v ↦ K.contains (repNode st.blossoms v)
    let st' : DualState := { st with blossoms := (BK, 0) :: st.blossoms }
    DualInv G st' ∧ totalPotential G st < totalPotential G st' := by
  classical
  obtain ⟨hV, hF, hFC, ⟨p, hpar⟩, _, _, _⟩ := hInv
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  set S := H.vertices.toFinset
  set BK := (List.range G.numVerts).filter fun v ↦ K.contains (repNode st.blossoms v)
  set st' : DualState := { st with blossoms := (BK, 0) :: st.blossoms }
  have hKnodup : K.Nodup := (nodup_of_mem_computeDComps (nodup_computeD H) hK).1
  have hKge : K.toFinset ∈ H.toSimpleGraph.gallaiEdmondsComps S :=
    (mem_computeDComps_toFinset_iff H K.toFinset).mp (List.mem_map.mpr ⟨K, hK, rfl⟩)
  have hKodd : Odd K.length := by
    rw [← List.toFinset_card_of_nodup hKnodup]
    exact (H.toSimpleGraph.gallai_edmonds_structure S).1 K.toFinset hKge
  have hKge3 : 3 ≤ K.length := by obtain ⟨q, hq⟩ := hKodd; omega
  have hKsubD : ∀ r ∈ K, r ∈ D := fun r hr ↦ by
    have hrGE : r ∈ H.toSimpleGraph.gallaiEdmondsD S :=
      ((H.toSimpleGraph.gallaiEdmondsComps_props S).1 K.toFinset hKge).2.1
        (List.mem_toFinset.mpr hr)
    exact (mem_computeD_iff H r).mpr hrGE
  have hKsubV : ∀ r ∈ K, r ∈ vTilde G.numVerts st.blossoms := fun r hr ↦ by
    have hrS := H.toSimpleGraph.gallaiEdmondsD_subset S ((mem_computeD_iff H r).mp (hKsubD r hr))
    exact List.mem_toFinset.mp hrS
  have hBK_pair : BK.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hBK_lt : ∀ v ∈ BK, v < G.numVerts := fun v hv ↦
    List.mem_range.mp (List.mem_filter.mp hv).1
  have hBK_biU : BK.toFinset =
      K.toFinset.biUnion (fun r ↦ (fiberNodes G.numVerts st.blossoms r).toFinset) := by
    ext v
    simp only [BK, Finset.mem_biUnion, List.mem_toFinset, mem_fiberNodes_iff, List.mem_filter,
      List.mem_range, List.contains_iff_mem]
    constructor
    · rintro ⟨hv, hrep⟩; exact ⟨repNode st.blossoms v, hrep, hv, rfl⟩
    · rintro ⟨r, hr, hv, hrv⟩; exact ⟨hv, hrv ▸ hr⟩
  have hfib_disj : (K.toFinset : Set ℕ).PairwiseDisjoint
      (fun r ↦ (fiberNodes G.numVerts st.blossoms r).toFinset) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hv₁)).2
    have h2 := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hv₂)).2
    exact hne (h1.symm.trans h2)
  have hBK_len : BK.length = ∑ r ∈ K.toFinset, (fiberNodes G.numVerts st.blossoms r).length := by
    rw [← List.toFinset_card_of_nodup (pairwise_lt_nodup hBK_pair), hBK_biU,
      Finset.card_biUnion hfib_disj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [List.toFinset_card_of_nodup (nodup_fiberNodes _ _ _)]
  have hBK_odd : Odd BK.length := by
    have hmod : ∀ s : Finset ℕ, (∀ r ∈ s, r ∈ vTilde G.numVerts st.blossoms) →
        (∑ r ∈ s, (fiberNodes G.numVerts st.blossoms r).length) % 2 = s.card % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ihs =>
        intro hall
        rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
        obtain ⟨q, hq⟩ := odd_length_fiberNodes hV (hall a (Finset.mem_insert_self a t))
        have ht := ihs fun r hr ↦ hall r (Finset.mem_insert_of_mem hr)
        rw [hq]; omega
    have h1 := hmod K.toFinset fun r hr ↦ hKsubV r (List.mem_toFinset.mp hr)
    rw [← hBK_len, List.toFinset_card_of_nodup hKnodup] at h1
    obtain ⟨q, hq⟩ := hKodd
    exact Nat.odd_iff.mpr (by omega)
  have hBK_ge3 : 3 ≤ BK.length := by
    have hge1 : ∀ r ∈ K.toFinset, 1 ≤ (fiberNodes G.numVerts st.blossoms r).length := fun r hr ↦ by
      obtain ⟨q, hq⟩ := odd_length_fiberNodes hV (hKsubV r (List.mem_toFinset.mp hr))
      omega
    have hsum := Finset.sum_le_sum hge1
    simp only [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hKnodup] at hsum
    omega
  have hsub_or_disj : ∀ bz ∈ st.blossoms,
      bz.1.toFinset ⊂ BK.toFinset ∨ Disjoint bz.1.toFinset BK.toFinset := fun bz hbz ↦ by
    obtain ⟨bmax, hbmax, hsub⟩ := exists_outermost_supset hV hbz
    set r := bmax.1.headD 0
    have hr_fib : fiberNodes G.numVerts st.blossoms r = bmax.1 :=
      fiberNodes_eq_blossom hV hbmax
    by_cases hrK : r ∈ K
    · left
      have hbmax_sub : bmax.1.toFinset ⊆ BK.toFinset := by
        rw [hBK_biU, ← hr_fib]
        exact Finset.subset_biUnion_of_mem
          (fun x ↦ (fiberNodes G.numVerts st.blossoms x).toFinset) (List.mem_toFinset.mpr hrK)
      have hlt : bmax.1.toFinset.card < BK.toFinset.card := by
        rw [List.toFinset_card_of_nodup (pairwise_lt_nodup hBK_pair), hBK_len]
        have hsplit := Finset.add_sum_erase K.toFinset
          (fun x ↦ (fiberNodes G.numVerts st.blossoms x).length) (List.mem_toFinset.mpr hrK)
        have hne_erase : (K.toFinset.erase r).Nonempty := by
          have hc : (K.toFinset.erase r).card = K.length - 1 := by
            rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hrK),
              List.toFinset_card_of_nodup hKnodup]
          exact Finset.card_pos.mp (by omega)
        obtain ⟨r', hr'⟩ := hne_erase
        have hpos : 0 < (fiberNodes G.numVerts st.blossoms r').length := by
          obtain ⟨q, hq⟩ := odd_length_fiberNodes hV
            (hKsubV r' (List.mem_toFinset.mp (Finset.mem_of_mem_erase hr')))
          omega
        have hle_sum : (fiberNodes G.numVerts st.blossoms r').length ≤
            ∑ x ∈ K.toFinset.erase r, (fiberNodes G.numVerts st.blossoms x).length :=
          Finset.single_le_sum (f := fun x ↦ (fiberNodes G.numVerts st.blossoms x).length)
            (fun _ _ ↦ Nat.zero_le _) hr'
        rw [hr_fib] at hsplit
        rw [List.toFinset_card_of_nodup (pairwise_lt_nodup
          (hV.1 bmax (List.mem_filter.mp hbmax).1).1)]
        omega
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub.trans hbmax_sub, fun heq ↦ by
        have := Finset.card_le_card hsub; rw [heq] at this; omega⟩
    · right
      rw [Finset.disjoint_left]
      intro v hvb hvBK
      have hvmax : v ∈ bmax.1 := List.mem_toFinset.mp (hsub hvb)
      have hrep_v : repNode st.blossoms v = r := repNode_of_mem_outermost hV hbmax hvmax
      have hvK : repNode st.blossoms v ∈ K :=
        List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp hvBK)).2
      exact hrK (hrep_v ▸ hvK)
  have hV' : BlossomFamilyValid G.numVerts ((BK, 0) :: st.blossoms) := by
    refine ⟨fun bz hbz ↦ ?_, ?_, fun b₁ h₁ b₂ h₂ ↦ ?_⟩
    · rcases List.mem_cons.mp hbz with rfl | hbz'
      · exact ⟨hBK_pair, hBK_lt, hBK_odd, hBK_ge3, le_rfl, ⟨0, rfl⟩⟩
      · exact hV.1 bz hbz'
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hV.2.1⟩
      obtain ⟨bz, hbz, heq⟩ := List.mem_map.mp hmem
      rcases hsub_or_disj bz hbz with hss | hdisj
      · rw [heq] at hss; exact lt_irrefl _ hss
      · have hhead := headD_mem_of_length_pos (by omega : 0 < BK.length) 0
        exact Finset.disjoint_left.mp hdisj (heq ▸ List.mem_toFinset.mpr hhead)
          (List.mem_toFinset.mpr hhead)
    · rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact Or.inl Finset.Subset.rfl
      · rcases hsub_or_disj b₂ h₂' with hss | hdisj
        · exact Or.inr (Or.inl hss.subset)
        · exact Or.inr (Or.inr hdisj.symm)
      · rcases hsub_or_disj b₁ h₁' with hss | hdisj
        · exact Or.inl hss.subset
        · exact Or.inr (Or.inr hdisj)
      · exact hV.2.2 b₁ h₁' b₂ h₂'
  have hbsum : ∀ u v, blossomSum ((BK, 0) :: st.blossoms) u v = blossomSum st.blossoms u v := by
    intro u v; rw [blossomSum_cons]; split_ifs <;> simp
  have htight_eq : ∀ u v, isTightEdge G st.y ((BK, 0) :: st.blossoms) u v =
      isTightEdge G st.y st.blossoms u v := fun u v ↦ isTightEdge_congr rfl rfl (hbsum u v)
  have hF' : DualFeasible G st.y ((BK, 0) :: st.blossoms) :=
    ⟨hF.1, fun u v w hw ↦ by rw [hbsum]; exact hF.2 u v w hw⟩
  have hFC' : BlossomFactorCritical G st.y ((BK, 0) :: st.blossoms) := by
    intro bz hbz
    rcases List.mem_cons.mp hbz with rfl | hbz'
    · set subs := subBlossoms ((BK, 0) :: st.blossoms) BK
      have hVsub := blossomFamilyValid_subBlossoms hV' BK
      have hrep_eq : ∀ v ∈ BK, repNode subs v = repNode st.blossoms v := fun v hv ↦ by
        cases ho : outerBlossom st.blossoms v with
        | none =>
          have ho' : outerBlossom subs v = none :=
            (outerBlossom_eq_none_iff hVsub).mpr fun b hb ↦ by
              have h1 := (List.mem_filter.mp hb).1
              rcases List.mem_cons.mp h1 with rfl | h2
              · have hss := (isProperSubList_iff (pairwise_lt_nodup hBK_pair)
                  (pairwise_lt_nodup hBK_pair)).mp (List.mem_filter.mp hb).2
                exact absurd hss (lt_irrefl _)
              · exact (outerBlossom_eq_none_iff hV).mp ho b h2
          exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
        | some Bmax =>
          obtain ⟨zmax, hBmax, hvBmax⟩ := (outerBlossom_eq_some_iff hV).mp ho
          have hBmax_mem := (List.mem_filter.mp hBmax).1
          have hss : Bmax.toFinset ⊂ BK.toFinset := by
            rcases hsub_or_disj (Bmax, zmax) hBmax_mem with h1 | hdisj
            · exact h1
            · exact absurd (List.mem_toFinset.mpr hv)
                (Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvBmax))
          have hBmax_sub : (Bmax, zmax) ∈ subs := List.mem_filter.mpr
            ⟨List.mem_cons_of_mem _ hBmax_mem,
              (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hBmax_mem).1)
                (pairwise_lt_nodup hBK_pair)).mpr hss⟩
          have hBmax_out : (Bmax, zmax) ∈ outermostBlossoms subs := by
            refine List.mem_filter.mpr ⟨hBmax_sub, ?_⟩
            rw [Bool.not_eq_true', List.any_eq_false]
            intro b' hb'
            have h1 := (List.mem_filter.mp hb').1
            rcases List.mem_cons.mp h1 with rfl | h2
            · have hss' := (isProperSubList_iff (pairwise_lt_nodup hBK_pair)
                (pairwise_lt_nodup hBK_pair)).mp (List.mem_filter.mp hb').2
              exact absurd hss' (lt_irrefl _)
            · have hnot := (List.mem_filter.mp hBmax).2
              rw [Bool.not_eq_true', List.any_eq_false] at hnot
              exact hnot b' h2
          rw [repNode_of_mem_outermost hVsub hBmax_out hvBmax,
            repNode_of_mem_outermost hV hBmax hvBmax]
      have hVeq : (blossomChildrenGraph G st.y ((BK, 0) :: st.blossoms) BK).vertices.toFinset =
          K.toFinset := by
        ext r
        simp only [List.mem_toFinset, mem_blossomChildrenGraph_vertices_iff]
        constructor
        · rintro ⟨_, hrBK, hrepr⟩
          rw [hrep_eq r hrBK] at hrepr
          have h1 := List.contains_iff_mem.mp (List.mem_filter.mp hrBK).2
          rwa [hrepr] at h1
        · intro hrK
          have hrvT := hKsubV r hrK
          have hrlt : r < G.numVerts := List.mem_range.mp (List.mem_filter.mp hrvT).1
          have hrrep : repNode st.blossoms r = r := decide_eq_true_eq.mp (List.mem_filter.mp hrvT).2
          have hrBK : r ∈ BK := List.mem_filter.mpr
            ⟨List.mem_range.mpr hrlt, List.contains_iff_mem.mpr (by rw [hrrep]; exact hrK)⟩
          exact ⟨hrlt, hrBK, (hrep_eq r hrBK).trans hrrep⟩
      dsimp only
      intro c hc
      rw [hVeq] at hc ⊢
      have hFC_K := gallaiEdmondsComps_factorCritical hKge hc
      have hEqGraph : ∀ u ∈ K.toFinset.erase c, ∀ v ∈ K.toFinset.erase c,
          (blossomChildrenGraph G st.y ((BK, 0) :: st.blossoms) BK).toSimpleGraph.Adj u v ↔
            H.toSimpleGraph.Adj u v := fun u hu v hv ↦ by
        rw [adj_blossomChildrenGraph_iff hG, adj_contractedTightGraph_iff hG]
        have huK : u ∈ K := List.mem_toFinset.mp (Finset.mem_of_mem_erase hu)
        have hvK : v ∈ K := List.mem_toFinset.mp (Finset.mem_of_mem_erase hv)
        constructor
        · rintro ⟨hne, x, hx, y, hy, hrx, hry, ht⟩
          rw [htight_eq] at ht; rw [hrep_eq x hx] at hrx; rw [hrep_eq y hy] at hry
          exact ⟨hne, x, hBK_lt x hx, y, hBK_lt y hy, hrx, hry, ht⟩
        · rintro ⟨hne, x, hx, y, hy, hrx, hry, ht⟩
          have hxBK : x ∈ BK := List.mem_filter.mpr
            ⟨List.mem_range.mpr hx, List.contains_iff_mem.mpr (hrx ▸ huK)⟩
          have hyBK : y ∈ BK := List.mem_filter.mpr
            ⟨List.mem_range.mpr hy, List.contains_iff_mem.mpr (hry ▸ hvK)⟩
          exact ⟨hne, x, hxBK, y, hyBK, (hrep_eq x hxBK).trans hrx, (hrep_eq y hyBK).trans hry,
            (htight_eq x y).symm ▸ ht⟩
      obtain ⟨mK, hmK, hmKmax⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn (K.toFinset.erase c)
      rw [hFC_K] at hmKmax
      have hmK' : (blossomChildrenGraph G st.y ((BK, 0) :: st.blossoms) BK).toSimpleGraph.IsMatchOn
          (K.toFinset.erase c) mK :=
        ⟨fun x y hxy ↦ ⟨(hmK.1 x y hxy).1, (hmK.1 x y hxy).2.1,
          (hEqGraph x (hmK.1 x y hxy).1 y (hmK.1 x y hxy).2.1).mpr (hmK.1 x y hxy).2.2⟩, hmK.2⟩
      exact le_antisymm ((blossomChildrenGraph _ _ _ _).toSimpleGraph.maxMatchedOn_le_card _)
        (hmKmax ▸ matchedOn_le_maxMatchedOn hmK')
    · have hsubs_eq : subBlossoms ((BK, 0) :: st.blossoms) bz.1 = subBlossoms st.blossoms bz.1 := by
        rw [subBlossoms_eq_filter, subBlossoms_eq_filter, List.filter_cons]
        have hnot : isProperSubList BK bz.1 = false := by
          rw [Bool.eq_false_iff]; intro hprop
          have hss := (isProperSubList_iff (pairwise_lt_nodup hBK_pair)
            (pairwise_lt_nodup (hV.1 bz hbz').1)).mp hprop
          rcases hsub_or_disj bz hbz' with hss' | hdisj
          · exact lt_irrefl _ (hss.trans hss')
          · have hhead := headD_mem_of_length_pos (by omega : 0 < BK.length) 0
            exact Finset.disjoint_left.mp hdisj (hss.subset (List.mem_toFinset.mpr hhead))
              (List.mem_toFinset.mpr hhead)
        simp [hnot]
      have hG_eq : blossomChildrenGraph G st.y ((BK, 0) :: st.blossoms) bz.1 =
          blossomChildrenGraph G st.y st.blossoms bz.1 :=
        blossomChildrenGraph_congr hsubs_eq htight_eq
      rw [hG_eq]; exact hFC bz hbz'
  set H' := contractedTightGraph G st.y ((BK, 0) :: st.blossoms)
  set S' := H'.vertices.toFinset
  set rBK := BK.headD 0
  have hBK_out : (BK, 0) ∈ outermostBlossoms ((BK, 0) :: st.blossoms) := by
    refine List.mem_filter.mpr ⟨List.mem_cons_self .., ?_⟩
    rw [Bool.not_eq_true', List.any_eq_false]
    intro b' hb' hprop
    rcases List.mem_cons.mp hb' with rfl | hb''
    · exact lt_irrefl _ ((isProperSubList_iff (pairwise_lt_nodup hBK_pair)
        (pairwise_lt_nodup hBK_pair)).mp hprop)
    · have hss := (isProperSubList_iff (pairwise_lt_nodup hBK_pair)
        (pairwise_lt_nodup (hV.1 b' hb'').1)).mp hprop
      rcases hsub_or_disj b' hb'' with hss' | hdisj
      · exact lt_irrefl _ (hss.trans hss')
      · have hhead := headD_mem_of_length_pos (by omega : 0 < BK.length) 0
        exact Finset.disjoint_left.mp hdisj (hss.subset (List.mem_toFinset.mpr hhead))
          (List.mem_toFinset.mpr hhead)
  have hrBK_mem : rBK ∈ BK := headD_mem_of_length_pos (by omega : 0 < BK.length) 0
  have hrBK_in : rBK ∈ S' := by
    simp only [S', H', List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
    exact ⟨hBK_lt rBK hrBK_mem, repNode_of_mem_outermost hV' hBK_out hrBK_mem⟩
  have hrep_out : ∀ v < G.numVerts, v ∉ BK →
      repNode ((BK, 0) :: st.blossoms) v = repNode st.blossoms v := fun v hv hvNot ↦ by
    cases ho : outerBlossom st.blossoms v with
    | none =>
      have ho' : outerBlossom ((BK, 0) :: st.blossoms) v = none :=
        (outerBlossom_eq_none_iff hV').mpr fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hvNot
          · exact (outerBlossom_eq_none_iff hV).mp ho b hb'
      exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
    | some Bmax =>
      obtain ⟨zmax, hBmax, hvBmax⟩ := (outerBlossom_eq_some_iff hV).mp ho
      have hBmax_mem := (List.mem_filter.mp hBmax).1
      have hdisj : Disjoint Bmax.toFinset BK.toFinset := by
        rcases hsub_or_disj (Bmax, zmax) hBmax_mem with hss | hd
        · exact absurd (List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr hvBmax))) hvNot
        · exact hd
      have hBmax_out : (Bmax, zmax) ∈ outermostBlossoms ((BK, 0) :: st.blossoms) := by
        refine List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hBmax_mem, ?_⟩
        rw [Bool.not_eq_true', List.any_eq_false]
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb''
        · intro hprop
          have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hBmax_mem).1)
            (pairwise_lt_nodup hBK_pair)).mp hprop
          exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvBmax)
            (hss.subset (List.mem_toFinset.mpr hvBmax))
        · have hnot := (List.mem_filter.mp hBmax).2
          rw [Bool.not_eq_true', List.any_eq_false] at hnot
          exact hnot b' hb''
      rw [repNode_of_mem_outermost hV' hBmax_out hvBmax, repNode_of_mem_outermost hV hBmax hvBmax]
  have hS'_eq : S' = insert rBK (S \ K.toFinset) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · intro hr
      by_cases hreq : r = rBK
      · exact Or.inl hreq
      · right
        have hfilt := List.mem_filter.mp (List.mem_toFinset.mp hr)
        have hrlt := List.mem_range.mp hfilt.1
        have hrr' := decide_eq_true_eq.mp hfilt.2
        have hrNotBK : r ∉ BK := fun h ↦
          hreq (hrr'.symm.trans (repNode_of_mem_outermost hV' hBK_out h))
        have hrr : repNode st.blossoms r = r := (hrep_out r hrlt hrNotBK).symm.trans hrr'
        have hrNotK : r ∉ K.toFinset := fun h ↦
          hrNotBK (List.mem_filter.mpr ⟨List.mem_range.mpr hrlt,
            List.contains_iff_mem.mpr (by rw [hrr]; exact List.mem_toFinset.mp h)⟩)
        refine ⟨?_, hrNotK⟩
        simp only [S, H, List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
        exact ⟨hrlt, hrr⟩
    · rintro (rfl | ⟨hrS, hrNotK⟩)
      · exact hrBK_in
      · have hfilt := List.mem_filter.mp (List.mem_toFinset.mp hrS)
        have hrlt := List.mem_range.mp hfilt.1
        have hrr := decide_eq_true_eq.mp hfilt.2
        have hrNotBK : r ∉ BK := fun h ↦
          hrNotK (List.mem_toFinset.mpr (hrr ▸ List.contains_iff_mem.mp (List.mem_filter.mp h).2))
        simp only [S', H', List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
        exact ⟨hrlt, (hrep_out r hrlt hrNotBK).trans hrr⟩
  have hrBK_not_sdiff : rBK ∉ S \ K.toFinset := fun h ↦ by
    obtain ⟨hrS, hrNotK⟩ := Finset.mem_sdiff.mp h
    have hrr := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hrS)).2
    have hmem := List.contains_iff_mem.mp (List.mem_filter.mp hrBK_mem).2
    exact hrNotK (List.mem_toFinset.mpr (hrr ▸ hmem))
  -- Reusable contraction of any max matching m of H to H' with equal unmatched count!
  have hcontract_match : ∀ m, H.toSimpleGraph.IsMatchOn S m →
      matchedOn S m = H.toSimpleGraph.maxMatchedOn S →
      ∃ m_c, H'.toSimpleGraph.IsMatchOn S' m_c ∧
        unmatchedOn S' m_c = unmatchedOn S m ∧
        (∀ r ∈ S \ K.toFinset, m_c r = none ↔ m r = none) ∧
        (m_c rBK = none ↔ ∃ x ∈ K.toFinset, m x = none) := fun m hm hmmax ↦ by
    obtain ⟨x_exit, ⟨hxK, hxcond⟩, hxuniq⟩ :=
      (H.toSimpleGraph.gallai_edmonds_tightness hm hmmax).2 K.toFinset hKge
    have hrNotK : ∀ r, r ∈ S → r ∉ K.toFinset → r ≠ rBK ∧ r ∈ S' := fun r hrS hnk ↦
      ⟨fun h ↦ hrBK_not_sdiff (h ▸ Finset.mem_sdiff.mpr ⟨hrS, hnk⟩),
        hS'_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hrS, hnk⟩)⟩
    have hedge_lift : ∀ a b, a ∈ S → b ∈ S → a ∉ K.toFinset → b ∉ K.toFinset →
        H.toSimpleGraph.Adj a b → H'.toSimpleGraph.Adj a b := fun a b ha hb haK hbK hadj ↦ by
      obtain ⟨hne, u, hu, v, hv, hru, hrv, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp hadj
      have huNotBK : u ∉ BK := fun h ↦
        haK (List.mem_toFinset.mpr (hru ▸ List.contains_iff_mem.mp (List.mem_filter.mp h).2))
      have hvNotBK : v ∉ BK := fun h ↦
        hbK (List.mem_toFinset.mpr (hrv ▸ List.contains_iff_mem.mp (List.mem_filter.mp h).2))
      exact (adj_contractedTightGraph_iff hG ..).mpr ⟨hne, u, hu, v, hv,
        (hrep_out u hu huNotBK).trans hru, (hrep_out v hv hvNotBK).trans hrv,
        (htight_eq u v).symm ▸ ht⟩
    have hedge_exit : ∀ b, b ∈ S → b ∉ K.toFinset →
        H.toSimpleGraph.Adj x_exit b → H'.toSimpleGraph.Adj rBK b := fun b hb hbK hadj ↦ by
      obtain ⟨_, u, hu, v, hv, hru, hrv, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp hadj
      have huBK : u ∈ BK := List.mem_filter.mpr
        ⟨List.mem_range.mpr hu, List.contains_iff_mem.mpr (hru ▸ List.mem_toFinset.mp hxK)⟩
      have hvNotBK : v ∉ BK := fun h ↦
        hbK (List.mem_toFinset.mpr (hrv ▸ List.contains_iff_mem.mp (List.mem_filter.mp h).2))
      exact (adj_contractedTightGraph_iff hG ..).mpr ⟨(hrNotK b hb hbK).1.symm, u, hu, v, hv,
        repNode_of_mem_outermost hV' hBK_out huBK, (hrep_out v hv hvNotBK).trans hrv,
        (htight_eq u v).symm ▸ ht⟩
    let m_c : ℕ → Option ℕ := fun r ↦
      if r = rBK then
        match m x_exit with
        | none => none
        | some y => if y ∈ K.toFinset then none else some y
      else if r ∈ K.toFinset then none
      else match m r with
        | none => none
        | some y => if y = x_exit then some rBK else some y
    have hm_c : H'.toSimpleGraph.IsMatchOn S' m_c := by
      refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
      · simp only [m_c] at hab; split_ifs at hab with ha1 ha2
        · subst ha1
          cases hmx : m x_exit with
          | none => rw [hmx] at hab; cases hab
          | some y =>
            simp only [hmx] at hab; split_ifs at hab with hyK
            cases hab
            have h1 := hm.1 x_exit b hmx
            exact ⟨hrBK_in, (hrNotK b h1.2.1 hyK).2, hedge_exit b h1.2.1 hyK h1.2.2⟩
        · cases hma : m a with
          | none => rw [hma] at hab; cases hab
          | some y =>
            simp only [hma] at hab; have h1 := hm.1 a y hma; split_ifs at hab with hyx
            · cases hab; subst hyx
              exact ⟨(hrNotK a h1.1 ha2).2, hrBK_in, (hedge_exit a h1.1 ha2 h1.2.2.symm).symm⟩
            · cases hab
              have hyNotK : b ∉ K.toFinset := fun hyK ↦
                hyx (hxuniq b ⟨hyK, Or.inr ⟨a, hm.2 a b hma, ha2⟩⟩)
              exact ⟨(hrNotK a h1.1 ha2).2, (hrNotK b h1.2.1 hyNotK).2,
                hedge_lift a b h1.1 h1.2.1 ha2 hyNotK h1.2.2⟩
      · simp only [m_c] at hab ⊢; split_ifs at hab with ha1 ha2
        · subst ha1
          cases hmx : m x_exit with
          | none => rw [hmx] at hab; cases hab
          | some y =>
            simp only [hmx] at hab; split_ifs at hab with hyK
            cases hab
            have h1 := hm.1 x_exit b hmx
            simp [(hrNotK b h1.2.1 hyK).1, hyK, hm.2 x_exit b hmx]
        · cases hma : m a with
          | none => rw [hma] at hab; cases hab
          | some y =>
            simp only [hma] at hab; have h1 := hm.1 a y hma; split_ifs at hab with hyx
            · cases hab; subst hyx
              simp [hm.2 a y hma, List.mem_toFinset.not.mp ha2]
            · cases hab
              have hyNotK : b ∉ K.toFinset := fun hyK ↦
                hyx (hxuniq b ⟨hyK, Or.inr ⟨a, hm.2 a b hma, ha2⟩⟩)
              have hax : a ≠ x_exit := fun h ↦ ha2 (h ▸ hxK)
              simp [(hrNotK b h1.2.1 hyNotK).1, hyNotK, hm.2 a b hma, hax]
    have hmc_rBK_none : m_c rBK = none ↔ m x_exit = none := by
      simp only [m_c, ↓reduceIte]
      rcases hxcond with hmx | ⟨y, hmx, hyNotK⟩
      · simp [hmx]
      · simp [hmx, hyNotK]
    have hmc_rBK_ex : m_c rBK = none ↔ ∃ x ∈ K.toFinset, m x = none := by
      rw [hmc_rBK_none]
      exact ⟨fun h ↦ ⟨x_exit, hxK, h⟩, fun ⟨x, hx, hmx⟩ ↦ by
        have hxeq := hxuniq x ⟨hx, Or.inl hmx⟩; exact hxeq ▸ hmx⟩
    have hmc_out : ∀ r ∈ S \ K.toFinset, m_c r = none ↔ m r = none := fun r hr ↦ by
      obtain ⟨hrS, hrNotK'⟩ := Finset.mem_sdiff.mp hr
      have hne : r ≠ rBK := fun h ↦ hrBK_not_sdiff (h ▸ hr)
      simp only [m_c, hne, hrNotK', ↓reduceIte]
      cases m r with
      | none => simp
      | some y => dsimp only; split_ifs <;> simp
    have hunm_eq : unmatchedOn S' m_c = unmatchedOn S m := by
      have hS_part : S = K.toFinset ∪ (S \ K.toFinset) := by
        have hKS : K.toFinset ⊆ S := fun r hr ↦
          List.mem_toFinset.mpr (hKsubV r (List.mem_toFinset.mp hr))
        exact (Finset.union_sdiff_of_subset hKS).symm
      have hunm_S : unmatchedOn S m =
          unmatchedOn K.toFinset m + unmatchedOn (S \ K.toFinset) m := by
        simp only [unmatchedOn_def]
        conv_lhs => rw [hS_part]
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
      have hunm_S' : unmatchedOn S' m_c =
          (if m_c rBK = none then 1 else 0) + unmatchedOn (S \ K.toFinset) m_c := by
        simp only [unmatchedOn_def, hS'_eq, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hm' ↦ hrBK_not_sdiff (Finset.mem_filter.mp hm').1)]
          omega
        · omega
      have hunm_out_eq : unmatchedOn (S \ K.toFinset) m_c = unmatchedOn (S \ K.toFinset) m := by
        simp only [unmatchedOn_def]; congr 1; ext r
        simp only [Finset.mem_filter]; exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, (hmc_out r hr).mp h⟩,
          fun ⟨hr, h⟩ ↦ ⟨hr, (hmc_out r hr).mpr h⟩⟩
      have hunm_K : unmatchedOn K.toFinset m = if m x_exit = none then 1 else 0 := by
        simp only [unmatchedOn_def]
        split_ifs with h
        · have hset : K.toFinset.filter (fun x ↦ m x = none) = {x_exit} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hx, hmx⟩ ↦ hxuniq x ⟨hx, Or.inl hmx⟩, fun hxe ↦ ⟨hxe ▸ hxK, hxe ▸ h⟩⟩
          rw [hset, Finset.card_singleton]
        · have hset : K.toFinset.filter (fun x ↦ m x = none) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hx hmx; exact h (hxuniq x ⟨hx, Or.inl hmx⟩ ▸ hmx)
          rw [hset, Finset.card_empty]
      rw [hunm_S', hunm_S, hunm_out_eq, hunm_K]; simp only [hmc_rBK_none]
    exact ⟨m_c, hm_c, hunm_eq, hmc_out, hmc_rBK_ex⟩
  -- Reusable lifting of any matching m' of H' back to H with equal unmatched count!
  have hlift_match : ∀ m', H'.toSimpleGraph.IsMatchOn S' m' →
      ∃ m_l, H.toSimpleGraph.IsMatchOn S m_l ∧
        unmatchedOn S m_l = unmatchedOn S' m' ∧
        ∀ r ∈ S \ K.toFinset, m_l r = none ↔ m' r = none := fun m' hm' ↦ by
    have hpick : ∃ x₀ ∈ K.toFinset, ∀ y, m' rBK = some y → H.toSimpleGraph.Adj x₀ y := by
      cases hmr : m' rBK with
      | none =>
        have hne : K.toFinset.Nonempty := Finset.card_pos.mp
          (by rw [List.toFinset_card_of_nodup hKnodup]; omega)
        obtain ⟨x₀, hx₀⟩ := hne
        exact ⟨x₀, hx₀, fun _ h ↦ by cases h⟩
      | some y =>
        have hadj := (hm'.1 rBK y hmr).2.2
        obtain ⟨hne, u, hu, v, hv, hru, hrv, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp hadj
        have huBK : u ∈ BK := by
          have hf : u ∈ fiberNodes G.numVerts ((BK, 0) :: st.blossoms) rBK :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true hru⟩
          rwa [fiberNodes_eq_blossom hV' hBK_out] at hf
        have hvNotBK : v ∉ BK := fun hvB ↦
          hne (hrv.symm.trans (repNode_of_mem_outermost hV' hBK_out hvB)).symm
        set x₀ := repNode st.blossoms u
        have hx₀K : x₀ ∈ K.toFinset :=
          List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.mem_filter.mp huBK).2)
        refine ⟨x₀, hx₀K, fun y' hy' ↦ ?_⟩
        have hyy : y' = y := (Option.some.inj hy').symm
        subst y'
        have hne_xy : x₀ ≠ y := fun h ↦ by
          have hyS' := (hm'.1 rBK y hmr).2.1
          rw [hS'_eq] at hyS'
          rcases Finset.mem_insert.mp hyS' with rfl | hsd
          · exact hne rfl
          · exact (Finset.mem_sdiff.mp hsd).2 (h ▸ hx₀K)
        exact (adj_contractedTightGraph_iff hG ..).mpr ⟨hne_xy, u, hu, v, hv, rfl,
          (hrep_out v hv hvNotBK).symm.trans hrv, (htight_eq u v) ▸ ht⟩
    obtain ⟨x₀, hx₀K, hx₀adj⟩ := hpick
    obtain ⟨mK, hmK, hmKmax⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn (K.toFinset.erase x₀)
    rw [gallaiEdmondsComps_factorCritical hKge hx₀K] at hmKmax
    have hmK_cov : ∀ c ∈ K.toFinset.erase x₀, (mK c).isSome = true := fun c hc ↦ by
      have hunm0 : unmatchedOn (K.toFinset.erase x₀) mK = 0 := by
        have := matchedOn_add_unmatchedOn (K.toFinset.erase x₀) mK; omega
      rw [unmatchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hunm0
      exact Option.isSome_iff_ne_none.mpr (hunm0 hc)
    let m_l : ℕ → Option ℕ := fun r ↦
      if r = x₀ then m' rBK
      else if r ∈ K.toFinset then mK r
      else match m' r with
        | none => none
        | some y => if y = rBK then some x₀ else some y
    have hKS : K.toFinset ⊆ S := fun r hr ↦
      List.mem_toFinset.mpr (hKsubV r (List.mem_toFinset.mp hr))
    have hedge_down : ∀ a b, a ∈ S \ K.toFinset → b ∈ S \ K.toFinset →
        H'.toSimpleGraph.Adj a b → H.toSimpleGraph.Adj a b := fun a b ha hb hadj ↦ by
      obtain ⟨hne, u, hu, v, hv, hru, hrv, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp hadj
      have huNotBK : u ∉ BK := fun huB ↦ by
        have h1 : a = rBK := hru.symm.trans (repNode_of_mem_outermost hV' hBK_out huB)
        exact hrBK_not_sdiff (h1 ▸ ha)
      have hvNotBK : v ∉ BK := fun hvB ↦ by
        have h1 : b = rBK := hrv.symm.trans (repNode_of_mem_outermost hV' hBK_out hvB)
        exact hrBK_not_sdiff (h1 ▸ hb)
      exact (adj_contractedTightGraph_iff hG ..).mpr ⟨hne, u, hu, v, hv,
        (hrep_out u hu huNotBK).symm.trans hru, (hrep_out v hv hvNotBK).symm.trans hrv,
        (htight_eq u v) ▸ ht⟩
    have hrBK_in_K : rBK ∈ K.toFinset := by
      have hr1 : repNode st.blossoms rBK ∈ K :=
        List.contains_iff_mem.mp (List.mem_filter.mp hrBK_mem).2
      have hr2 : repNode st.blossoms rBK ∈ BK := List.mem_filter.mpr
        ⟨List.mem_range.mpr (repNode_lt hV (hBK_lt rBK hrBK_mem)),
          List.contains_iff_mem.mpr (by rw [repNode_idem hV rBK]; exact hr1)⟩
      have hle1 : rBK ≤ repNode st.blossoms rBK := headD_le_of_pairwise_lt hBK_pair 0 hr2
      have hle2 : repNode st.blossoms rBK ≤ rBK := by
        cases ho : outerBlossom st.blossoms rBK with
        | none => rw [repNode_eq_of_outerBlossom_none ho]
        | some B' =>
          obtain ⟨z', hB', hrB'⟩ := (outerBlossom_eq_some_iff hV).mp ho
          rw [repNode_eq_of_outerBlossom_some ho]
          exact headD_le_of_pairwise_lt (hV.1 _ (List.mem_filter.mp hB').1).1 rBK hrB'
      have heq : repNode st.blossoms rBK = rBK := by omega
      exact List.mem_toFinset.mpr (heq ▸ hr1)
    have hm_l : H.toSimpleGraph.IsMatchOn S m_l := by
      refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
      · simp only [m_l] at hab; split_ifs at hab with ha1 ha2
        · subst a
          have h1 := hm'.1 rBK b hab
          have hbSd : b ∈ S \ K.toFinset := by
            have hbS' := h1.2.1; rw [hS'_eq] at hbS'
            exact (Finset.mem_insert.mp hbS').resolve_left h1.2.2.ne.symm
          exact ⟨hKS hx₀K, (Finset.mem_sdiff.mp hbSd).1, hx₀adj b hab⟩
        · have h1 := hmK.1 a b hab
          exact ⟨hKS (Finset.mem_of_mem_erase h1.1), hKS (Finset.mem_of_mem_erase h1.2.1), h1.2.2⟩
        · cases hma : m' a with
          | none => rw [hma] at hab; cases hab
          | some y =>
            simp only [hma] at hab
            have h1 := hm'.1 a y hma
            have haSd : a ∈ S \ K.toFinset := by
              have haS' := h1.1; rw [hS'_eq] at haS'
              rcases Finset.mem_insert.mp haS' with haeq | hsd
              · exact absurd (haeq ▸ hrBK_in_K) ha2
              · exact hsd
            split_ifs at hab with hyr
            · cases hab; subst hyr
              exact ⟨(Finset.mem_sdiff.mp haSd).1, hKS hx₀K, (hx₀adj a (hm'.2 a rBK hma)).symm⟩
            · cases hab
              have hySd : b ∈ S \ K.toFinset := by
                have hyS' := h1.2.1; rw [hS'_eq] at hyS'
                exact (Finset.mem_insert.mp hyS').resolve_left hyr
              exact ⟨(Finset.mem_sdiff.mp haSd).1, (Finset.mem_sdiff.mp hySd).1,
                hedge_down a b haSd hySd h1.2.2⟩
      · simp only [m_l] at hab ⊢; split_ifs at hab with ha1 ha2
        · subst a
          have h1 := hm'.1 rBK b hab
          have hbSd : b ∈ S \ K.toFinset := by
            have hbS' := h1.2.1; rw [hS'_eq] at hbS'
            exact (Finset.mem_insert.mp hbS').resolve_left h1.2.2.ne.symm
          have hbNotK := (Finset.mem_sdiff.mp hbSd).2
          have hbne : b ≠ x₀ := fun h ↦ hbNotK (h ▸ hx₀K)
          simp only [hbne, hbNotK, ↓reduceIte, hm'.2 rBK b hab]
        · have h1 := hmK.1 a b hab
          have hbne := (Finset.mem_erase.mp h1.2.1).1
          have hbK := Finset.mem_of_mem_erase h1.2.1
          simp only [hbne, hbK, ↓reduceIte, hmK.2 a b hab]
        · cases hma : m' a with
          | none => rw [hma] at hab; cases hab
          | some y =>
            simp only [hma] at hab; have h1 := hm'.1 a y hma; split_ifs at hab with hyr
            · cases hab; subst hyr; simp [hm'.2 a rBK hma]
            · cases hab
              have hySd : b ∈ S \ K.toFinset := by
                have hyS' := h1.2.1; rw [hS'_eq] at hyS'
                exact (Finset.mem_insert.mp hyS').resolve_left hyr
              have hyNotK := (Finset.mem_sdiff.mp hySd).2
              have hyne : b ≠ x₀ := fun h ↦ hyNotK (h ▸ hx₀K)
              have hane : a ≠ rBK := fun h ↦ ha2 (h ▸ hrBK_in_K)
              simp only [hyne, hyNotK, ↓reduceIte, hm'.2 a b hma, hane]
    have hml_out : ∀ r ∈ S \ K.toFinset, m_l r = none ↔ m' r = none := fun r hr ↦ by
      have hrNotK := (Finset.mem_sdiff.mp hr).2
      have hrne : r ≠ x₀ := fun h ↦ hrNotK (h ▸ hx₀K)
      simp only [m_l, hrne, hrNotK, ↓reduceIte]
      cases m' r with
      | none => simp
      | some y => dsimp only; split_ifs <;> simp
    have hunm_eq : unmatchedOn S m_l = unmatchedOn S' m' := by
      have hS_part : S = K.toFinset ∪ (S \ K.toFinset) := (Finset.union_sdiff_of_subset hKS).symm
      have hunm_S : unmatchedOn S m_l =
          unmatchedOn K.toFinset m_l + unmatchedOn (S \ K.toFinset) m_l := by
        simp only [unmatchedOn_def]; conv_lhs => rw [hS_part]
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
      have hunm_S' : unmatchedOn S' m' =
          (if m' rBK = none then 1 else 0) + unmatchedOn (S \ K.toFinset) m' := by
        simp only [unmatchedOn_def, hS'_eq, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem
            (fun hm'' ↦ hrBK_not_sdiff (Finset.mem_filter.mp hm'').1)]
          omega
        · omega
      have hunm_out_eq : unmatchedOn (S \ K.toFinset) m_l = unmatchedOn (S \ K.toFinset) m' := by
        simp only [unmatchedOn_def]; congr 1; ext r; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, (hml_out r hr).mp h⟩, fun ⟨hr, h⟩ ↦ ⟨hr, (hml_out r hr).mpr h⟩⟩
      have hunm_K : unmatchedOn K.toFinset m_l = if m' rBK = none then 1 else 0 := by
        simp only [unmatchedOn_def]
        split_ifs with h
        · have hset : K.toFinset.filter (fun x ↦ m_l x = none) = {x₀} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hxK, hmx⟩
              by_contra hne
              simp only [m_l, hne, hxK, ↓reduceIte] at hmx
              have hsome := hmK_cov x (Finset.mem_erase.mpr ⟨hne, hxK⟩)
              rw [hmx] at hsome; cases hsome
            · rintro rfl; simp [m_l, hx₀K, h]
          rw [hset, Finset.card_singleton]
        · have hset : K.toFinset.filter (fun x ↦ m_l x = none) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hxK hmx
            by_cases hxe : x = x₀
            · subst hxe; simp only [m_l, ↓reduceIte] at hmx; exact h hmx
            · simp only [m_l, hxe, hxK, ↓reduceIte] at hmx
              have hsome := hmK_cov x (Finset.mem_erase.mpr ⟨hxe, hxK⟩)
              rw [hmx] at hsome; cases hsome
          rw [hset, Finset.card_empty]
      rw [hunm_S, hunm_S', hunm_out_eq, hunm_K]
    exact ⟨m_l, hm_l, hunm_eq, hml_out⟩
  -- Deduce dualDeficiency G st' = dualDeficiency G st!
  have hdef_eq : dualDeficiency G st' = dualDeficiency G st := by
    change S'.card - H'.toSimpleGraph.maxMatchedOn S' = S.card - H.toSimpleGraph.maxMatchedOn S
    obtain ⟨m, hm, hmmax⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn S
    obtain ⟨m_c, hm_c, hunm_c, _, _⟩ := hcontract_match m hm hmmax
    obtain ⟨m', hm', hm'max⟩ := H'.toSimpleGraph.exists_isMatchOn_maxMatchedOn S'
    obtain ⟨m_l, hm_l, hunm_l, _⟩ := hlift_match m' hm'
    have h1 := matchedOn_add_unmatchedOn S m
    have h2 := matchedOn_add_unmatchedOn S' m_c
    have h3 := matchedOn_add_unmatchedOn S' m'
    have h4 := matchedOn_add_unmatchedOn S m_l
    have hle1 := matchedOn_le_maxMatchedOn hm_c
    have hle2 := matchedOn_le_maxMatchedOn hm_l
    omega
  -- Exact identity D' = insert rBK (D \ K)!
  set D' := computeD H'
  have hD'_eq : D'.toFinset = insert rBK (D.toFinset \ K.toFinset) := by
    ext r
    rw [List.mem_toFinset, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset]
    change r ∈ computeD H' ↔ r = rBK ∨ r ∈ computeD H ∧ r ∉ K.toFinset
    rw [mem_computeD_iff H' r, mem_computeD_iff H r, mem_gallaiEdmondsD, mem_gallaiEdmondsD]
    change (r ∈ S' ∧ ∃ m', H'.toSimpleGraph.IsMatchOn S' m' ∧
      matchedOn S' m' = H'.toSimpleGraph.maxMatchedOn S' ∧ m' r = none) ↔
      r = rBK ∨ (r ∈ S ∧ ∃ m, H.toSimpleGraph.IsMatchOn S m ∧
        matchedOn S m = H.toSimpleGraph.maxMatchedOn S ∧ m r = none) ∧ r ∉ K.toFinset
    constructor
    · rintro ⟨hrS', m', hm', hm'max, hm'r⟩
      by_cases hreq : r = rBK
      · exact Or.inl hreq
      · right
        have hrSd : r ∈ S \ K.toFinset := by
          rw [hS'_eq] at hrS'; exact (Finset.mem_insert.mp hrS').resolve_left hreq
        obtain ⟨m_l, hm_l, hunm_l, hml_out⟩ := hlift_match m' hm'
        have hm_l_max : matchedOn S m_l = H.toSimpleGraph.maxMatchedOn S := by
          have h1 := matchedOn_add_unmatchedOn S m_l
          have h2 := matchedOn_add_unmatchedOn S' m'
          have hdef : S'.card - H'.toSimpleGraph.maxMatchedOn S' =
              S.card - H.toSimpleGraph.maxMatchedOn S := hdef_eq
          have hle1 := H.toSimpleGraph.maxMatchedOn_le_card S
          have hle2 := H'.toSimpleGraph.maxMatchedOn_le_card S'
          omega
        exact ⟨⟨(Finset.mem_sdiff.mp hrSd).1, m_l, hm_l, hm_l_max, (hml_out r hrSd).mpr hm'r⟩,
          (Finset.mem_sdiff.mp hrSd).2⟩
    · rintro (rfl | ⟨⟨hrS, m, hm, hmmax, hmr⟩, hrNotK⟩)
      · have hne : K.toFinset.Nonempty := Finset.card_pos.mp
          (by rw [List.toFinset_card_of_nodup hKnodup]; omega)
        obtain ⟨x, hxK⟩ := hne
        obtain ⟨_, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp
          ((mem_computeD_iff H x).mp (hKsubD x (List.mem_toFinset.mp hxK)))
        change matchedOn S m = H.toSimpleGraph.maxMatchedOn S at hmmax
        obtain ⟨m_c, hm_c, hunm_c, _, hmc_ex⟩ := hcontract_match m hm hmmax
        have hm_c_max : matchedOn S' m_c = H'.toSimpleGraph.maxMatchedOn S' := by
          have h1 := matchedOn_add_unmatchedOn S m
          have h2 := matchedOn_add_unmatchedOn S' m_c
          have hdef : S'.card - H'.toSimpleGraph.maxMatchedOn S' =
              S.card - H.toSimpleGraph.maxMatchedOn S := hdef_eq
          have hle1 := H.toSimpleGraph.maxMatchedOn_le_card S
          have hle2 := H'.toSimpleGraph.maxMatchedOn_le_card S'
          rw [hmmax] at h1
          omega
        exact ⟨hrBK_in, m_c, hm_c, hm_c_max, hmc_ex.mpr ⟨x, hxK, hmx⟩⟩
      · obtain ⟨m_c, hm_c, hunm_c, hmc_out, _⟩ := hcontract_match m hm hmmax
        have hm_c_max : matchedOn S' m_c = H'.toSimpleGraph.maxMatchedOn S' := by
          have h1 := matchedOn_add_unmatchedOn S m
          have h2 := matchedOn_add_unmatchedOn S' m_c
          have hdef : S'.card - H'.toSimpleGraph.maxMatchedOn S' =
              S.card - H.toSimpleGraph.maxMatchedOn S := hdef_eq
          have hle1 := H.toSimpleGraph.maxMatchedOn_le_card S
          have hle2 := H'.toSimpleGraph.maxMatchedOn_le_card S'
          rw [hmmax] at h1
          omega
        have hrSd : r ∈ S \ K.toFinset := Finset.mem_sdiff.mpr ⟨hrS, hrNotK⟩
        exact ⟨hS'_eq.symm ▸ Finset.mem_insert_of_mem hrSd, m_c, hm_c, hm_c_max,
          (hmc_out r hrSd).mpr hmr⟩
  -- V(D') = V(D) pointwise!
  have hVD_iff : ∀ v < G.numVerts, repNode ((BK, 0) :: st.blossoms) v ∈ D' ↔
      repNode st.blossoms v ∈ D := fun v hv ↦ by
    rw [← List.mem_toFinset, hD'_eq, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset]
    by_cases hvBK : v ∈ BK
    · have hrep' : repNode ((BK, 0) :: st.blossoms) v = rBK :=
        repNode_of_mem_outermost hV' hBK_out hvBK
      have hvK : repNode st.blossoms v ∈ K := List.contains_iff_mem.mp (List.mem_filter.mp hvBK).2
      exact ⟨fun _ ↦ hKsubD _ hvK, fun _ ↦ Or.inl hrep'⟩
    · rw [hrep_out v hv hvBK]
      have hvNotK : repNode st.blossoms v ∉ K.toFinset := fun h ↦
        hvBK (List.mem_filter.mpr ⟨List.mem_range.mpr hv,
          List.contains_iff_mem.mpr (List.mem_toFinset.mp h)⟩)
      have hvNe : repNode st.blossoms v ≠ rBK := fun h ↦ by
        have hf : v ∈ fiberNodes G.numVerts ((BK, 0) :: st.blossoms) rBK :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true ((hrep_out v hv hvBK).trans h)⟩
        rw [fiberNodes_eq_blossom hV' hBK_out] at hf; exact hvBK hf
      exact ⟨fun h ↦ (h.resolve_left hvNe).1, fun h ↦ Or.inr ⟨h, hvNotK⟩⟩
  -- DualInv G st'
  have hInv' : DualInv G st' :=
    ⟨hV', hF', hFC', ⟨p, fun v hv hvD' ↦ hpar v hv ((hVD_iff v hv).mp hvD')⟩,
      fun h ↦ by simp [st', hdone0] at h, fun h ↦ by simp [st', hdone0] at h, by simp [st', hdone0]⟩
  -- Potential strictly increases!
  have hnumVD_eq : numVD G st' = numVD G st := by
    rw [numVD_eq, numVD_eq]; dsimp only [st']
    congr 1; refine List.filter_congr fun v hv ↦ ?_
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact hVD_iff v (List.mem_range.mp hv)
  have hD'_len : D'.length + 2 ≤ D.length := by
    have hKsubDfin : K.toFinset ⊆ D.toFinset := fun r hr ↦
      List.mem_toFinset.mpr (hKsubD r (List.mem_toFinset.mp hr))
    have hrBK_not : rBK ∉ D.toFinset \ K.toFinset := fun h ↦
      hrBK_not_sdiff (Finset.mem_sdiff.mpr ⟨H.toSimpleGraph.gallaiEdmondsD_subset S
        ((mem_computeD_iff H rBK).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)),
        (Finset.mem_sdiff.mp h).2⟩)
    have hc : D'.toFinset.card = (D.toFinset \ K.toFinset).card + 1 := by
      rw [hD'_eq, Finset.card_insert_of_notMem hrBK_not]
    have hsd := Finset.card_sdiff_add_card_eq_card hKsubDfin
    have hD'c : D'.toFinset.card = D'.length := List.toFinset_card_of_nodup (nodup_computeD H')
    have hDc : D.toFinset.card = D.length := List.toFinset_card_of_nodup (nodup_computeD H)
    have hKc : K.toFinset.card = K.length := List.toFinset_card_of_nodup hKnodup
    omega
  have hnonD_eq : numNonDBlossoms G st' = numNonDBlossoms G st := by
    change (((BK, 0) :: st.blossoms).filter fun bz ↦
      !(bz.1.all fun v ↦ D'.contains (repNode ((BK, 0) :: st.blossoms) v))).length =
      (st.blossoms.filter fun bz ↦ !(bz.1.all fun v ↦ D.contains (repNode st.blossoms v))).length
    rw [List.filter_cons]
    have hBK_all : (BK.all fun v ↦ D'.contains (repNode ((BK, 0) :: st.blossoms) v)) = true := by
      rw [List.all_eq_true]; intro v hv
      rw [List.contains_iff_mem, hVD_iff v (hBK_lt v hv)]
      exact hKsubD _ (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
    simp only [hBK_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; refine List.filter_congr fun bz hbz ↦ ?_
    congr 1; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.contains_iff_mem]
    exact ⟨fun h v hv ↦ (hVD_iff v ((hV.1 bz hbz).2.1 v hv)).mp (h v hv),
      fun h v hv ↦ (hVD_iff v ((hV.1 bz hbz).2.1 v hv)).mpr (h v hv)⟩
  have hpsi_lt : potentialPsi G st < potentialPsi G st' := by
    have hD_le : D.length ≤ numVD G st := (length_computeD_le_numVD G st).1
    have hbit0 : zeroABlossomBit G st ≤ 1 := zeroABlossomBit_le_one G st
    change 2 * ((2 * numVD G st - D.length) + (G.numVerts - numNonDBlossoms G st)) +
      zeroABlossomBit G st <
      2 * ((2 * numVD G st' - D'.length) + (G.numVerts - numNonDBlossoms G st')) +
      zeroABlossomBit G st'
    rw [hnumVD_eq, hnonD_eq]
    omega
  exact ⟨hInv', totalPotential_lt_of_def_or_psi (Or.inr ⟨hdef_eq, hpsi_lt⟩)⟩

/-! ### Operation 2: Expanding an Outermost Zero-Dual `A`-Blossom -/

/-- **Operation 2**: expanding an outermost `A`-blossom `(B, 0)` preserves `DualInv G` and
strictly increases `totalPotential G`. -/
theorem op2_preserves_and_progress {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st) (hdone0 : st.done = 0)
    {bz : List ℕ × ℤ} (hbz_out : bz ∈ outermostBlossoms st.blossoms)
    (hbz_A : bz.1.headD 0 ∈ computeA (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms)))
    (hbz_z : bz.2 = 0) :
    let st' : DualState :=
      { st with blossoms := st.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ bz.1) }
    DualInv G st' ∧ totalPotential G st < totalPotential G st' := by
  classical
  obtain ⟨hV, hF, hFC, ⟨p, hpar⟩, _, _, _⟩ := hInv
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  set S := H.vertices.toFinset
  set bl' := st.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ bz.1)
  set st' : DualState := { st with blossoms := bl' }
  have hbz_mem : bz ∈ st.blossoms := (List.mem_filter.mp hbz_out).1
  have hV' : BlossomFamilyValid G.numVerts bl' :=
    ⟨fun b hb ↦ hV.1 b (List.mem_filter.mp hb).1,
      hV.2.1.sublist (List.Sublist.map Prod.fst List.filter_sublist),
      fun b₁ h₁ b₂ h₂ ↦ hV.2.2 b₁ (List.mem_filter.mp h₁).1 b₂ (List.mem_filter.mp h₂).1⟩
  have hbsum : ∀ u v, blossomSum bl' u v = blossomSum st.blossoms u v := fun u v ↦ by
    refine blossomSum_filter_eq_of_zero _ (fun b hb hfalse ↦ ?_) u v
    have heq : b.1 = bz.1 := by simpa [decide_eq_false_iff_not] using hfalse
    have h1 : ∀ l : List (List ℕ × ℤ), (l.map Prod.fst).Nodup →
        ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons c cs ihl =>
        intro hnd' x hx y hy hxy
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd'.1
        · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd'.1
        · exact ihl hnd'.2 x hx' y hy' hxy
    rw [h1 st.blossoms hV.2.1 b hb bz hbz_mem heq, hbz_z]
  have htight_eq : ∀ u v, isTightEdge G st.y bl' u v = isTightEdge G st.y st.blossoms u v :=
    fun u v ↦ isTightEdge_congr rfl rfl (hbsum u v)
  have hF' : DualFeasible G st.y bl' := ⟨hF.1, fun u v w hw ↦ by rw [hbsum]; exact hF.2 u v w hw⟩
  have hFC' : BlossomFactorCritical G st.y bl' := by
    intro b hb
    have hb_mem := (List.mem_filter.mp hb).1
    have hsubs_eq : subBlossoms bl' b.1 = subBlossoms st.blossoms b.1 := by
      rw [subBlossoms_eq_filter, subBlossoms_eq_filter]; dsimp only [bl']; rw [List.filter_filter]
      refine List.filter_congr fun c _ ↦ ?_
      by_cases hceq : c.1 = bz.1
      · have hnot : isProperSubList c.1 b.1 = false := by
          rw [Bool.eq_false_iff]; intro hprop
          have hnot_out := (List.mem_filter.mp hbz_out).2
          rw [Bool.not_eq_true', List.any_eq_false] at hnot_out
          have := hnot_out b hb_mem; rw [← hceq] at this
          exact absurd hprop (by simpa using this)
        simp [hnot]
      · simp [hceq]
    have hG_eq : blossomChildrenGraph G st.y bl' b.1 =
        blossomChildrenGraph G st.y st.blossoms b.1 :=
      blossomChildrenGraph_congr hsubs_eq htight_eq
    rw [hG_eq]; exact hFC b hb_mem
  set H' := contractedTightGraph G st.y bl'
  set S' := H'.vertices.toFinset
  have hrep_out : ∀ v < G.numVerts, v ∉ bz.1 → repNode bl' v = repNode st.blossoms v :=
    fun v _ hvNot ↦ by
      cases ho : outerBlossom st.blossoms v with
      | none =>
        have ho' : outerBlossom bl' v = none :=
          (outerBlossom_eq_none_iff hV').mpr fun b hb ↦
            (outerBlossom_eq_none_iff hV).mp ho b (List.mem_filter.mp hb).1
        exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
      | some Bmax =>
        obtain ⟨zmax, hBmax, hvBmax⟩ := (outerBlossom_eq_some_iff hV).mp ho
        have hBmax_mem := (List.mem_filter.mp hBmax).1
        have hne : Bmax ≠ bz.1 := fun h ↦ hvNot (h ▸ hvBmax)
        have hBmax_out' : (Bmax, zmax) ∈ outermostBlossoms bl' := by
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBmax_mem, decide_eq_true hne⟩, ?_⟩
          rw [Bool.not_eq_true', List.any_eq_false]
          intro c hc
          have hnot := (List.mem_filter.mp hBmax).2
          rw [Bool.not_eq_true', List.any_eq_false] at hnot
          exact hnot c (List.mem_filter.mp hc).1
        rw [repNode_of_mem_outermost hV' hBmax_out' hvBmax,
          repNode_of_mem_outermost hV hBmax hvBmax]
  have hrep_in : ∀ v ∈ bz.1, repNode bl' v = repNode (subBlossoms st.blossoms bz.1) v :=
    fun v hv ↦ by
      have hVsub := blossomFamilyValid_subBlossoms hV bz.1
      have hsame_mem : ∀ b ∈ bl', v ∈ b.1 → b ∈ subBlossoms st.blossoms bz.1 := fun b hb hvb ↦ by
        have hb_mem := (List.mem_filter.mp hb).1
        have hne : b.1 ≠ bz.1 := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
        rcases hV.2.2 b hb_mem bz hbz_mem with hsub | hsup | hdisj
        · refine List.mem_filter.mpr ⟨hb_mem, (isProperSubList_iff
            (pairwise_lt_nodup (hV.1 b hb_mem).1) (pairwise_lt_nodup (hV.1 bz hbz_mem).1)).mpr
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦
              hne (eq_of_pairwise_lt_toFinset_eq (hV.1 b hb_mem).1 (hV.1 bz hbz_mem).1 h)⟩)⟩
        · exfalso
          have hss : bz.1.toFinset ⊂ b.1.toFinset :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsup, fun h ↦
              hne (eq_of_pairwise_lt_toFinset_eq (hV.1 b hb_mem).1 (hV.1 bz hbz_mem).1 h.symm)⟩
          have hnot := (List.mem_filter.mp hbz_out).2
          rw [Bool.not_eq_true', List.any_eq_false] at hnot
          have hp := (isProperSubList_iff (pairwise_lt_nodup (hV.1 bz hbz_mem).1)
            (pairwise_lt_nodup (hV.1 b hb_mem).1)).mpr hss
          have := hnot b hb_mem; simp [hp] at this
        · exact absurd (List.mem_toFinset.mpr hv)
            (Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvb))
      cases ho : outerBlossom (subBlossoms st.blossoms bz.1) v with
      | none =>
        have ho' : outerBlossom bl' v = none :=
          (outerBlossom_eq_none_iff hV').mpr fun b hb hvb ↦
            (outerBlossom_eq_none_iff hVsub).mp ho b (hsame_mem b hb hvb) hvb
        exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
      | some Bmax =>
        obtain ⟨zmax, hBmax, hvBmax⟩ := (outerBlossom_eq_some_iff hVsub).mp ho
        have hBmax_sub := (List.mem_filter.mp hBmax).1
        have hBmax_mem := (List.mem_filter.mp hBmax_sub).1
        have hBmax_ss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hBmax_mem).1)
          (pairwise_lt_nodup (hV.1 bz hbz_mem).1)).mp (List.mem_filter.mp hBmax_sub).2
        have hne : Bmax ≠ bz.1 := fun h ↦ by rw [h] at hBmax_ss; exact lt_irrefl _ hBmax_ss
        have hBmax_out' : (Bmax, zmax) ∈ outermostBlossoms bl' := by
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBmax_mem, decide_eq_true hne⟩, ?_⟩
          rw [Bool.not_eq_true', List.any_eq_false]
          intro c hc
          by_cases hvc : v ∈ c.1
          · have hnot := (List.mem_filter.mp hBmax).2
            rw [Bool.not_eq_true', List.any_eq_false] at hnot
            exact hnot c (hsame_mem c hc hvc)
          · intro hprop
            have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hBmax_mem).1)
              (pairwise_lt_nodup (hV'.1 c hc).1)).mp hprop
            exact hvc (List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr hvBmax)))
        rw [repNode_of_mem_outermost hV' hBmax_out' hvBmax,
          repNode_of_mem_outermost hVsub hBmax hvBmax]
  set HB := blossomChildrenGraph G st.y st.blossoms bz.1
  have hrB_in_HB : bz.1.headD 0 ∈ HB.vertices.toFinset := by
    simp only [HB, List.mem_toFinset, mem_blossomChildrenGraph_vertices_iff]
    have h3 : 3 ≤ bz.1.length := (hV.1 bz hbz_mem).2.2.2.1
    have hhB : bz.1.headD 0 ∈ bz.1 := headD_mem_of_length_pos (by omega) 0
    refine ⟨(hV.1 bz hbz_mem).2.1 _ hhB, hhB, ?_⟩
    cases ho : outerBlossom (subBlossoms st.blossoms bz.1) (bz.1.headD 0) with
    | none => rw [repNode_eq_of_outerBlossom_none ho]
    | some B' =>
      have hVsub := blossomFamilyValid_subBlossoms hV bz.1
      obtain ⟨z', hB', hhB'⟩ := (outerBlossom_eq_some_iff hVsub).mp ho
      have hB'sub := (List.mem_filter.mp hB').1
      have hB'mem := (List.mem_filter.mp hB'sub).1
      have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hB'mem).1)
        (pairwise_lt_nodup (hV.1 bz hbz_mem).1)).mp (List.mem_filter.mp hB'sub).2
      have h3' : 3 ≤ B'.length := (hV.1 _ hB'mem).2.2.2.1
      have hmin1 : B'.headD (bz.1.headD 0) ≤ bz.1.headD 0 :=
        headD_le_of_pairwise_lt (hV.1 _ hB'mem).1 (bz.1.headD 0) hhB'
      have hmin2 : bz.1.headD 0 ≤ B'.headD (bz.1.headD 0) :=
        headD_le_of_pairwise_lt (hV.1 bz hbz_mem).1 0
          (List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr
            (headD_mem_of_length_pos (by omega : 0 < B'.length) (bz.1.headD 0)))))
      rw [repNode_eq_of_outerBlossom_some ho]; omega
  have hHB_sub_S' : ∀ c ∈ HB.vertices.toFinset, c ∈ S' ∧ c ∈ bz.1 := fun c hc ↦ by
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp hc)
    have hclt := List.mem_range.mp h1.1
    have hcB := List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp h1.2).1
    have hcrep := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp h1.2).2
    refine ⟨?_, hcB⟩
    simp only [S', H', List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
    exact ⟨hclt, (hrep_in c hcB).trans hcrep⟩
  have hS_out : ∀ r ∈ S, r ≠ bz.1.headD 0 → r ∈ S' ∧ r ∉ bz.1 := fun r hr hne ↦ by
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp hr)
    have hrlt := List.mem_range.mp h1.1
    have hrrep := decide_eq_true_eq.mp h1.2
    have hrNotB : r ∉ bz.1 := fun hrB ↦
      hne (hrrep.symm.trans (repNode_of_mem_outermost hV hbz_out hrB))
    refine ⟨?_, hrNotB⟩
    simp only [S', H', List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
    exact ⟨hrlt, (hrep_out r hrlt hrNotB).trans hrrep⟩
  have hS'_part : S' = HB.vertices.toFinset ∪ (S.erase (bz.1.headD 0)) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hr
      have h1 := List.mem_filter.mp (List.mem_toFinset.mp hr)
      have hrlt := List.mem_range.mp h1.1
      have hrr' := decide_eq_true_eq.mp h1.2
      by_cases hrB : r ∈ bz.1
      · left
        simp only [HB, List.mem_toFinset, mem_blossomChildrenGraph_vertices_iff]
        exact ⟨hrlt, hrB, (hrep_in r hrB).symm.trans hrr'⟩
      · right
        have h3 : 3 ≤ bz.1.length := (hV.1 bz hbz_mem).2.2.2.1
        have hne : r ≠ bz.1.headD 0 := fun h ↦ hrB (h ▸ headD_mem_of_length_pos (by omega) 0)
        refine ⟨hne, ?_⟩
        simp only [S, H, List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
        exact ⟨hrlt, (hrep_out r hrlt hrB).symm.trans hrr'⟩
    · rintro (hc | ⟨hne, hrS⟩)
      · exact (hHB_sub_S' r hc).1
      · exact (hS_out r hrS hne).1
  have hrB_A : bz.1.headD 0 ∈ H.toSimpleGraph.gallaiEdmondsA S := (mem_computeA_iff H _).mp hbz_A
  -- Reusable lift of ANY max matching m of H into H' with equal unmatched count!
  have hlift_max : ∀ m, H.toSimpleGraph.IsMatchOn S m →
      matchedOn S m = H.toSimpleGraph.maxMatchedOn S →
      ∃ m_lift, H'.toSimpleGraph.IsMatchOn S' m_lift ∧
        unmatchedOn S' m_lift = unmatchedOn S m ∧
        (∀ r ∈ S', m_lift r = none → r ∈ D.toFinset) ∧
        ∀ r ∈ S.erase (bz.1.headD 0), m r = none → m_lift r = none := fun m hm hmmax ↦ by
    obtain ⟨d_match, hdD, hmatch_rB⟩ :=
      (H.toSimpleGraph.gallai_edmonds_tightness hm hmmax).1 (bz.1.headD 0) hrB_A
    have hadj_rB := (hm.1 _ _ hmatch_rB).2.2
    obtain ⟨_, u_exit, hu_lt, v_exit, hv_lt, hru_exit, hrv_exit, ht_exit⟩ :=
      (adj_contractedTightGraph_iff hG ..).mp hadj_rB
    have hu_inB : u_exit ∈ bz.1 := by
      have hfib : u_exit ∈ fiberNodes G.numVerts st.blossoms (bz.1.headD 0) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, decide_eq_true hru_exit⟩
      rwa [fiberNodes_eq_blossom hV hbz_out] at hfib
    have hv_notB : v_exit ∉ bz.1 := fun hvB ↦
      (hm.1 _ _ hmatch_rB).2.2.ne ((repNode_of_mem_outermost hV hbz_out hvB).symm.trans hrv_exit)
    set c_exit := repNode bl' u_exit
    have hc_in : c_exit ∈ HB.vertices.toFinset := by
      simp only [HB, List.mem_toFinset, mem_blossomChildrenGraph_vertices_iff]
      have h1 : c_exit = repNode (subBlossoms st.blossoms bz.1) u_exit := hrep_in u_exit hu_inB
      have hVsub := blossomFamilyValid_subBlossoms hV bz.1
      have hc_B : c_exit ∈ bz.1 := by
        rw [h1]
        cases ho : outerBlossom (subBlossoms st.blossoms bz.1) u_exit with
        | none => rw [repNode_eq_of_outerBlossom_none ho]; exact hu_inB
        | some B' =>
          obtain ⟨z', hB', _⟩ := (outerBlossom_eq_some_iff hVsub).mp ho
          have hB'sub := (List.mem_filter.mp hB').1
          have hB'mem := (List.mem_filter.mp hB'sub).1
          have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hB'mem).1)
            (pairwise_lt_nodup (hV.1 bz hbz_mem).1)).mp (List.mem_filter.mp hB'sub).2
          have h3 : 3 ≤ B'.length := (hV.1 _ hB'mem).2.2.2.1
          rw [repNode_eq_of_outerBlossom_some ho]
          exact List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr
            (headD_mem_of_length_pos (by omega : 0 < B'.length) u_exit)))
      exact ⟨repNode_lt hV' hu_lt, hc_B, h1 ▸ repNode_idem hVsub u_exit⟩
    obtain ⟨mB, hmB, hmBmax⟩ :=
      HB.toSimpleGraph.exists_isMatchOn_maxMatchedOn (HB.vertices.toFinset.erase c_exit)
    have hfc_eq : HB.toSimpleGraph.maxMatchedOn (HB.vertices.toFinset.erase c_exit) =
        (HB.vertices.toFinset.erase c_exit).card := hFC bz hbz_mem c_exit hc_in
    rw [hfc_eq] at hmBmax
    have hmB_cov : ∀ c ∈ HB.vertices.toFinset.erase c_exit, (mB c).isSome = true := fun c hc ↦ by
      have hunm0 : unmatchedOn (HB.vertices.toFinset.erase c_exit) mB = 0 := by
        have := matchedOn_add_unmatchedOn (HB.vertices.toFinset.erase c_exit) mB; omega
      rw [unmatchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hunm0
      exact Option.isSome_iff_ne_none.mpr (hunm0 hc)
    have hd_ne_rB : d_match ≠ bz.1.headD 0 := (hm.1 _ _ hmatch_rB).2.2.ne.symm
    have hd_notB : d_match ∉ bz.1 := (hS_out d_match (hm.1 _ _ hmatch_rB).2.1 hd_ne_rB).2
    have hd_S' : d_match ∈ S' := (hS_out d_match (hm.1 _ _ hmatch_rB).2.1 hd_ne_rB).1
    have hc_ne_d : c_exit ≠ d_match := fun h ↦ hd_notB (h ▸ (hHB_sub_S' c_exit hc_in).2)
    let m_lift : ℕ → Option ℕ := fun r ↦
      if r = c_exit then some d_match
      else if r = d_match then some c_exit
      else if r ∈ HB.vertices.toFinset then mB r
      else m r
    have hm_lift : H'.toSimpleGraph.IsMatchOn S' m_lift := by
      have hadj_cd : H'.toSimpleGraph.Adj c_exit d_match :=
        (adj_contractedTightGraph_iff hG ..).mpr ⟨hc_ne_d, u_exit, hu_lt, v_exit, hv_lt, rfl,
          (hrep_out v_exit hv_lt hv_notB).trans hrv_exit, (htight_eq _ _).symm ▸ ht_exit⟩
      refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
      · simp only [m_lift] at hab; split_ifs at hab with ha1 ha2 ha3
        · subst ha1; cases hab; exact ⟨(hHB_sub_S' c_exit hc_in).1, hd_S', hadj_cd⟩
        · subst ha2; cases hab; exact ⟨hd_S', (hHB_sub_S' c_exit hc_in).1, hadj_cd.symm⟩
        · have h1 := hmB.1 a b hab
          obtain ⟨hne, x, hxB, y, hyB, hrx, hry, ht⟩ :=
            (adj_blossomChildrenGraph_iff hG ..).mp h1.2.2
          exact ⟨(hHB_sub_S' a (Finset.mem_of_mem_erase h1.1)).1,
            (hHB_sub_S' b (Finset.mem_of_mem_erase h1.2.1)).1,
            (adj_contractedTightGraph_iff hG ..).mpr
              ⟨hne, x, (hV.1 bz hbz_mem).2.1 x hxB, y, (hV.1 bz hbz_mem).2.1 y hyB,
                (hrep_in x hxB).trans hrx, (hrep_in y hyB).trans hry, (htight_eq x y).symm ▸ ht⟩⟩
        · have h1 := hm.1 a b hab
          have ha_ne : a ≠ bz.1.headD 0 := fun h ↦ ha3 (h ▸ hrB_in_HB)
          have hb_ne : b ≠ bz.1.headD 0 := fun h ↦ by
            have := hm.2 a b hab; rw [h, hmatch_rB] at this
            exact ha2 (Option.some.inj this.symm)
          obtain ⟨hne, x, hx, y, hy, hrx, hry, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp h1.2.2
          have hxNotB : x ∉ bz.1 := fun hxB ↦
            ha_ne (hrx.symm.trans (repNode_of_mem_outermost hV hbz_out hxB))
          have hyNotB : y ∉ bz.1 := fun hyB ↦
            hb_ne (hry.symm.trans (repNode_of_mem_outermost hV hbz_out hyB))
          exact ⟨(hS_out a h1.1 ha_ne).1, (hS_out b h1.2.1 hb_ne).1,
            (adj_contractedTightGraph_iff hG ..).mpr ⟨hne, x, hx, y, hy,
              (hrep_out x hx hxNotB).trans hrx, (hrep_out y hy hyNotB).trans hry,
              (htight_eq x y).symm ▸ ht⟩⟩
      · simp only [m_lift] at hab ⊢; split_ifs at hab with ha1 ha2 ha3
        · subst ha1; cases hab; simp [hc_ne_d.symm]
        · subst ha2; cases hab; simp
        · have h1 := hmB.1 a b hab
          have hbne := (Finset.mem_erase.mp h1.2.1).1
          have hbHB := Finset.mem_of_mem_erase h1.2.1
          have hbd : b ≠ d_match := fun h ↦ hd_notB (h ▸ (hHB_sub_S' b hbHB).2)
          simp [hbne, hbd, hbHB, hmB.2 a b hab]
        · have h1 := hm.1 a b hab
          have hb_ne : b ≠ bz.1.headD 0 := fun h ↦ by
            have := hm.2 a b hab; rw [h, hmatch_rB] at this
            exact ha2 (Option.some.inj this.symm)
          have hbNotHB : b ∉ HB.vertices.toFinset := fun h ↦
            (hS_out b h1.2.1 hb_ne).2 (hHB_sub_S' b h).2
          have hb_ne_c : b ≠ c_exit := fun h ↦ hbNotHB (h ▸ hc_in)
          have hb_ne_d : b ≠ d_match := fun h ↦ by
            have := hm.2 a b hab; rw [h, hm.2 _ _ hmatch_rB] at this
            exact ha3 ((Option.some.inj this.symm) ▸ hrB_in_HB)
          simp [hb_ne_c, hb_ne_d, hbNotHB, hm.2 a b hab]
    have hml_none_out : ∀ r ∈ S.erase (bz.1.headD 0), m_lift r = none ↔ m r = none := fun r hr ↦ by
      obtain ⟨hne, hrS⟩ := Finset.mem_erase.mp hr
      have hrNotB := (hS_out r hrS hne).2
      have hrNotHB : r ∉ HB.vertices.toFinset := fun h ↦ hrNotB (hHB_sub_S' r h).2
      have hr_ne_c : r ≠ c_exit := fun h ↦ hrNotHB (h ▸ hc_in)
      by_cases hrd : r = d_match
      · subst hrd
        simp only [m_lift, hc_ne_d.symm, ↓reduceIte, reduceCtorEq, false_iff]
        have := hm.2 _ _ hmatch_rB; simp [this]
      · simp only [m_lift, hr_ne_c, hrd, hrNotHB, ↓reduceIte]
    have hml_in_HB : ∀ c ∈ HB.vertices.toFinset, m_lift c ≠ none := fun c hc ↦ by
      simp only [m_lift]; split_ifs with h1 h2
      · simp
      · simp
      · have hsome := hmB_cov c (Finset.mem_erase.mpr ⟨h1, hc⟩)
        exact Option.isSome_iff_ne_none.mp hsome
    have hunm_eq : unmatchedOn S' m_lift = unmatchedOn S m := by
      have h1 : unmatchedOn S' m_lift = unmatchedOn (S.erase (bz.1.headD 0)) m_lift := by
        simp only [unmatchedOn_def, hS'_part, Finset.filter_union]
        have hempty : HB.vertices.toFinset.filter (fun x ↦ m_lift x = none) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; exact hml_in_HB
        rw [hempty, Finset.empty_union]
      have h2 : unmatchedOn (S.erase (bz.1.headD 0)) m_lift =
          unmatchedOn (S.erase (bz.1.headD 0)) m := by
        simp only [unmatchedOn_def]; congr 1; ext r; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, (hml_none_out r hr).mp h⟩,
          fun ⟨hr, h⟩ ↦ ⟨hr, (hml_none_out r hr).mpr h⟩⟩
      have h3 : unmatchedOn S m = unmatchedOn (S.erase (bz.1.headD 0)) m := by
        simp only [unmatchedOn_def]
        have hrBS : bz.1.headD 0 ∈ S := (mem_gallaiEdmondsA.mp hrB_A).1
        conv_lhs => rw [← Finset.insert_erase hrBS]
        rw [Finset.filter_insert]
        simp only [hmatch_rB, reduceCtorEq, ↓reduceIte]
      rw [h1, h2, h3]
    have hunm_in : ∀ r ∈ S', m_lift r = none → r ∈ D.toFinset := fun r hr hmr ↦ by
      rw [hS'_part] at hr
      rcases Finset.mem_union.mp hr with hc | her
      · exact absurd hmr (hml_in_HB r hc)
      · exact List.mem_toFinset.mpr ((mem_computeD_iff H r).mpr
          (mem_gallaiEdmondsD.mpr ⟨Finset.mem_of_mem_erase her, m, hm, hmmax,
            (hml_none_out r her).mp hmr⟩))
    exact ⟨m_lift, hm_lift, hunm_eq, hunm_in, fun r hr hmr ↦ (hml_none_out r hr).mpr hmr⟩
  -- Preserve DualInv G st'
  obtain ⟨m₀, hm₀, hm₀max⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn S
  obtain ⟨m_lift₀, hm_lift₀, hunm₀, hunm_in₀, _⟩ := hlift_max m₀ hm₀ hm₀max
  have hpar_old : ∀ v < G.numVerts, repNode bl' v ∈ D.toFinset →
      st.y.getD v 0 % 2 = p % 2 := fun v hv hvD ↦ by
    have hvD' := List.mem_toFinset.mp hvD
    have hvNotB : v ∉ bz.1 := fun hvB ↦ by
      have h1 : repNode bl' v ∈ bz.1 := by
        have hVsub := blossomFamilyValid_subBlossoms hV bz.1
        rw [hrep_in v hvB]
        cases ho : outerBlossom (subBlossoms st.blossoms bz.1) v with
        | none => rw [repNode_eq_of_outerBlossom_none ho]; exact hvB
        | some B' =>
          obtain ⟨z', hB', _⟩ := (outerBlossom_eq_some_iff hVsub).mp ho
          have hB'sub := (List.mem_filter.mp hB').1
          have hB'mem := (List.mem_filter.mp hB'sub).1
          have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hB'mem).1)
            (pairwise_lt_nodup (hV.1 bz hbz_mem).1)).mp (List.mem_filter.mp hB'sub).2
          have h3 : 3 ≤ B'.length := (hV.1 _ hB'mem).2.2.2.1
          rw [repNode_eq_of_outerBlossom_some ho]
          exact List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr
            (headD_mem_of_length_pos (by omega : 0 < B'.length) v)))
      have hrvS := H.toSimpleGraph.gallaiEdmondsD_subset S ((mem_computeD_iff H _).mp hvD')
      have hrr := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hrvS)).2
      have heq := hrr.symm.trans (repNode_of_mem_outermost hV hbz_out h1)
      exact Finset.disjoint_left.mp (H.toSimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
        ((mem_computeD_iff H _).mp (heq ▸ hvD')) hrB_A
    rw [hrep_out v hv hvNotB] at hvD'
    exact hpar v hv hvD'
  have hInv' : DualInv G st' :=
    ⟨hV', hF', hFC', ⟨p, parity_const_on_D_of_lift hG hV' hFC' hm_lift₀ hunm_in₀ hpar_old⟩,
      fun h ↦ by simp [st', hdone0] at h, fun h ↦ by simp [st', hdone0] at h, by simp [st', hdone0]⟩
  -- Prove dualDeficiency G st' ≤ dualDeficiency G st and strict progress!
  have hdef_le : dualDeficiency G st' ≤ dualDeficiency G st := by
    change S'.card - H'.toSimpleGraph.maxMatchedOn S' ≤ S.card - H.toSimpleGraph.maxMatchedOn S
    have h1 := matchedOn_add_unmatchedOn S m₀
    have h2 := matchedOn_add_unmatchedOn S' m_lift₀
    have hle := matchedOn_le_maxMatchedOn hm_lift₀
    omega
  refine ⟨hInv', totalPotential_lt_of_def_or_psi ?_⟩
  by_cases hlt : dualDeficiency G st' < dualDeficiency G st
  · exact Or.inl hlt
  · right
    have hdef_eq : dualDeficiency G st' = dualDeficiency G st := by omega
    refine ⟨hdef_eq, ?_⟩
    set D' := computeD H'
    -- D ⊆ D'
    have hD_sub_D' : D.toFinset ⊆ D'.toFinset := fun r hr ↦ by
      have hrGE := (mem_computeD_iff H r).mp (List.mem_toFinset.mp hr)
      obtain ⟨hrS, m, hm, hmmax, hmr⟩ := mem_gallaiEdmondsD.mp hrGE
      have hrne : r ≠ bz.1.headD 0 := fun h ↦
        Finset.disjoint_left.mp (H.toSimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
          (h ▸ hrGE) hrB_A
      obtain ⟨m_lift, hm_lift, hunm_eq, _, hnone_out⟩ := hlift_max m hm hmmax
      have hm_lift_max : matchedOn S' m_lift = H'.toSimpleGraph.maxMatchedOn S' := by
        have h1 := matchedOn_add_unmatchedOn S m
        have h2 := matchedOn_add_unmatchedOn S' m_lift
        have hdef : S'.card - H'.toSimpleGraph.maxMatchedOn S' =
            S.card - H.toSimpleGraph.maxMatchedOn S := hdef_eq
        have hle1 := H.toSimpleGraph.maxMatchedOn_le_card S
        have hle2 := H'.toSimpleGraph.maxMatchedOn_le_card S'
        have hmmax' : matchedOn S m = H.toSimpleGraph.maxMatchedOn S := hmmax
        omega
      exact List.mem_toFinset.mpr ((mem_computeD_iff H' r).mpr (mem_gallaiEdmondsD.mpr
        ⟨(hS_out r hrS hrne).1, m_lift, hm_lift, hm_lift_max,
          hnone_out r (Finset.mem_erase.mpr ⟨hrne, hrS⟩) hmr⟩))
    -- Fiber length unchanged on r ∈ D
    have hfib_eq : ∀ r ∈ D.toFinset,
        (fiberNodes G.numVerts bl' r).length = (fiberNodes G.numVerts st.blossoms r).length :=
      fun r hr ↦ by
        have hrGE := (mem_computeD_iff H r).mp (List.mem_toFinset.mp hr)
        have hrne : r ≠ bz.1.headD 0 := fun h ↦
          Finset.disjoint_left.mp (H.toSimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
            (h ▸ hrGE) hrB_A
        congr 1; refine fiberNodes_congr_iff fun v hvlt ↦ ?_
        by_cases hvB : v ∈ bz.1
        · have hrep1 : repNode st.blossoms v = bz.1.headD 0 :=
            repNode_of_mem_outermost hV hbz_out hvB
          have hrep2_in : repNode bl' v ∈ bz.1 := by
            have hVsub := blossomFamilyValid_subBlossoms hV bz.1
            rw [hrep_in v hvB]
            cases ho : outerBlossom (subBlossoms st.blossoms bz.1) v with
            | none => rw [repNode_eq_of_outerBlossom_none ho]; exact hvB
            | some B' =>
              obtain ⟨z', hB', _⟩ := (outerBlossom_eq_some_iff hVsub).mp ho
              have hB'sub := (List.mem_filter.mp hB').1
              have hB'mem := (List.mem_filter.mp hB'sub).1
              have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 _ hB'mem).1)
                (pairwise_lt_nodup (hV.1 bz hbz_mem).1)).mp (List.mem_filter.mp hB'sub).2
              have h3 : 3 ≤ B'.length := (hV.1 _ hB'mem).2.2.2.1
              rw [repNode_eq_of_outerBlossom_some ho]
              exact List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr
                (headD_mem_of_length_pos (by omega : 0 < B'.length) v)))
          have hrNotB := (hS_out r (H.toSimpleGraph.gallaiEdmondsD_subset S hrGE) hrne).2
          have hne2 : repNode bl' v ≠ r := fun h ↦ hrNotB (h ▸ hrep2_in)
          rw [hrep1]; exact iff_of_false hne2 hrne.symm
        · rw [hrep_out v hvlt hvB]
    have hphi1_le : 2 * numVD G st - D.length ≤ 2 * numVD G st' - D'.length := by
      rw [two_mul_numVD_sub_len_eq_sum hV, two_mul_numVD_sub_len_eq_sum hV']
      calc ∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts st.blossoms r).length - 1)
          = ∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts bl' r).length - 1) :=
            Finset.sum_congr rfl fun r hr ↦ by rw [hfib_eq r hr]
        _ ≤ ∑ r ∈ D'.toFinset, (2 * (fiberNodes G.numVerts bl' r).length - 1) :=
            Finset.sum_le_sum_of_subset hD_sub_D'
    -- V(D) ⊆ V(D'), so numNonDBlossoms strictly drops by ≥ 1 (at least bz disappeared!)
    have hVD_mono : ∀ v < G.numVerts, repNode st.blossoms v ∈ D → repNode bl' v ∈ D' :=
      fun v hv hvD ↦ by
        have hvNotB : v ∉ bz.1 := fun hvB ↦
          Finset.disjoint_left.mp (H.toSimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
            ((mem_computeD_iff H _).mp ((repNode_of_mem_outermost hV hbz_out hvB) ▸ hvD)) hrB_A
        rw [hrep_out v hv hvNotB]
        exact List.mem_toFinset.mp (hD_sub_D' (List.mem_toFinset.mpr hvD))
    have hnonD_lt : numNonDBlossoms G st' + 1 ≤ numNonDBlossoms G st := by
      have hbz_nonD : bz ∈ st.blossoms.filter fun b ↦
          !(b.1.all fun v ↦ D.contains (repNode st.blossoms v)) := by
        refine List.mem_filter.mpr ⟨hbz_mem, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hall
        have h3 : 3 ≤ bz.1.length := (hV.1 bz hbz_mem).2.2.2.1
        have hhB : bz.1.headD 0 ∈ bz.1 := headD_mem_of_length_pos (by omega) 0
        have hmemD := List.contains_iff_mem.mp (List.all_eq_true.mp hall _ hhB)
        rw [repNode_of_mem_outermost hV hbz_out hhB] at hmemD
        exact Finset.disjoint_left.mp (H.toSimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
          ((mem_computeD_iff H _).mp hmemD) hrB_A
      have hnod_bl : st.blossoms.Nodup := List.Nodup.of_map Prod.fst hV.2.1
      have hnod_st' : (bl'.filter fun b ↦
          !(b.1.all fun v ↦ D'.contains (repNode bl' v))).Nodup :=
        (hnod_bl.filter _).filter _
      have hnod_st : (st.blossoms.filter fun b ↦
          !(b.1.all fun v ↦ D.contains (repNode st.blossoms v))).Nodup := hnod_bl.filter _
      rw [numNonDBlossoms_eq, numNonDBlossoms_eq]; dsimp only [st']
      rw [← List.toFinset_card_of_nodup hnod_st', ← List.toFinset_card_of_nodup hnod_st]
      have hss : (bl'.filter fun b ↦ !(b.1.all fun v ↦ D'.contains (repNode bl' v))).toFinset ⊂
          (st.blossoms.filter fun b ↦
            !(b.1.all fun v ↦ D.contains (repNode st.blossoms v))).toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨hbbl', hnot'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
          have hbmem := (List.mem_filter.mp hbbl').1
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hbmem, ?_⟩)
          rw [Bool.not_eq_true', Bool.eq_false_iff] at hnot' ⊢
          intro hall; apply hnot'
          rw [List.all_eq_true] at hall ⊢
          intro v hv
          exact List.contains_iff_mem.mpr
            (hVD_mono v ((hV.1 b hbmem).2.1 v hv) (List.contains_iff_mem.mp (hall v hv)))
        · have hmem' : bz ∈ (bl'.filter fun b ↦
              !(b.1.all fun v ↦ D'.contains (repNode bl' v))).toFinset :=
            heq.symm ▸ List.mem_toFinset.mpr hbz_nonD
          have hne := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_filter.mp
            (List.mem_toFinset.mp hmem')).1).2
          exact hne rfl
      exact Finset.card_lt_card hss
    have hnonD_le_N : numNonDBlossoms G st ≤ G.numVerts :=
      (List.length_filter_le _ _).trans (length_blossoms_le hV)
    have hbit0 : zeroABlossomBit G st ≤ 1 := zeroABlossomBit_le_one G st
    change 2 * ((2 * numVD G st - D.length) + (G.numVerts - numNonDBlossoms G st)) +
      zeroABlossomBit G st <
      2 * ((2 * numVD G st' - D'.length) + (G.numVerts - numNonDBlossoms G st')) +
      zeroABlossomBit G st'
    omega

end Papers.arxiv_2208_06847
