module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.PolyTimeState

/-!
# Soundness and Progress of a Single Polynomial-Time Degree-Reduction Step

This module proves `reduceDegreeStep_spec`, establishing that each polynomial-time contraction step
`reduceDegreeStep` (implementing the constructive proof of Lemma ,
`fopathwidth.tex:1490–1501`) preserves normalized ranked path-decomposition validity, preserves
satisfaction of all first-order graph sentences of quantifier rank at most `q`, and either strictly
decreases the vertex count or certifies the elementary bag-count bound
`3 * r * pathwidthDelta r q r` on every vertex.
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open PaperLib Cslib.Complexity Turing.MultiTapeTM FirstOrder Language Cslib.Logic.FO

private lemma elem_eq_mem {l : List ℕ} {x : ℕ} : (l.elem x = true) ↔ x ∈ l :=
  ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩

private lemma elem_eq_false_iff {l : List ℕ} {x : ℕ} : (l.elem x = false) ↔ x ∉ l :=
  ⟨fun h hm ↦ Bool.noConfusion (h.symm.trans (List.elem_eq_true_of_mem hm)),
   fun h ↦ Bool.eq_false_iff.mpr fun ht ↦ h (List.mem_of_elem_eq_true ht)⟩

private lemma getD_elem_eq_true_iff {bs : List (List ℕ)} {j : ℕ} (hj : j < bs.length) {u : ℕ} :
    (bs.getD j []).elem u = true ↔ u ∈ bs[j] := by
  rw [elem_eq_mem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private lemma getD_elem_eq_false_iff {bs : List (List ℕ)} {j : ℕ} (hj : j < bs.length) {u : ℕ} :
    (bs.getD j []).elem u = false ↔ u ∉ bs[j] := by
  rw [elem_eq_false_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private lemma card_finset_subtype_eq_length {verts : List ℕ} (hnd : verts.Nodup) :
    (Set.univ : Set {u // u ∈ verts}).ncard = verts.length := by
  classical
  let e : {u // u ∈ verts} ≃ verts.toFinset :=
    { toFun := fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, List.mem_toFinset.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd]

/-- Soundness of the `q = 0` vertex-deletion contraction step. -/
private lemma reduceDegreeStep_zero_spec {r : ℕ} (hr : 1 ≤ r) {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) {v₀ : ℕ} (hv₀_mem : v₀ ∈ st.verts) :
    let verts' := st.verts.filter fun u ↦ u != v₀
    let st' : RankedState :=
      ⟨verts', canonicalEdges st.toGraph verts', dedupBags verts' st.bags,
       st.ranks.filter fun vr ↦ verts'.elem vr.1⟩
    st'.Valid r hr V₀ ∧
    (∀ φ : Language.graph.Sentence, quantifierRank φ ≤ 0 →
      (modelsSentence st.toGraph.induced φ ↔ modelsSentence st'.toGraph.induced φ)) ∧
    st'.verts.length < st.verts.length := by
  classical
  intro verts' st'
  have hN := hv.isNormalized
  have hR := hN.isRanked
  have hPD := hR.isPathDecomp
  have hv'_sub : verts' <+ st.verts := List.filter_sublist
  have hv'_nd : verts'.Nodup := hv.verts_nodup.filter _
  have hv'_lt : verts'.length < st.verts.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨v₀, hv₀_mem, by simp⟩
  let G' : Graph := ⟨verts', canonicalEdges st.toGraph verts'⟩
  have hadj' {u w : ℕ} (hu : u ∈ verts') (hw : w ∈ verts') :
      G'.toSimpleGraph.Adj u w ↔ st.toGraph.toSimpleGraph.Adj u w := by
    rw [Graph.toSimpleGraph_adj]
    simp only [G', mem_canonicalEdges_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, _, ha⟩ ↦ ha) (fun ⟨_, _, ha⟩ ↦ ha.symm),
      fun ha ↦ ⟨ha.ne, Or.inl ⟨hu, hw, ha⟩⟩⟩
  have hraw_val : isValidBagsBool G' r verts'
      (st.bags.map fun B ↦ verts'.filter B.elem) = true := by
    rw [isValidBagsBool_eq_true_iff]
    refine ⟨by simp [List.ne_nil_of_length_pos hPD.one_le], fun A hA ↦ ?_,
      fun u hu ↦ ?_, fun u hu w hw ha ↦ ?_,
      fun u hu a b c ha hb hc hab hbc hua huc ↦ ?_⟩
    · obtain ⟨B, hBm, rfl⟩ := List.mem_map.mp hA
      refine ⟨?_, fun u hu ↦ (List.mem_filter.mp hu).1⟩
      obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hBm
      rw [← List.toFinset_card_of_nodup (hv'_nd.filter _)]
      let rf (u : ℕ) : Fin r := ⟨st.rankOf u % r, Nat.mod_lt _ hr⟩
      calc (verts'.filter st.bags[bi].elem).toFinset.card
          ≤ (Finset.univ : Finset (Fin r)).card :=
            Finset.card_le_card_of_injOn rf (fun _ _ ↦ Finset.mem_univ _)
              fun u₁ h1 u₂ h2 heq ↦ by
                have ⟨g1, b1⟩ := List.mem_filter.mp (List.mem_toFinset.mp h1)
                have ⟨g2, b2⟩ := List.mem_filter.mp (List.mem_toFinset.mp h2)
                let x₁ : {u // u ∈ st.toGraph.vertices} := ⟨u₁, hv'_sub.subset g1⟩
                let x₂ : {u // u ∈ st.toGraph.vertices} := ⟨u₂, hv'_sub.subset g2⟩
                have hinj := hR.bag_injOn ⟨bi, hbi⟩
                  (show x₁ ∈ st.bagSet ⟨bi, hbi⟩ from elem_eq_mem.mp b1)
                  (show x₂ ∈ st.bagSet ⟨bi, hbi⟩ from elem_eq_mem.mp b2) heq
                exact congrArg Subtype.val hinj
        _ = r := Finset.card_fin r
    · obtain ⟨b, hub⟩ := hPD.exists_mem_of_vertex ⟨u, hv'_sub.subset hu⟩
      exact ⟨_, List.mem_map_of_mem (List.getElem_mem b.isLt),
        List.mem_filter.mpr ⟨hu, elem_eq_mem.mpr hub⟩⟩
    · obtain ⟨b, hub, hwb⟩ := hPD.exists_bag_of_adj
        (u := ⟨u, hv'_sub.subset hu⟩) (v := ⟨w, hv'_sub.subset hw⟩) ((hadj' hu hw).mp ha)
      exact ⟨_, List.mem_map_of_mem (List.getElem_mem b.isLt),
        List.mem_filter.mpr ⟨hu, elem_eq_mem.mpr hub⟩,
        List.mem_filter.mpr ⟨hw, elem_eq_mem.mpr hwb⟩⟩
    · simp only [List.length_map, List.getElem_map, List.mem_filter, hu, true_and,
        elem_eq_mem] at ha hb hc hua huc ⊢
      let xu : {v // v ∈ st.toGraph.vertices} := ⟨u, hv'_sub.subset hu⟩
      exact hPD.inter_subset_of_le (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (l := ⟨c, hc⟩)
        hab hbc (show xu ∈ st.bagSet ⟨a, ha⟩ ∩ st.bagSet ⟨c, hc⟩ from ⟨hua, huc⟩)
  have hdedup_eq : dedupBags verts' st.bags =
      dedupBags verts' (st.bags.map fun B ↦ verts'.filter B.elem) :=
    (dedupBags_map_filter verts' st.bags).symm
  obtain ⟨hd_val, hd_sub, _, hd_len⟩ := dedupBags_spec hv'_nd hraw_val
  rw [← hdedup_eq] at hd_val hd_sub hd_len
  have hro (u : ℕ) (hu : u ∈ verts') : st'.rankOf u = st.rankOf u :=
    st.rankOf_filter_verts hu
  have hbag_from_orig : ∀ B ∈ st'.bags, ∃ b : Fin st.bags.length,
      ∀ u ∈ B, u ∈ st.bags[b.val] := fun B hB ↦ by
    obtain ⟨B₀, hB₀, rfl⟩ := mem_dedupBags hB
    obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hB₀
    exact ⟨⟨bi, hbi⟩, fun u hu ↦ elem_eq_mem.mp (List.mem_filter.mp hu).2⟩
  obtain ⟨hd_ne, _, hd_cov, hd_edge, hd_int⟩ :=
    (isValidBagsBool_eq_true_iff G' r verts' st'.bags).mp hd_val
  have hN' : IsNormalizedPathDecomp st'.toGraph.induced st'.bagSet (st'.rankFin r hr) := by
    refine ⟨⟨⟨List.length_pos_of_ne_nil hd_ne, ?_, ?_, ?_⟩,
      fun b x hx y hy hρeq ↦ Subtype.ext ?_⟩, fun x j hxj ↦ ?_, fun b hb_pos hsub ↦ ?_⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, RankedState.mem_bagSet_iff]
      obtain ⟨B, hBm, hxB⟩ := hd_cov x.val x.2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hBm
      exact ⟨⟨i, hi⟩, hxB⟩
    · intro x y ha
      obtain ⟨B, hBm, hxB, hyB⟩ := hd_edge x.val x.2 y.val y.2 ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hBm
      exact ⟨⟨i, hi⟩, hxB, hyB⟩
    · intro a b c hab hbc x ⟨h1, h2⟩
      exact hd_int x.val x.2 a.val b.val c.val a.isLt b.isLt c.isLt hab hbc h1 h2
    · obtain ⟨bo, hbo⟩ := hbag_from_orig st'.bags[b.val] (List.getElem_mem b.isLt)
      let x₁ : {u // u ∈ st.toGraph.vertices} := ⟨x.val, hv'_sub.subset x.2⟩
      let y₁ : {u // u ∈ st.toGraph.vertices} := ⟨y.val, hv'_sub.subset y.2⟩
      have hρeq' : st.rankFin r hr x₁ = st.rankFin r hr y₁ := by
        apply Fin.ext
        have hval := congrArg Fin.val hρeq
        simpa only [RankedState.val_rankFin, hro x.val x.2, hro y.val y.2, x₁, y₁] using hval
      have hinj := hR.bag_injOn bo
        (show x₁ ∈ st.bagSet bo from hbo x.val hx)
        (show y₁ ∈ st.bagSet bo from hbo y.val hy) hρeq'
      exact @congrArg {u // u ∈ st.toGraph.vertices} ℕ x₁ y₁ Subtype.val hinj
    · let emb : {u // u ∈ st'.toGraph.vertices} → {u // u ∈ st.toGraph.vertices} :=
        fun y ↦ ⟨y.val, hv'_sub.subset y.2⟩
      have hinj_sub : Function.Injective emb :=
        fun a b h ↦ Subtype.ext (@congrArg {u // u ∈ st.toGraph.vertices} ℕ _ _ Subtype.val h)
      rw [← Set.ncard_image_of_injective
        {u : {v // v ∈ st'.toGraph.vertices} |
          st'.rankFin r hr u = j ∧ ∃ b, x ∈ st'.bagSet b ∧ u ∈ st'.bagSet b} hinj_sub]
      refine (Set.ncard_le_ncard (fun z hz ↦ ?_)
        (Set.toFinite _)).trans (hN.ncard_higher_le (emb x) j
          (Fin.lt_def.mpr (by
            have hlt : (st'.rankFin r hr x).val < j.val := hxj
            simpa only [RankedState.val_rankFin, hro x.val x.2, emb] using hlt)))
      obtain ⟨y, ⟨hρy, b, hxb, hyb⟩, rfl⟩ := hz
      obtain ⟨bo, hbo⟩ := hbag_from_orig st'.bags[b.val] (List.getElem_mem b.isLt)
      refine ⟨Fin.ext (by
          have hv := congrArg Fin.val hρy
          simpa only [RankedState.val_rankFin, hro y.val y.2, emb] using hv),
        bo, hbo x.val hxb, hbo y.val hyb⟩
    · have hnr : ∀ (l acc : List (List ℕ)),
          (∀ (k : ℕ) (hk : k + 1 < acc.length), ∃ u ∈ acc[k + 1], u ∉ acc[k]) →
          (∀ B ∈ l, B <+ verts') → (∀ A ∈ acc, A <+ verts') →
          let res := l.foldl dedupStep acc
          ∀ (k : ℕ) (hk : k + 1 < res.length), ∃ u ∈ res[k + 1], u ∉ res[k] := by
        intro l; induction l with
        | nil => intro _ h _ _; exact h
        | cons B l ih =>
          intro acc hch hl hacc
          have hp := dedupStep_properties verts' acc B (hl B List.mem_cons_self) hacc hch
          exact ih _ hp.2.2.2.2.2.2 (fun B' h ↦ hl B' (List.mem_cons_of_mem _ h)) hp.2.1
      have hbags_fold : st'.bags = (st.bags.map fun B ↦ verts'.filter B.elem).foldl dedupStep [] :=
        rfl
      have hlen_lt : b.val - 1 + 1 <
          ((st.bags.map fun B ↦ verts'.filter B.elem).foldl dedupStep []).length := by
        rw [← hbags_fold]; have := b.isLt; omega
      obtain ⟨u, hub, hun⟩ := hnr (st.bags.map fun B ↦ verts'.filter B.elem) []
        (by intro _ h; simp at h)
        (by intro B hB; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hB; exact List.filter_sublist)
        (by simp) (b.val - 1) hlen_lt
      have hb_idx : b.val - 1 + 1 = b.val := by omega
      simp only [hb_idx] at hub
      have hub' : u ∈ st'.bags[b.val] := hub
      have hu' : u ∈ verts' := (hd_sub _ (List.getElem_mem b.isLt)).subset hub'
      have hun' : u ∉ st'.bags[b.val - 1]'(by omega) := hun
      exact hun' (hsub (show (⟨u, hu'⟩ : {x // x ∈ st'.toGraph.vertices}) ∈ st'.bagSet b from hub'))
  refine ⟨⟨hv'_sub.trans hv.verts_sub, hv'_nd, ?_, hd_sub, hd_len,
    (List.Sublist.map Prod.fst List.filter_sublist).trans hv.ranks_sub,
    fun u hu ↦ hro u hu ▸ hv.rank_lt u (hv'_sub.subset hu), hN'⟩,
    fun φ hφ ↦ modelsSentence_iff_of_quantifierRank_zero _ _ (Nat.eq_zero_of_le_zero hφ),
    hv'_lt⟩
  refine List.flatMap_congr fun u hu ↦ ?_
  congr 1; refine List.filter_congr fun w hw ↦ Bool.eq_iff_iff.mpr ?_
  exact (Graph.adjBool_eq_true_iff _ _ _).trans
    ((hadj' hu hw).symm.trans (Graph.adjBool_eq_true_iff _ _ _).symm)

/-- Soundness of `execSplice` on a verified good pair `(p₀, q₀)` for `q ≥ 1`. -/
private lemma execSplice_spec {r : ℕ} (hr : 1 ≤ r) {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) {q i₀ a₃ a₄ d_true p₀ q₀ : ℕ}
    (hq_pos : 1 ≤ q) (hi₀_lt : i₀ < r) (ha₄_lt : a₄ < st.bags.length)
    (hd_ge : 3 * r ≤ d_true)
    {Tlist : List ℕ} (hT_sub : ∀ t ∈ Tlist, t ∈ st.verts)
    (hT_sec : ∀ j : Fin st.bags.length, a₃ ≤ j.val → j.val ≤ a₄ →
      ∀ x : {u // u ∈ st.toGraph.vertices},
        x ∈ terminalSet (fun i : Fin Tlist.length ↦
          (⟨Tlist[i.val], hT_sub _ (List.getElem_mem i.isLt)⟩ : {u // u ∈ st.toGraph.vertices})) ↔
          x ∈ st.bagSet j ∧ (⟨i₀, hi₀_lt⟩ : Fin r) ≤ st.rankFin r hr x)
    (hΔ_sec : ∀ w ∈ nonterminalSet (fun i : Fin Tlist.length ↦
        (⟨Tlist[i.val], hT_sub _ (List.getElem_mem i.isLt)⟩ : {u // u ∈ st.toGraph.vertices})),
      (∃ j : Fin st.bags.length, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ st.bagSet j) →
      bagCount st.bagSet w ≤ 3 * r * d_true)
    (hp₀_lo : a₃ + 4 * hatL r q d_true + 4 * (3 * r * d_true) ≤ p₀)
    (hpq_gap : p₀ + 6 * hatL r q d_true < q₀)
    (hq₀_hi : q₀ + 4 * hatL r q d_true + 4 * (3 * r * d_true) ≤ a₄)
    (hpq_iso_b : isBlockIsoBool r st Tlist
      (p₀ - hatL r q d_true) (p₀ + hatL r q d_true)
      (q₀ - hatL r q d_true) (q₀ + hatL r q d_true) = true)
    (hgs_len : 2 ^ q ≤
      (greedyIsoStarts r st Tlist a₄ (3 * r * d_true) (hatL r q d_true) p₀ q₀).length) :
    let st' := execSplice st Tlist (hatL r q d_true) p₀ q₀
    st'.Valid r hr V₀ ∧
    (∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
      (modelsSentence st.toGraph.induced φ ↔ modelsSentence st'.toGraph.induced φ)) ∧
    st'.verts.length < st.verts.length := by
  classical
  intro st'
  have hN := hv.isNormalized
  have hR := hN.isRanked
  let ℓ := st.bags.length
  let Δ := 3 * r * d_true
  let L := hatL r q d_true
  have hΔ_pos : 1 ≤ Δ := Nat.mul_pos (by omega) (by omega)
  have hΔL : Δ ≤ L :=
    Nat.le_mul_of_pos_right Δ (by have : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2; omega)
  have hL_pos : 1 ≤ L := le_trans hΔ_pos hΔL
  let k := Tlist.length
  let T : Fin k → {u // u ∈ st.toGraph.vertices} :=
    fun i ↦ ⟨Tlist[i.val], hT_sub _ (List.getElem_mem i.isLt)⟩
  have hpq_iso : IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
      (p₀ - L) (p₀ + L) (q₀ - L) (q₀ + L) :=
    (isBlockIsoBool_eq_true_iff hv hT_sub _ _ _ _).mp hpq_iso_b
  set gs := greedyIsoStarts r st Tlist a₄ Δ L p₀ q₀
  let span := q₀ - p₀ + 2 * L
  let gap := 4 * span + 6 * L + 6 * Δ
  let gpred (ac : List ℕ) (s : ℕ) : Bool :=
    decide (p₀ - L + gap < s) && decide (s + span + 4 * L + 4 * Δ ≤ a₄) &&
    (ac.all fun prev ↦ decide (prev + gap < s)) &&
    isBlockIsoBool r st Tlist (p₀ - L) (q₀ + L) s (s + span)
  have hgs_spec : (∀ s ∈ gs, p₀ - L + gap < s ∧ s + span + 4 * L + 4 * Δ ≤ a₄ ∧
        IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
          (p₀ - L) (q₀ + L) s (s + span)) ∧
      gs.Pairwise (fun s₁ s₂ ↦ s₁ + gap < s₂) := by
    have hinv : ∀ l : List ℕ,
        let acc := l.foldl (fun ac s ↦ if gpred ac s then ac ++ [s] else ac) []
        (∀ s ∈ acc, p₀ - L + gap < s ∧ s + span + 4 * L + 4 * Δ ≤ a₄ ∧
          IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
            (p₀ - L) (q₀ + L) s (s + span)) ∧
        acc.Pairwise (fun s₁ s₂ ↦ s₁ + gap < s₂) := by
      intro l; induction l using List.reverseRecOn with
      | nil => exact ⟨by simp, .nil⟩
      | append_singleton ls s ihl =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set prevAcc := ls.foldl (fun ac x ↦ if gpred ac x then ac ++ [x] else ac) []
        split_ifs with hc
        · dsimp only [gpred] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
          obtain ⟨c1, c2, c3, c4⟩ := hc
          exact ⟨fun x hx ↦ (List.mem_append.mp hx).elim (ihl.1 x) fun h ↦
              (List.mem_singleton.mp h) ▸
                ⟨c1, c2, (isBlockIsoBool_eq_true_iff hv hT_sub _ _ _ _).mp c4⟩,
            List.pairwise_append.mpr ⟨ihl.2, List.pairwise_singleton _ _,
              fun a ha b hb ↦ (List.mem_singleton.mp hb) ▸ c3 a ha⟩⟩
        · exact ihl
    exact hinv (List.range ℓ)
  have hp₀_lt : p₀ < ℓ := by omega
  have hq₀_lt : q₀ < ℓ := by omega
  let fp₀ : Fin ℓ := ⟨p₀, hp₀_lt⟩
  let fq₀ : Fin ℓ := ⟨q₀, hq₀_lt⟩
  let C₀ := rewireRingSet T st.bagSet fp₀ fq₀
  let U : Set {u // u ∈ st.toGraph.vertices} := C₀ᶜ
  let G₁ := rewireGraph st.toGraph.induced T st.bagSet (st.rankFin r hr) fp₀ fq₀
  let G₂ : _root_.SimpleGraph U := G₁.induce U
  -- Name the 4 fields of `execSplice` without ever unfolding `st'` inside dependent types!
  let isMidB (u : ℕ) : Bool :=
    !Tlist.elem u && !(st.bags.getD p₀ []).elem u && !(st.bags.getD q₀ []).elem u &&
    (List.range (q₀ - p₀ - 1)).any fun d ↦ (st.bags.getD (p₀ + 1 + d) []).elem u
  let isRightB (u : ℕ) : Bool :=
    !Tlist.elem u && !(st.bags.getD q₀ []).elem u &&
    (List.range (ℓ - q₀ - 1)).any fun d ↦ (st.bags.getD (q₀ + 1 + d) []).elem u
  let isRingB (u : ℕ) : Bool := isMidB u || ((st.bags.getD q₀ []).elem u && !Tlist.elem u)
  let addRB (u w : ℕ) : Bool :=
    isRightB u && (st.bags.getD p₀ []).elem w &&
    (st.bags.getD q₀ []).any fun z ↦
      !Tlist.elem z && (st.rankOf z == st.rankOf w) && st.toGraph.adjBool u z
  let adj'B (u w : ℕ) : Bool :=
    decide (u ≠ w) && (st.toGraph.adjBool u w || addRB u w || addRB w u)
  let πB (w : ℕ) : ℕ :=
    if (st.bags.getD q₀ []).elem w && !Tlist.elem w then
      execBlockMap st (q₀ - L) (q₀ + L) (p₀ - L) w
    else w
  have hst'_verts : st'.verts = st.verts.filter fun u ↦ !isRingB u := rfl
  have hst'_edges : st'.edges = st'.verts.flatMap fun u ↦
      (st'.verts.filter fun w ↦ adj'B u w).map fun w ↦ (u, w) := rfl
  have hst'_bags : st'.bags =
      ((st.bags.take (p₀ + 1)).map fun B ↦ st'.verts.filter fun x ↦ B.elem x) ++
      ((st.bags.drop (q₀ + 1)).map fun B ↦ st'.verts.filter fun x ↦ B.any fun w ↦ πB w == x) := rfl
  have hT_mem (x : {u // u ∈ st.toGraph.vertices}) : x ∈ terminalSet T ↔ x.val ∈ Tlist := by
    simp only [mem_terminalSet_iff, T, Subtype.ext_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.isLt,
      fun hm ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem hm; ⟨⟨i, hi⟩, heq⟩⟩
  have hmid_iff (x : {u // u ∈ st.toGraph.vertices}) :
      isMidB x.val = true ↔ x ∈ rewireMidSet T st.bagSet fp₀ fq₀ := by
    dsimp only [isMidB]
    simp only [Bool.and_eq_true, Bool.not_eq_true', elem_eq_false_iff,
      getD_elem_eq_false_iff hp₀_lt, getD_elem_eq_false_iff hq₀_lt,
      List.any_eq_true, List.mem_range, mem_rewireMidSet_iff,
      mem_nonterminalSet_iff, hT_mem, Set.mem_union, not_or, RankedState.mem_bagSet_iff]
    constructor
    · rintro ⟨⟨⟨hnT, hnp⟩, hnq⟩, d, hd, hxd⟩
      have hd_lt : p₀ + 1 + d < ℓ := by omega
      exact ⟨hnT, ⟨hnp, hnq⟩, ⟨p₀ + 1 + d, hd_lt⟩, Fin.lt_def.mpr (by dsimp [fp₀]; omega),
        Fin.lt_def.mpr (by dsimp [fq₀]; omega), (getD_elem_eq_true_iff hd_lt).mp hxd⟩
    · rintro ⟨hnT, ⟨hnp, hnq⟩, j, h1, h2, hxj⟩
      have hj1 : p₀ < j.val := h1
      have hj2 : j.val < q₀ := h2
      have hjeq : p₀ + 1 + (j.val - (p₀ + 1)) = j.val := by omega
      refine ⟨⟨⟨hnT, hnp⟩, hnq⟩, j.val - (p₀ + 1), by omega, ?_⟩
      rw [hjeq, getD_elem_eq_true_iff j.isLt]
      exact hxj
  have hqring_iff (x : {u // u ∈ st.toGraph.vertices}) :
      ((st.bags.getD q₀ []).elem x.val && !Tlist.elem x.val) = true ↔
        x ∈ st.bagSet fq₀ \ terminalSet T := by
    simp only [Bool.and_eq_true, getD_elem_eq_true_iff hq₀_lt, Bool.not_eq_true',
      elem_eq_false_iff, Set.mem_sdiff, hT_mem, RankedState.mem_bagSet_iff]
    rfl
  have hmem_verts' (x : {u // u ∈ st.toGraph.vertices}) :
      x.val ∈ st'.verts ↔ x ∈ U := by
    rw [hst'_verts, List.mem_filter]
    dsimp only [isRingB]
    rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff,
      ne_eq, ne_eq, hmid_iff x, hqring_iff x]
    have hU_eq : U = (rewireMidSet T st.bagSet fp₀ fq₀ ∪ (st.bagSet fq₀ \ terminalSet T))ᶜ :=
      congrArg compl (rewireRingSet_eq T st.bagSet fp₀ fq₀)
    rw [hU_eq]
    simp only [show x.val ∈ st.verts from x.2, true_and, Set.mem_compl_iff, Set.mem_union, not_or]
  let toU (y : {u // u ∈ st'.toGraph.vertices}) : U :=
    let hyV : y.val ∈ st.verts := by
      have hm : y.val ∈ st'.verts := y.2
      rw [hst'_verts] at hm
      exact List.filter_sublist.subset hm
    ⟨⟨y.val, hyV⟩, (hmem_verts' ⟨y.val, hyV⟩).mp y.2⟩
  let fromU (x : U) : {u // u ∈ st'.toGraph.vertices} :=
    ⟨x.1.val, (hmem_verts' x.1).mpr x.2⟩
  have hadj_st' (a b : {u // u ∈ st'.toGraph.vertices}) :
      st'.toGraph.induced.Adj a b ↔ G₂.Adj (toU a) (toU b) := by
    have hright_iff (x : U) :
        isRightB x.1.val = true ↔ x.1 ∈ rewireRightSet T st.bagSet fq₀ := by
      dsimp only [isRightB]
      simp only [Bool.and_eq_true, Bool.not_eq_true', elem_eq_false_iff,
        getD_elem_eq_false_iff hq₀_lt, List.any_eq_true, List.mem_range,
        mem_rewireRightSet_iff, mem_nonterminalSet_iff, hT_mem, RankedState.mem_bagSet_iff]
      constructor
      · rintro ⟨⟨hnT, hnq⟩, d, hd, hxd⟩
        have hd_lt : q₀ + 1 + d < ℓ := by omega
        exact ⟨hnT, hnq, ⟨q₀ + 1 + d, hd_lt⟩, Fin.lt_def.mpr (by dsimp [fq₀]; omega),
          (getD_elem_eq_true_iff hd_lt).mp hxd⟩
      · rintro ⟨hnT, hnq, j, h1, hxj⟩
        have hj1 : q₀ < j.val := h1
        have hjeq : q₀ + 1 + (j.val - (q₀ + 1)) = j.val := by omega
        refine ⟨⟨hnT, hnq⟩, j.val - (q₀ + 1), by omega, ?_⟩
        rw [hjeq, getD_elem_eq_true_iff j.isLt]
        exact hxj
    have haddR_iff (x y : U) :
        addRB x.1.val y.1.val = true ↔
          rewireAddDir st.toGraph.induced T st.bagSet (st.rankFin r hr) fp₀ fq₀ x.1 y.1 := by
      have hnM : x.1 ∉ rewireMidSet T st.bagSet fp₀ fq₀ := fun hm ↦ by
        have hC : x.1 ∈ C₀ := by
          change x.1 ∈ rewireRingSet _ _ _ _; rw [rewireRingSet_eq]; exact Or.inl hm
        exact x.2 hC
      dsimp only [addRB]
      rw [Bool.and_eq_true, Bool.and_eq_true, hright_iff x, getD_elem_eq_true_iff hp₀_lt]
      simp only [rewireAddDir_iff, hnM, false_and, false_or, List.any_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', elem_eq_false_iff, beq_iff_eq, Graph.adjBool_eq_true_iff,
        RankedState.mem_bagSet_iff]
      constructor
      · rintro ⟨⟨hR_x, hy_p⟩, z, hzq, ⟨⟨hzT, hzr⟩, hxz⟩⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq₀_lt, Option.getD_some] at hzq
        have hzV : z ∈ st.verts := (hv.bags_sub _ (List.getElem_mem hq₀_lt)).subset hzq
        exact ⟨hR_x, hy_p, ⟨z, hzV⟩, ⟨hzq, fun h ↦ hzT ((hT_mem ⟨z, hzV⟩).mp h)⟩,
          Fin.ext ((hv.rankFin_val ⟨z, hzV⟩).trans (hzr.trans (hv.rankFin_val y.1).symm)), hxz⟩
      · rintro ⟨hR_x, hy_p, z, ⟨hzq, hzT⟩, hzr, hxz⟩
        refine ⟨⟨hR_x, hy_p⟩, z.val, ?_, ⟨⟨fun h ↦ hzT ((hT_mem z).mpr h),
          (hv.rankFin_val z).symm.trans ((congrArg Fin.val hzr).trans (hv.rankFin_val y.1))⟩,
          hxz⟩⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq₀_lt, Option.getD_some]
    have hnd (x y : U) : ¬ rewireDelDir st.toGraph.induced T st.bagSet fp₀ fq₀ x.1 y.1 := by
      rintro (⟨hm, _⟩ | ⟨_, hq, _⟩)
      · exact x.2 (by change x.1 ∈ rewireRingSet _ _ _ _; rw [rewireRingSet_eq]; exact Or.inl hm)
      · exact y.2 (by change y.1 ∈ rewireRingSet _ _ _ _; rw [rewireRingSet_eq]; exact Or.inr hq)
    have hsym_adj (x y : U) :
        (x.1.val ≠ y.1.val ∧ (st.toGraph.toSimpleGraph.Adj x.1.val y.1.val ∨
          rewireAddDir st.toGraph.induced T st.bagSet (st.rankFin r hr) fp₀ fq₀ x.1 y.1 ∨
          rewireAddDir st.toGraph.induced T st.bagSet (st.rankFin r hr) fp₀ fq₀ y.1 x.1)) ↔
        G₂.Adj x y := by
      simp only [G₂, G₁, _root_.SimpleGraph.induce_adj, rewireGraph_adj, Graph.induced_adj,
        hnd x y, hnd y x, not_false_eq_true, and_true, ne_eq, Subtype.ext_iff]
    have hadj'_iff (x y : {u // u ∈ st'.toGraph.vertices}) :
        adj'B x.val y.val = true ↔ G₂.Adj (toU x) (toU y) := by
      dsimp only [adj'B]
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.or_eq_true,
        Graph.adjBool_eq_true_iff, haddR_iff (toU x) (toU y), haddR_iff (toU y) (toU x), or_assoc]
      exact hsym_adj (toU x) (toU y)
    have hmem_e (x y : {u // u ∈ st'.toGraph.vertices}) :
        (x.val, y.val) ∈ st'.edges ↔ G₂.Adj (toU x) (toU y) := by
      rw [hst'_edges]
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨_, _, _, ⟨_, h⟩, rfl, rfl⟩
        exact (hadj'_iff x y).mp h
      · exact fun hg ↦ ⟨x.val, x.2, y.val, ⟨y.2, (hadj'_iff x y).mpr hg⟩, rfl, rfl⟩
    change st'.toGraph.toSimpleGraph.Adj a.val b.val ↔ G₂.Adj (toU a) (toU b)
    rw [Graph.toSimpleGraph_adj]
    change (a.val ≠ b.val ∧ ((a.val, b.val) ∈ st'.edges ∨ (b.val, a.val) ∈ st'.edges)) ↔ _
    rw [hmem_e a b, hmem_e b a]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.symm,
      fun h ↦ ⟨fun heq ↦ h.ne (Subtype.ext (Subtype.ext heq)), Or.inl h⟩⟩
  let isoG₂ : st'.toGraph.induced ≃g G₂ :=
    { toFun := toU, invFun := fromU, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ (hadj_st' a b).symm }
  let X₂ : Fin (ℓ - (q₀ - p₀)) → Set U := fun b ↦
    if hb : b.val ≤ p₀ then {x : U | x.val ∈ st.bagSet ⟨b.val, by omega⟩}
    else {x : U | ∃ w ∈ st.bagSet ⟨b.val + (q₀ - p₀), by omega⟩,
      w ∈ st.bagSet fq₀ \ terminalSet T ∧
        canonicalBlockMap st.bagSet (st.rankFin r hr) hpq_iso.choose.symm w = x.val ∨
      w ∉ st.bagSet fq₀ \ terminalSet T ∧ w = x.val}
  obtain ⟨hU_lt, hN₂, hX₂_suffix, hU_suffix⟩ :=
    isNormalizedPathDecomp_splice hN ha₄_lt hT_sec hΔ_sec hΔ_pos hΔL
      (p₀ := p₀) (q₀ := q₀) (by omega) hpq_gap (by omega) hpq_iso
  have hbags'_len : st'.bags.length = ℓ - (q₀ - p₀) := by
    rw [hst'_bags]
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
    change min (p₀ + 1) ℓ + (ℓ - (q₀ + 1)) = ℓ - (q₀ - p₀); omega
  have hro' (u : ℕ) (hu : u ∈ st'.verts) : st'.rankOf u = st.rankOf u := by
    have heq : st' = ⟨st'.verts, st'.edges, st'.bags,
        st.ranks.filter fun vr ↦ st'.verts.elem vr.1⟩ := rfl
    rw [heq]; exact st.rankOf_filter_verts hu
  have hrank_toU (y : {u // u ∈ st'.toGraph.vertices}) :
      st'.rankFin r hr y = st.rankFin r hr (toU y).1 :=
    Fin.ext (by simp [RankedState.val_rankFin, hro' y.val y.2, toU])
  have hg_map_eq (w : {u // u ∈ st.toGraph.vertices})
      (_ : w ∈ st.bagSet fq₀ \ terminalSet T) :
      execBlockMap st (q₀ - L) (q₀ + L) (p₀ - L) w.val =
        (canonicalBlockMap st.bagSet (st.rankFin r hr) hpq_iso.choose.symm w).val :=
    execBlockMap_eq_canonicalBlockMap hv hpq_iso.choose.symm w
  have hbag_eq_X₂ (b : Fin st'.bags.length) (y : {u // u ∈ st'.toGraph.vertices}) :
      y ∈ st'.bagSet b ↔
        if hb : b.val ≤ p₀ then (toU y).1 ∈ st.bagSet ⟨b.val, by omega⟩
        else ∃ w : {u // u ∈ st.toGraph.vertices},
          w ∈ st.bagSet ⟨b.val + (q₀ - p₀), by omega⟩ ∧
          (w ∈ st.bagSet fq₀ \ terminalSet T ∧
            canonicalBlockMap st.bagSet (st.rankFin r hr) hpq_iso.choose.symm w = (toU y).1 ∨
           w ∉ st.bagSet fq₀ \ terminalSet T ∧ w = (toU y).1) := by
    have hb_lt : b.val < ℓ - (q₀ - p₀) := hbags'_len ▸ b.isLt
    let leftBags := (st.bags.take (p₀ + 1)).map fun B ↦ st'.verts.filter fun x ↦ B.elem x
    let rightBags := (st.bags.drop (q₀ + 1)).map
      fun B ↦ st'.verts.filter fun x ↦ B.any fun w ↦ πB w == x
    have hleft_len : leftBags.length = p₀ + 1 := by
      dsimp only [leftBags]; rw [List.length_map, List.length_take]; change min (p₀ + 1) ℓ =
        _; omega
    have hget_bag : st'.bags[b.val] = (leftBags ++ rightBags)[b.val]'(by
        rw [← hst'_bags]; exact b.isLt) := by
      congr 1
    change y.val ∈ st'.bags[b.val] ↔ _
    rw [hget_bag]
    by_cases hb : b.val ≤ p₀
    · rw [dite_eq_left hb, List.getElem_append_left (by rw [hleft_len]; omega)]
      dsimp only [leftBags]
      rw [List.getElem_map, List.getElem_take, List.mem_filter, elem_eq_mem]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.2, h⟩⟩
    · rw [dite_eq_right hb, List.getElem_append_right (by rw [hleft_len]; omega)]
      dsimp only [rightBags]
      rw [List.getElem_map, List.getElem_drop, List.mem_filter]
      have hidx_eq : q₀ + 1 + (b.val - leftBags.length) = b.val + (q₀ - p₀) := by
        rw [hleft_len]; omega
      simp only [show y.val ∈ st'.verts from y.2, true_and, List.any_eq_true, beq_iff_eq, hidx_eq]
      constructor
      · rintro ⟨w, hwb, hπ⟩
        have hwV := (hv.bags_sub _ (List.getElem_mem (show b.val + (q₀ - p₀) < ℓ by omega))).subset
          hwb
        refine ⟨⟨w, hwV⟩, hwb, ?_⟩
        dsimp only [πB] at hπ
        by_cases hwq : (⟨w, hwV⟩ : {u // u ∈ st.toGraph.vertices}) ∈
            st.bagSet fq₀ \ terminalSet T
        · rw [ite_eq_left ((hqring_iff ⟨w, hwV⟩).mpr hwq), hg_map_eq ⟨w, hwV⟩ hwq] at hπ
          exact Or.inl ⟨hwq, Subtype.ext hπ⟩
        · rw [ite_eq_right (mt (hqring_iff ⟨w, hwV⟩).mp hwq)] at hπ
          exact Or.inr ⟨hwq, Subtype.ext hπ⟩
      · rintro ⟨w, hwb, ⟨hwq, hπ⟩ | ⟨hwq, hπ⟩⟩
        · refine ⟨w.val, hwb, ?_⟩
          dsimp only [πB]
          rw [ite_eq_left ((hqring_iff w).mpr hwq), hg_map_eq w hwq]
          exact congrArg Subtype.val hπ
        · refine ⟨w.val, hwb, ?_⟩
          dsimp only [πB]
          rw [ite_eq_right (mt (hqring_iff w).mp hwq)]
          exact congrArg Subtype.val hπ
  have hv'_nd : st'.verts.Nodup := by
    rw [hst'_verts]; exact hv.verts_nodup.filter _
  have hv'_lt : st'.verts.length < st.verts.length := by
    have hc1 := card_finset_subtype_eq_length hv.verts_nodup
    have hc2 := card_finset_subtype_eq_length hv'_nd
    have hU_eq : U.ncard = (Set.univ : Set {u // u ∈ st'.verts}).ncard := by
      rw [← Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      exact Fintype.card_congr isoG₂.toEquiv.symm
    change U.ncard < (Set.univ : Set {u // u ∈ st.verts}).ncard at hU_lt
    omega
  -- FO preservation via `models_spliced_tail_multiRewire_iff`!
  have hFO_eq : ∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
      (modelsSentence st.toGraph.induced φ ↔ modelsSentence G₂ φ) := by
    let mFam := 2 ^ q + 1
    let sFam (c : Fin mFam) : ℕ :=
      if hc : c.val = 0 then p₀ - L else gs[c.val - 1]'(by have := c.isLt; dsimp [mFam] at *; omega)
    have hsFam_sep {c₁ c₂ : Fin mFam} (hc : c₁ < c₂) : sFam c₁ + gap < sFam c₂ := by
      have hc_val : c₁.val < c₂.val := hc
      have h2_lt : c₂.val < 2 ^ q + 1 := c₂.isLt
      by_cases h1 : c₁.val = 0
      · have h2 : c₂.val ≠ 0 := by omega
        simp only [sFam, dite_eq_left h1, dite_eq_right h2]
        exact (hgs_spec.1 _ (List.getElem_mem _)).1
      · have h2 : c₂.val ≠ 0 := by omega
        simp only [sFam, dite_eq_right h1, dite_eq_right h2]
        exact List.pairwise_iff_getElem.mp hgs_spec.2 (c₁.val - 1) (c₂.val - 1)
          (by omega) (by omega) (by omega)
    have hsFam_lo (c : Fin mFam) : a₃ + 3 * L + 4 * Δ ≤ sFam c := by
      have hc_lt : c.val < 2 ^ q + 1 := c.isLt
      by_cases h0 : c.val = 0
      · simp only [sFam, dite_eq_left h0]; omega
      · have := (hgs_spec.1 gs[c.val - 1] (List.getElem_mem (by omega))).1
        simp only [sFam, dite_eq_right h0]; omega
    have hsFam_hi (c : Fin mFam) : sFam c + span + 3 * L + 4 * Δ ≤ a₄ := by
      have hc_lt : c.val < 2 ^ q + 1 := c.isLt
      by_cases h0 : c.val = 0
      · simp only [sFam, dite_eq_left h0]; dsimp only [span]; omega
      · have := (hgs_spec.1 gs[c.val - 1] (List.getElem_mem (by omega))).2.1
        simp only [sFam, dite_eq_right h0]; omega
    have hsFam_iso (c₁ c₂ : Fin mFam) :
        ApproxBlockL st.toGraph.induced T st.bagSet (st.rankFin r hr) span (sFam c₁) (sFam c₂) := by
      have h0 (c : Fin mFam) :
          ApproxBlockL st.toGraph.induced T st.bagSet (st.rankFin r hr) span
            (sFam 0) (sFam c) := by
        have hc_lt : c.val < 2 ^ q + 1 := c.isLt
        by_cases hc0 : c.val = 0
        · have : c = 0 := Fin.ext hc0; subst this
          exact IsBlockIsomorphic.refl hR (by omega)
            (by have := hsFam_hi 0; dsimp only [span] at *; omega)
        · change IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
            (p₀ - L) (p₀ - L + span) (sFam c) (sFam c + span)
          simp only [sFam, dite_eq_right hc0]
          have hi := (hgs_spec.1 gs[c.val - 1] (List.getElem_mem (by omega))).2.2
          have hps : p₀ - L + span = q₀ + L := by dsimp [span]; omega
          rwa [hps]
      exact ((h0 c₁).symm hR).trans hR (h0 c₂)
    let j₁ := L
    let j₂ := q₀ - p₀ + L
    have hpair_iso (c : Fin mFam) :
        IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
          (sFam c + j₁ - L) (sFam c + j₁ + L) (sFam c + j₂ - L) (sFam c + j₂ + L) := by
      have h0c := hsFam_iso 0 c
      have hs0_eq : sFam 0 = p₀ - L := rfl
      have hsub1 : IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
          (p₀ - L) (p₀ + L) (sFam c + j₁ - L) (sFam c + j₁ + L) := by
        have h := h0c.subblock hR (a := 0) (b := 2 * L) (by omega) (by dsimp only [span]; omega)
        rw [hs0_eq] at h
        have e1 : p₀ - L + 0 = p₀ - L := by omega
        have e2 : p₀ - L + 2 * L = p₀ + L := by omega
        have e3 : sFam c + 0 = sFam c + j₁ - L := by dsimp only [j₁]; omega
        have e4 : sFam c + 2 * L = sFam c + j₁ + L := by dsimp only [j₁]; omega
        rwa [e1, e2, e3, e4] at h
      have hsub2 : IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
          (q₀ - L) (q₀ + L) (sFam c + j₂ - L) (sFam c + j₂ + L) := by
        have h := h0c.subblock hR (a := q₀ - p₀) (b := q₀ - p₀ + 2 * L)
          (by omega) (by dsimp only [span]; omega)
        rw [hs0_eq] at h
        have e1 : p₀ - L + (q₀ - p₀) = q₀ - L := by omega
        have e2 : p₀ - L + (q₀ - p₀ + 2 * L) = q₀ + L := by omega
        have e3 : sFam c + (q₀ - p₀) = sFam c + j₂ - L := by dsimp only [j₂]; omega
        have e4 : sFam c + (q₀ - p₀ + 2 * L) = sFam c + j₂ + L := by dsimp only [j₂]; omega
        rwa [e1, e2, e3, e4] at h
      exact (hsub1.symm hR).trans hR (hpq_iso.trans hR hsub2)
    have hfp_lt (c : Fin mFam) : sFam c + j₁ < ℓ := by
      have := hsFam_hi c; dsimp only [j₁, span] at *; omega
    have hfq_lt (c : Fin mFam) : sFam c + j₂ < ℓ := by
      have := hsFam_hi c; dsimp only [j₂, span] at *; omega
    let fp (c : Fin mFam) : Fin ℓ := ⟨sFam c + j₁, hfp_lt c⟩
    let fq (c : Fin mFam) : Fin ℓ := ⟨sFam c + j₂, hfq_lt c⟩
    have hfp0 : fp 0 = fp₀ := Fin.ext (by change p₀ - L + L = p₀; omega)
    have hfq0 : fq 0 = fq₀ := Fin.ext (by change p₀ - L + (q₀ - p₀ + L) = q₀; omega)
    let pairs : List (Fin ℓ × Fin ℓ) := List.ofFn fun c : Fin mFam ↦ (fp c, fq c)
    obtain ⟨hG_to_H, _, hH_win⟩ :=
      models_multiRewireGraph_section_iff hR ha₄_lt hΔ_sec pairs
        (fun pq hpq ↦ by
          obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hpq
          have hlo := hsFam_lo c; have hhi := hsFam_hi c
          exact ⟨Or.inr (by change a₃ + 3 * L + 4 * Δ ≤ sFam c + j₁; dsimp only [j₁]; omega),
            Or.inr (by change sFam c + j₂ + 3 * L + 4 * Δ ≤ a₄; dsimp only [j₂, span] at *; omega),
            by change a₃ + L ≤ sFam c + j₁; omega,
            by change sFam c + j₁ + 6 * L < sFam c + j₂; dsimp only [j₁, j₂]; omega,
            by change sFam c + j₂ + L ≤ a₄; dsimp only [j₂, span] at *; omega,
            hpair_iso c⟩)
        (List.pairwise_ofFn.mpr fun c₁ c₂ hc ↦ by
          have := hsFam_sep hc
          change sFam c₁ + j₂ + 6 * L + 6 * Δ < sFam c₂ + j₁
          dsimp only [j₁, j₂, gap, span] at *; omega)
    set H := multiRewireGraph st.toGraph.induced T st.bagSet (st.rankFin r hr) pairs
    let C (c : Fin mFam) := rewireRingSet T st.bagSet (fp c) (fq c)
    have hC0 : C 0 = C₀ := by simp [C, hfp0, hfq0, C₀]
    have hC_win (c : Fin mFam) : ∀ x y, x ∈ C c →
        (H.Adj x y ↔
          (rewireGraph st.toGraph.induced T st.bagSet (st.rankFin r hr) (fp c)
            (fq c)).Adj x y) := by
      intro x y hx
      obtain ⟨j, hxj, hj1, hj2⟩ : ∃ j : Fin ℓ, x ∈ st.bagSet j ∧
          sFam c + j₁ < j.val ∧ j.val ≤ sFam c + j₂ := by
        have hx' : x ∈ rewireMidSet T st.bagSet (fp c) (fq c) ∪
            (st.bagSet (fq c) \ terminalSet T) := by
          change x ∈ rewireRingSet T st.bagSet (fp c) (fq c) at hx
          rwa [rewireRingSet_eq] at hx
        rcases hx' with ⟨_, _, j, h1, h2, hxj⟩ | ⟨hxq, _⟩
        · exact ⟨j, hxj, h1, le_of_lt h2⟩
        · exact ⟨fq c, hxq, by dsimp only [fq, j₁, j₂]; omega, le_rfl⟩
      refine hH_win (fp c, fq c) (List.mem_ofFn.mpr ⟨c, rfl⟩) x y ⟨j, hxj, fun pq' hpq' hne ↦ ?_⟩
      obtain ⟨c', rfl⟩ := List.mem_ofFn.mp hpq'
      rcases lt_or_gt_of_ne (fun h : c' = c ↦ hne (by rw [h])) with hlt | hgt
      · have := hsFam_sep hlt; exact Or.inr (by dsimp only [fq, j₁, j₂, gap, span] at *; omega)
      · have := hsFam_sep hgt; exact Or.inl (by dsimp only [fp, j₁, j₂, gap, span] at *; omega)
    have hC_id : Pairwise fun c₁ c₂ : Fin mFam ↦ AreIdenticalSets H T (C c₁) (C c₂) := by
      have hlt_id {c₁ c₂ : Fin mFam} (hc : c₁ < c₂) : AreIdenticalSets H T (C c₁) (C c₂) :=
        areIdenticalSets_of_rewired_rings hR ha₄_lt hΔ_sec (by dsimp only [span]; omega)
          (by have := hsFam_lo c₁; omega)
          (by have := hsFam_sep hc; dsimp only [gap] at *; omega)
          (by have := hsFam_hi c₂; omega)
          (hsFam_iso c₁ c₂) (by dsimp only [j₁, j₂]; omega) (by dsimp only [j₁, j₂]; omega)
          (by dsimp only [j₂, span]; omega) (hC_win c₁) (hC_win c₂)
      exact fun c₁ c₂ hne ↦ (lt_or_gt_of_ne hne).elim hlt_id fun h ↦ (hlt_id h).symm
    have hT_in_U (i : Fin k) : T i ∈ U := fun hC ↦ hC.2 ⟨i, rfl⟩
    let T₂ (i : Fin k) : U := ⟨T i, hT_in_U i⟩
    let tailC (t : Fin (2 ^ q)) : Fin mFam := ⟨t.val + 1, by dsimp only [mFam]; omega⟩
    let tail : List (Fin ℓ × Fin ℓ) :=
      List.ofFn fun t : Fin (2 ^ q) ↦ (fp (tailC t), fq (tailC t))
    have hsp : pairs = (fp₀, fq₀) :: tail := by
      rw [← hfp0, ← hfq0]
      exact List.ofFn_succ (f := fun c : Fin (2 ^ q + 1) ↦ (fp c, fq c))
    have hrnt₀ : RankPreservesNonterminal T st.bagSet (st.rankFin r hr) fp₀ fq₀ := by
      convert hpq_iso.rankPreservesNonterminal hR (d := L) (by omega) using 1 <;>
        (ext; dsimp only [fp₀, fq₀]; omega)
    have htail_ok' : ∀ pq ∈ tail,
        fq₀.val + 6 * L + 8 * Δ ≤ pq.1.val ∧
        pq.1.val + 6 * L < pq.2.val ∧
        pq.2.val + 3 * L + 4 * Δ ≤ a₄ ∧
        IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr)
          (pq.1.val - L) (pq.1.val + L) (pq.2.val - L) (pq.2.val + L) := by
      intro pq hpq
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hpq
      have h0t := hsFam_sep (show (0 : Fin mFam) < tailC t from
        Fin.lt_def.mpr (by dsimp only [tailC]; exact Nat.succ_pos _))
      have hhit := hsFam_hi (tailC t)
      have hs0 : sFam 0 = p₀ - L := rfl
      exact ⟨by dsimp only [fp, fq₀, j₁, gap, span] at *; omega,
        by dsimp only [fp, fq, j₁, j₂] at *; omega,
        by dsimp only [fq, j₂, span] at *; omega,
        hpair_iso (tailC t)⟩
    have htail_sep' : tail.Pairwise fun pq₁ pq₂ ↦ pq₁.2.val + 6 * L + 6 * Δ < pq₂.1.val := by
      rw [List.pairwise_ofFn]
      intro t₁ t₂ ht
      have := hsFam_sep (show tailC t₁ < tailC t₂ from
        Fin.lt_def.mpr (by have : t₁.val < t₂.val := ht; dsimp only [tailC]; omega))
      dsimp only [fp, fq, j₁, j₂, gap, span] at *; omega
    intro φ hφ
    let ψ := liftSentence k φ
    have hψ : quantifierRank ψ ≤ q := by simpa [ψ] using hφ
    have hdel := models_induce_compl_iff_of_pairwise_identical H (q := 2 ^ q)
      Nat.one_le_two_pow T C hC_id (hψ.trans Nat.lt_two_pow_self.le)
    have hp₀_lo' : a₃ + 3 * L + 4 * Δ ≤ fp₀.val := by dsimp only [fp₀]; omega
    have hpq₀' : fp₀.val + 6 * L < fq₀.val := by dsimp only [fp₀, fq₀]; omega
    have hq₀_hi' : fq₀.val + 3 * L + 4 * Δ ≤ a₄ := by dsimp only [fq₀]; omega
    have htail_eq := models_spliced_tail_multiRewire_iff hR ha₄_lt
      (fun j hj1 hj2 u hu ↦ ((hT_sec j hj1 hj2 u).mp hu).1) hΔ_sec hΔ_pos hΔL
      hp₀_lo' hpq₀' hq₀_hi' hrnt₀ hT_in_U hN₂.isRanked hX₂_suffix hU_suffix
      tail htail_ok' htail_sep' hψ
    rw [← models_liftSentence_iff st.toGraph.induced T φ, hG_to_H hψ, hdel]
    have h1_lt : 1 < mFam := by
      have := @Nat.one_le_two_pow q
      dsimp only [mFam]; omega
    have hne01 : (0 : Fin mFam) ≠ ⟨1, h1_lt⟩ :=
      fun h ↦ by injection h with h'; exact Nat.zero_ne_one h'
    have hC0c : (C 0)ᶜ = U := congrArg compl hC0
    let isoC0 : H.induce (C 0)ᶜ ≃g H.induce U :=
      { toFun := fun x ↦ ⟨x.val, hC0c ▸ x.2⟩
        invFun := fun y ↦ ⟨y.val, hC0c.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hdel2 : models (H.induce (C 0)ᶜ)
        (fun i ↦ ⟨T i, fun hm ↦ Set.disjoint_left.mp
          (Disjoint.mono_left Set.subset_union_left
            (hC_id hne01).disjoint_terminalSet)
          hm (terminal_mem_terminalSet T i)⟩) ψ ↔
        models (H.induce U) T₂ ψ :=
      models_iff_of_isTerminalIso isoC0 (fun _ ↦ rfl) ψ
    rw [hdel2,
      show H.induce U =
        (multiRewireGraph st.toGraph.induced T st.bagSet (st.rankFin r hr)
          ((fp₀, fq₀) :: tail)).induce U by rw [← hsp],
      ← htail_eq, models_liftSentence_iff G₂ T₂ φ]
  -- Transport `hN₂` along `isoG₂`!
  have hN_st' : IsNormalizedPathDecomp st'.toGraph.induced st'.bagSet (st'.rankFin r hr) := by
    let fb (b : Fin st'.bags.length) : Fin (ℓ - (q₀ - p₀)) := ⟨b.val, hbags'_len ▸ b.isLt⟩
    let tb (b : Fin (ℓ - (q₀ - p₀))) : Fin st'.bags.length := ⟨b.val, hbags'_len.symm ▸ b.isLt⟩
    have hmem₂ (b : Fin st'.bags.length) (y : {u // u ∈ st'.toGraph.vertices}) :
        y ∈ st'.bagSet b ↔ isoG₂ y ∈ X₂ (fb b) := by
      rw [hbag_eq_X₂ b y]
      by_cases hb : b.val ≤ p₀ <;> simp [X₂, fb, hb, isoG₂]
    have hPD₂ := hN₂.isRanked.isPathDecomp
    refine ⟨⟨⟨hbags'_len ▸ hPD₂.one_le, ?_, fun y₁ y₂ ha ↦ ?_,
      fun a b c h1 h2 y ⟨ha, hc⟩ ↦ ?_⟩, fun b y₁ h1 y₂ h2 heq ↦ ?_⟩,
      fun y j hyj ↦ ?_, fun b hb_pos hsub ↦ ?_⟩
    · ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, hmem₂]
      obtain ⟨b, hb⟩ := hPD₂.exists_mem_of_vertex (isoG₂ y)
      exact ⟨tb b, hb⟩
    · obtain ⟨b, h1, h2⟩ := hPD₂.exists_bag_of_adj (isoG₂.map_adj_iff.mpr ha)
      exact ⟨tb b, (hmem₂ (tb b) y₁).mpr h1, (hmem₂ (tb b) y₂).mpr h2⟩
    · exact (hmem₂ b y).mpr (hPD₂.inter_subset_of_le (i := fb a) (j := fb b) (l := fb c)
        h1 h2 ⟨(hmem₂ a y).mp ha, (hmem₂ c y).mp hc⟩)
    · apply isoG₂.injective
      exact hN₂.isRanked.bag_injOn (fb b) ((hmem₂ b y₁).mp h1) ((hmem₂ b y₂).mp h2)
        ((hrank_toU y₁).symm.trans (heq.trans (hrank_toU y₂)))
    · rw [← Set.ncard_image_of_injective
        {w : {u // u ∈ st'.toGraph.vertices} |
          st'.rankFin r hr w = j ∧ ∃ b, y ∈ st'.bagSet b ∧ w ∈ st'.bagSet b} isoG₂.injective]
      refine (Set.ncard_le_ncard (fun z hz ↦ ?_)
        (Set.toFinite _)).trans (hN₂.ncard_higher_le (isoG₂ y) j ((hrank_toU y) ▸ hyj))
      obtain ⟨w, ⟨hρw, b, h1, h2⟩, rfl⟩ := hz
      exact ⟨(hrank_toU w).symm.trans hρw, fb b, (hmem₂ b y).mp h1, (hmem₂ b w).mp h2⟩
    · refine hN₂.not_subset_prev (fb b) hb_pos fun x hx ↦ ?_
      let b' : Fin st'.bags.length := ⟨b.val - 1, by omega⟩
      have hx' : isoG₂ (isoG₂.symm x) ∈ X₂ (fb b) := by
        rw [isoG₂.apply_symm_apply]; exact hx
      have hy := (hmem₂ b' (isoG₂.symm x)).mp (hsub ((hmem₂ b (isoG₂.symm x)).mpr hx'))
      rw [isoG₂.apply_symm_apply] at hy
      exact hy
  have hbags'_le : st'.bags.length ≤ st'.verts.length + 1 := by
    let PosBag := {b : Fin st'.bags.length // 0 < b.val}
    have hex (b : PosBag) : ∃ y, y ∈ st'.bagSet b.1 ∧ y ∉ st'.bagSet ⟨b.1.val - 1, by omega⟩ :=
      Set.not_subset.mp (hN_st'.not_subset_prev b.1 b.2)
    let wit (b : PosBag) : {u // u ∈ st'.verts} := (hex b).choose
    have hwit_inj : Function.Injective wit := fun b₁ b₂ heq ↦ Subtype.ext <| Fin.ext <| by
      by_contra hne
      have ⟨hm₁, hn₁⟩ := (hex b₁).choose_spec
      have ⟨hm₂, hn₂⟩ := (hex b₂).choose_spec
      change wit b₁ ∈ st'.bagSet b₁.1 at hm₁
      change wit b₂ ∈ st'.bagSet b₂.1 at hm₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [heq] at hm₁
        exact hn₂ (hN_st'.isRanked.isPathDecomp.inter_subset_of_le
          (i := b₁.1) (j := ⟨b₂.1.val - 1, by omega⟩) (l := b₂.1)
          (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
          ⟨hm₁, hm₂⟩)
      · rw [← heq] at hm₂
        exact hn₁ (hN_st'.isRanked.isPathDecomp.inter_subset_of_le
          (i := b₂.1) (j := ⟨b₁.1.val - 1, by omega⟩) (l := b₁.1)
          (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
          ⟨hm₂, hm₁⟩)
    have hcard_pos : Fintype.card PosBag = st'.bags.length - 1 := by
      have heq : Fintype.card PosBag =
          ((Finset.univ : Finset (Fin st'.bags.length)).filter fun b ↦ 0 < b.val).card :=
        Fintype.card_subtype _
      have herase : ((Finset.univ : Finset (Fin st'.bags.length)).filter fun b ↦ 0 < b.val) =
          Finset.univ.erase ⟨0, hN_st'.isRanked.isPathDecomp.one_le⟩ := by
        ext b; simp [Fin.ext_iff]; omega
      rw [heq, herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hle := Fintype.card_le_of_injective wit hwit_inj
    have hc2 := card_finset_subtype_eq_length hv'_nd
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hc2
    omega
  have hv'_sub : st'.verts <+ st.verts := by rw [hst'_verts]; exact List.filter_sublist
  have hranks'_sub : st'.ranks.map Prod.fst <+ V₀ := by
    change (st.ranks.filter fun vr ↦ st'.verts.elem vr.1).map Prod.fst <+ V₀
    exact (List.Sublist.map Prod.fst List.filter_sublist).trans hv.ranks_sub
  refine ⟨⟨hv'_sub.trans hv.verts_sub, hv'_nd, ?_, fun B hB ↦ ?_, hbags'_le,
    hranks'_sub, fun u hu ↦ hro' u hu ▸ hv.rank_lt u (hv'_sub.subset hu), hN_st'⟩,
    fun φ hφ ↦ (hFO_eq φ hφ).trans ?_, hv'_lt⟩
  · rw [hst'_edges]
    refine List.flatMap_congr fun u hu ↦ ?_
    congr 1; refine List.filter_congr fun w hw ↦ Bool.eq_iff_iff.mpr ?_
    have ha := hadj_st' ⟨u, hu⟩ ⟨w, hw⟩
    rw [Graph.adjBool_eq_true_iff]
    change adj'B u w = true ↔ st'.toGraph.induced.Adj ⟨u, hu⟩ ⟨w, hw⟩
    rw [ha]
    dsimp only [adj'B]
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.or_eq_true,
      Graph.adjBool_eq_true_iff]
    rw [← ha, Graph.induced_adj, Graph.toSimpleGraph_adj]
    change _ ↔ u ≠ w ∧ ((u, w) ∈ st'.edges ∨ (w, u) ∈ st'.edges)
    rw [hst'_edges]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨h.1, Or.inl ⟨u, hu, w, ⟨hw, ?_⟩, rfl, rfl⟩⟩
      dsimp only [adj'B]
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.or_eq_true,
        Graph.adjBool_eq_true_iff]
      exact h
    · rintro ⟨_, (⟨_, _, _, ⟨_, h⟩, rfl, rfl⟩ | ⟨_, _, _, ⟨_, h⟩, rfl, rfl⟩)⟩
      · dsimp only [adj'B] at h
        rwa [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.or_eq_true,
          Graph.adjBool_eq_true_iff] at h
      · dsimp only [adj'B] at h
        rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.or_eq_true,
          Graph.adjBool_eq_true_iff] at h
        refine ⟨h.1.symm, ?_⟩
        rcases h.2 with (hg | ha1) | ha2
        · exact Or.inl (Or.inl hg.symm)
        · exact Or.inr ha1
        · exact Or.inl (Or.inr ha2)
  · rw [hst'_bags] at hB
    simp only [List.mem_append, List.mem_map] at hB
    rcases hB with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.filter_sublist
  · rw [modelsSentence_iff_models, modelsSentence_iff_models]
    exact models_iff_of_isTerminalIso isoG₂.symm (fun i ↦ Fin.elim0 i) φ

/-- Soundness and progress of a single `reduceDegreeStep`: preserves `RankedState.Valid`, preserves
satisfaction of all FO sentences of quantifier rank at most `q`, and either strictly reduces
`st.verts.length` or guarantees that every vertex has `bagCount ≤ 3 * r * pathwidthDelta r q r`. -/
theorem reduceDegreeStep_spec {r : ℕ} (hr : 1 ≤ r) {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) (q : ℕ) :
    let st' := reduceDegreeStep r st q
    st'.Valid r hr V₀ ∧
    (∀ φ : Language.graph.Sentence, quantifierRank φ ≤ q →
      (modelsSentence st.toGraph.induced φ ↔ modelsSentence st'.toGraph.induced φ)) ∧
    (st'.verts.length < st.verts.length ∨
      (st' = st ∧ ∀ x : {u // u ∈ st.toGraph.vertices},
        bagCount st.bagSet x ≤ 3 * r * pathwidthDelta r q r)) := by
  classical
  intro st'
  let ℓ := st.bags.length
  let cap := ℓ + 1
  have hst'_eq : st' =
      (let isOver (u : ℕ) : Bool :=
        decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u)
       match (List.range r).find? fun i ↦ st.verts.any fun u ↦ (st.rankOf u == i) && isOver u with
       | none => st
       | some i₀ =>
         match st.verts.find? fun u ↦ (st.rankOf u == i₀) && isOver u with
         | none => st
         | some v =>
           if q == 0 then
             let verts' := st.verts.filter fun u ↦ u != v
             ⟨verts', canonicalEdges st.toGraph verts', dedupBags verts' st.bags,
              st.ranks.filter fun vr ↦ verts'.elem vr.1⟩
           else
             let a₁ := ((List.range ℓ).find? fun j ↦ (st.bags.getD j []).elem v).getD 0
             let a₂ := ((List.range ℓ).reverse.find? fun j ↦ (st.bags.getD j []).elem v).getD 0
             let sec := longestUncutSection st i₀ a₁ a₂
             let a₃ := sec.1; let a₄ := sec.2
             let Tlist := (st.bags.getD a₃ []).filter fun u ↦ decide (i₀ ≤ st.rankOf u)
             let Δ := satMul cap (3 * r) (satDelta r cap q i₀)
             let twoPowQ := satPow2 cap q
             let L := satMul cap Δ (twoPowQ - 1)
             let allPairs := (List.range ℓ).flatMap fun p₀ ↦ (List.range ℓ).map fun q₀ ↦ (p₀, q₀)
             let goodPair (pq : ℕ × ℕ) : Bool :=
               decide (a₃ + 4 * L + 4 * Δ ≤ pq.1) && decide (pq.1 + 6 * L < pq.2) &&
               decide (pq.2 + 4 * L + 4 * Δ ≤ a₄) &&
               isBlockIsoBool r st Tlist (pq.1 - L) (pq.1 + L) (pq.2 - L) (pq.2 + L) &&
               decide (twoPowQ ≤ (greedyIsoStarts r st Tlist a₄ Δ L pq.1 pq.2).length)
             match allPairs.find? goodPair with
             | none => st
             | some pq => execSplice st Tlist L pq.1 pq.2) := rfl
  dsimp only at hst'_eq
  have hN := hv.isNormalized
  have hR := hN.isRanked
  have hPD := hR.isPathDecomp
  have hbc_lt_cap (x : {u // u ∈ st.toGraph.vertices}) : st.bagCountOf x.val < cap :=
    Nat.lt_succ_of_le (st.bagCountOf_le_bags_length x.val)
  have hover_iff (x : {u // u ∈ st.toGraph.vertices}) :
      (satMul cap (3 * r) (satDelta r cap q (st.rankOf x.val + 1)) < st.bagCountOf x.val) ↔
        3 * r * pathwidthDelta r q ((st.rankFin r hr x).val + 1) < bagCount st.bagSet x := by
    rw [hv.rankFin_val x, ← RankedState.bagCountOf_eq x,
      satMul_satDelta_eq r cap q (st.rankOf x.val + 1) hr]
    have hlt := hbc_lt_cap x
    rcases le_or_gt cap (3 * r * pathwidthDelta r q (st.rankOf x.val + 1)) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h.le]
  cases hfi : (List.range r).find? (fun i ↦ st.verts.any fun u ↦
      (st.rankOf u == i) &&
      decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u)) with
  | none =>
    rw [hfi] at hst'_eq; dsimp only at hst'_eq; rw [hst'_eq]
    refine ⟨hv, fun _ _ ↦ Iff.rfl, Or.inr ⟨rfl, fun x ↦ ?_⟩⟩
    have hnone := List.find?_eq_none.mp hfi (st.rankOf x.val)
      (List.mem_range.mpr (hv.rank_lt x.val x.2))
    simp only [Bool.not_eq_true, List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, not_and, not_lt] at hnone
    have hle : bagCount st.bagSet x ≤ 3 * r * pathwidthDelta r q ((st.rankFin r hr x).val + 1) :=
      not_lt.mp fun hgt ↦ not_le.mpr ((hover_iff x).mpr hgt) (hnone x.val x.2 rfl)
    exact hle.trans (Nat.mul_le_mul_left (3 * r)
      (pathwidthDelta_mono r q (st.rankFin r hr x).isLt))
  | some i₀ =>
    rw [hfi] at hst'_eq; dsimp only at hst'_eq
    have hi₀_lt : i₀ < r := List.mem_range.mp (List.mem_of_find?_eq_some hfi)
    cases hfv : st.verts.find? (fun u ↦ (st.rankOf u == i₀) &&
        decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u)) with
    | none =>
      have hsome := List.find?_some hfi
      simp only [List.any_eq_true] at hsome
      obtain ⟨u, hu, hup⟩ := hsome
      exact absurd hup (by simpa using List.find?_eq_none.mp hfv u hu)
    | some v₀ =>
      rw [hfv] at hst'_eq; dsimp only at hst'_eq
      have hv₀_mem : v₀ ∈ st.verts := List.mem_of_find?_eq_some hfv
      let v : {u // u ∈ st.toGraph.vertices} := ⟨v₀, hv₀_mem⟩
      obtain ⟨hv_rank, hv_over_cap⟩ : st.rankOf v₀ = i₀ ∧
          satMul cap (3 * r) (satDelta r cap q (st.rankOf v₀ + 1)) < st.bagCountOf v₀ := by
        simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using List.find?_some hfv
      have hv_over : 3 * r * pathwidthDelta r q (i₀ + 1) < bagCount st.bagSet v := by
        have := (hover_iff v).mp hv_over_cap
        rwa [hv.rankFin_val v, hv_rank] at this
      by_cases hq0 : (q == 0) = true
      · simp only [hq0, ↓reduceIte] at hst'_eq
        rw [hst'_eq]
        have rfl_q : q = 0 := beq_iff_eq.mp hq0
        subst rfl_q
        obtain ⟨h1, h2, h3⟩ := reduceDegreeStep_zero_spec hr hv hv₀_mem
        exact ⟨h1, h2, Or.inl h3⟩
      simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hst'_eq
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ hq0 (beq_iff_eq.mpr h)
      have hi₀_pos : 1 ≤ i₀ := by
        by_contra h0
        have := bagCount_rank_zero_le_three_mul hN (v := v)
          (by rw [hv.rankFin_val v, hv_rank]; omega)
        have hge := three_mul_le_pathwidthDelta r q (i₀ + 1)
        nlinarith
      have hlow : ∀ w : {u // u ∈ st.toGraph.vertices}, (st.rankFin r hr w).val < i₀ →
          bagCount st.bagSet w ≤ 3 * r * pathwidthDelta r q i₀ := fun w hw ↦ by
        obtain ⟨xs, _, hreq, hall⟩ := (List.find?_eq_some_iff_append.mp hfi).2
        have hxl_lt : xs.length < (List.range r).length := by rw [hreq]; simp
        have hxs_eq : xs.length = i₀ :=
          (List.getElem_range hxl_lt).symm.trans (by simp [hreq])
        have hrw_in : st.rankOf w.val ∈ xs := by
          rw [hv.rankFin_val w] at hw
          have hw_lt : st.rankOf w.val < (List.range r).length := by simp; omega
          have he : (List.range r)[st.rankOf w.val]'hw_lt = xs[st.rankOf w.val]'(by omega) := by
            simp [hreq, List.getElem_append_left (show st.rankOf w.val < xs.length by omega)]
          rw [List.getElem_range hw_lt] at he; rw [he]; exact List.getElem_mem _
        have hnw := hall _ hrw_in
        simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, not_and, not_lt] at hnw
        have hle : bagCount st.bagSet w ≤
            3 * r * pathwidthDelta r q ((st.rankFin r hr w).val + 1) :=
          not_lt.mp fun hgt ↦ not_le.mpr ((hover_iff w).mpr hgt) (hnw w.val w.2 rfl)
        exact hle.trans (Nat.mul_le_mul_left (3 * r) (pathwidthDelta_mono r q hw))
      set a₁ := ((List.range ℓ).find? fun j ↦ (st.bags.getD j []).elem v₀).getD 0
      set a₂ := ((List.range ℓ).reverse.find? fun j ↦ (st.bags.getD j []).elem v₀).getD 0
      obtain ⟨ha12, ha2_lt, hv_bc, hv_iff⟩ :
          a₁ ≤ a₂ ∧ a₂ < ℓ ∧ bagCount st.bagSet v = a₂ - a₁ + 1 ∧
          ∀ j : Fin ℓ, v ∈ st.bagSet j ↔ a₁ ≤ j.val ∧ j.val ≤ a₂ := by
        obtain ⟨b₁, b₂, hb12, hb2_lt, hbc, hiff⟩ := exists_bag_interval hPD v
        have ha₁_eq : a₁ = b₁ := by
          have hb₁_lt : b₁ < ℓ := by omega
          have hb₁_p : (st.bags.getD b₁ []).elem v₀ = true :=
            (getD_elem_eq_true_iff hb₁_lt).mpr ((hiff ⟨b₁, hb₁_lt⟩).mpr ⟨le_rfl, hb12⟩)
          cases hf : (List.range ℓ).find? (fun j ↦ (st.bags.getD j []).elem v₀) with
          | none =>
            have h0 := List.find?_eq_none.mp hf b₁ (List.mem_range.mpr hb₁_lt)
            exact absurd hb₁_p (by simpa using h0)
          | some x =>
            dsimp [a₁]; rw [hf, Option.getD_some]
            have hxlt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
            have hfs : (st.bags.getD x []).elem v₀ = true :=
              @List.find?_some _ (fun j ↦ (st.bags.getD j []).elem v₀) _ _ hf
            have hxm : v ∈ st.bagSet ⟨x, hxlt⟩ := (getD_elem_eq_true_iff hxlt).mp hfs
            have hge : b₁ ≤ x := ((hiff ⟨x, hxlt⟩).mp hxm).1
            by_contra hne
            have hlt : b₁ < x := by omega
            obtain ⟨xs, _, hreq, hall⟩ := (List.find?_eq_some_iff_append.mp hf).2
            have hxl_lt : xs.length < (List.range ℓ).length := by rw [hreq]; simp
            have hxl : xs.length = x :=
              (List.getElem_range hxl_lt).symm.trans (by simp [hreq])
            have hb_in : b₁ ∈ xs := by
              have hb_len : b₁ < (List.range ℓ).length := by simp; omega
              have he : (List.range ℓ)[b₁]'hb_len = xs[b₁]'(by omega) := by
                simp [hreq, List.getElem_append_left (show b₁ < xs.length by omega)]
              rw [List.getElem_range hb_len] at he; rw [he]; exact List.getElem_mem _
            exact absurd hb₁_p (by simpa using hall b₁ hb_in)
        have ha₂_eq : a₂ = b₂ := by
          have hb₂_p : (st.bags.getD b₂ []).elem v₀ = true :=
            (getD_elem_eq_true_iff hb2_lt).mpr ((hiff ⟨b₂, hb2_lt⟩).mpr ⟨hb12, le_rfl⟩)
          cases hf : (List.range ℓ).reverse.find? (fun j ↦ (st.bags.getD j []).elem v₀) with
          | none =>
            have h0 := List.find?_eq_none.mp hf b₂
              (List.mem_reverse.mpr (List.mem_range.mpr hb2_lt))
            exact absurd hb₂_p (by simpa using h0)
          | some x =>
            dsimp [a₂]; rw [hf, Option.getD_some]
            have hxlt := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
            have hfs : (st.bags.getD x []).elem v₀ = true :=
              @List.find?_some _ (fun j ↦ (st.bags.getD j []).elem v₀) _ _ hf
            have hxm : v ∈ st.bagSet ⟨x, hxlt⟩ := (getD_elem_eq_true_iff hxlt).mp hfs
            have hle : x ≤ b₂ := ((hiff ⟨x, hxlt⟩).mp hxm).2
            by_contra hne
            obtain ⟨xs, _, hreq, hall⟩ := (List.find?_eq_some_iff_append.mp hf).2
            have hxl : ℓ - 1 - xs.length = x := by
              have hi_idx : (List.range ℓ).reverse[xs.length]'(by rw [hreq]; simp) = x := by
                simp [hreq]
              rw [List.getElem_reverse, List.getElem_range] at hi_idx
              simpa using hi_idx
            have hpos : ℓ - 1 - b₂ < xs.length := by
              have : xs.length < ℓ := by have := congrArg List.length hreq; simp at this; omega
              omega
            have hb_in : b₂ ∈ xs := by
              have he : (List.range ℓ).reverse[ℓ - 1 - b₂]'(by simp; omega) =
                  xs[ℓ - 1 - b₂]'hpos := by
                simp [hreq, List.getElem_append_left hpos]
              rw [List.getElem_reverse, List.getElem_range] at he
              have hb_eq : (List.range ℓ).length - 1 - (ℓ - 1 - b₂) = b₂ := by simp; omega
              rw [hb_eq] at he; rw [he]; exact List.getElem_mem _
            exact absurd hb₂_p (by simpa using hall b₂ hb_in)
        rw [ha₁_eq, ha₂_eq]; exact ⟨hb12, hb2_lt, hbc, hiff⟩
      obtain ⟨ha13, ha34, ha42, hsec_len, hsec_const0⟩ :=
        longestUncutSection_spec hv ha12 ha2_lt fun j h1 h2 ↦ (hv_iff j).mpr ⟨h1, h2⟩
      rw [show st.rankOf v.val = i₀ from hv_rank] at ha13 ha34 ha42 hsec_len
      set a₃ := (longestUncutSection st i₀ a₁ a₂).1
      set a₄ := (longestUncutSection st i₀ a₁ a₂).2
      have ha₄_lt : a₄ < ℓ := by omega
      have ha₃_lt : a₃ < ℓ := by omega
      have hsec_const : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ →
          ∀ u : {x // x ∈ st.toGraph.vertices},
            st.rankFin r hr v ≤ st.rankFin r hr u →
            (u ∈ st.bagSet j ↔ u ∈ st.bagSet ⟨a₃, ha₃_lt⟩) := fun j hj1 hj2 u hρu ↦ by
        have hmin_eq : (⟨min (longestUncutSection st (st.rankOf v.val) a₁ a₂).1 a₂, by omega⟩ :
            Fin st.bags.length) = ⟨a₃, ha₃_lt⟩ := by
          ext; dsimp [a₃]
          rw [show st.rankOf v.val = i₀ from hv_rank]
          exact min_eq_left (ha34.trans ha42)
        have hj1' : (longestUncutSection st (st.rankOf v.val) a₁ a₂).1 ≤ j.val := by
          rw [show st.rankOf v.val = i₀ from hv_rank]; exact hj1
        have hj2' : j.val ≤ (longestUncutSection st (st.rankOf v.val) a₁ a₂).2 := by
          rw [show st.rankOf v.val = i₀ from hv_rank]; exact hj2
        exact (hsec_const0 j hj1' hj2' u hρu).trans (by rw [hmin_eq])
      let d_true := pathwidthDelta r q i₀
      have hd_ge : 3 * r ≤ d_true := three_mul_le_pathwidthDelta r q i₀
      have hsec_big : 3 * 2 ^ (2 ^ (d_true * 2 ^ (20 * q * r ^ 2))) < 5 * (a₄ - a₃ + 1) := by
        have hdeq : pathwidthDelta r q (i₀ + 1) =
            2 ^ (2 ^ (d_true * 2 ^ (20 * q * r ^ 2))) := pathwidthDelta_succ_of_pos hi₀_pos
        have h4r : 4 * (r - 1) + 1 ≤ 5 * r := by omega
        have h1 : r * (3 * 2 ^ (2 ^ (d_true * 2 ^ (20 * q * r ^ 2)))) <
            r * (5 * (a₄ - a₃ + 1)) :=
          calc r * (3 * 2 ^ (2 ^ (d_true * 2 ^ (20 * q * r ^ 2))))
              = 3 * r * pathwidthDelta r q (i₀ + 1) := by rw [hdeq]; ring
            _ < a₂ - a₁ + 1 := by omega
            _ ≤ (4 * (r - 1) + 1) * (a₄ - a₃ + 1) := hsec_len
            _ ≤ (5 * r) * (a₄ - a₃ + 1) := Nat.mul_le_mul_right _ h4r
            _ = r * (5 * (a₄ - a₃ + 1)) := by ring
        exact Nat.lt_of_mul_lt_mul_left h1
      set Tlist := (st.bags.getD a₃ []).filter fun u ↦ decide (i₀ ≤ st.rankOf u)
      have hT_sub : ∀ t ∈ Tlist, t ∈ st.verts := fun t ht ↦ by
        have hm := (List.mem_filter.mp ht).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha₃_lt, Option.getD_some] at hm
        exact (hv.bags_sub _ (List.getElem_mem ha₃_lt)).subset hm
      let k := Tlist.length
      let T : Fin k → {u // u ∈ st.toGraph.vertices} :=
        fun i ↦ ⟨Tlist[i.val], hT_sub _ (List.getElem_mem i.isLt)⟩
      have hT_nd : Tlist.Nodup := by
        have hba3_nd : (st.bags.getD a₃ []).Nodup := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha₃_lt, Option.getD_some]
          exact (hv.bags_sub _ (List.getElem_mem ha₃_lt)).nodup hv.verts_nodup
        exact hba3_nd.filter _
      have hk_le : k ≤ r := by
        rw [show k = Tlist.length from rfl, ← List.toFinset_card_of_nodup hT_nd]
        calc Tlist.toFinset.card ≤ (Finset.univ : Finset (Fin r)).card :=
              Finset.card_le_card_of_injOn (fun u ↦ (⟨st.rankOf u % r, Nat.mod_lt _ hr⟩ : Fin r))
                (fun _ _ ↦ Finset.mem_univ _) fun u₁ h1 u₂ h2 heq ↦ by
                  have m1 := (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
                  have m2 := (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha₃_lt,
                    Option.getD_some] at m1 m2
                  let x₁ : {u // u ∈ st.toGraph.vertices} :=
                    ⟨u₁, hT_sub u₁ (List.mem_toFinset.mp h1)⟩
                  let x₂ : {u // u ∈ st.toGraph.vertices} :=
                    ⟨u₂, hT_sub u₂ (List.mem_toFinset.mp h2)⟩
                  have hinj := hR.bag_injOn ⟨a₃, ha₃_lt⟩
                    (show x₁ ∈ st.bagSet ⟨a₃, ha₃_lt⟩ from m1)
                    (show x₂ ∈ st.bagSet ⟨a₃, ha₃_lt⟩ from m2) heq
                  exact congrArg Subtype.val hinj
          _ = r := Finset.card_fin r
      have hT_sec : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ →
          ∀ x : {u // u ∈ st.toGraph.vertices},
            x ∈ terminalSet T ↔ x ∈ st.bagSet j ∧ (⟨i₀, hi₀_lt⟩ : Fin r) ≤ st.rankFin r hr x := by
        intro j hj1 hj2 x
        have hT_mem : x ∈ terminalSet T ↔ x.val ∈ Tlist := by
          simp only [mem_terminalSet_iff, T, Subtype.ext_iff]
          constructor
          · rintro ⟨i, hi⟩; rw [← hi]; exact List.getElem_mem i.isLt
          · intro hm; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm; exact ⟨⟨i, hi⟩, heq⟩
        rw [hT_mem]
        have hm_iff : x.val ∈ Tlist ↔ x ∈ st.bagSet ⟨a₃, ha₃_lt⟩ ∧ i₀ ≤ st.rankOf x.val := by
          dsimp only [Tlist]
          rw [List.mem_filter, decide_eq_true_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ha₃_lt, Option.getD_some]
          rfl
        rw [hm_iff]
        have hrv_eq : st.rankFin r hr v = ⟨i₀, hi₀_lt⟩ :=
          Fin.ext ((hv.rankFin_val v).trans hv_rank)
        have hle_iff : i₀ ≤ st.rankOf x.val ↔ (⟨i₀, hi₀_lt⟩ : Fin r) ≤ st.rankFin r hr x := by
          rw [Fin.le_def, hv.rankFin_val x]
        rw [hle_iff]
        exact and_congr_left fun hiu ↦ (hsec_const j hj1 hj2 x (hrv_eq.symm ▸ hiu)).symm
      have hΔ_sec : ∀ w ∈ nonterminalSet T,
          (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ st.bagSet j) →
          bagCount st.bagSet w ≤ 3 * r * d_true := by
        rintro w hwT ⟨j, hj1, hj2, hwj⟩
        exact hlow w (lt_of_not_ge fun hge ↦ hwT ((hT_sec j hj1 hj2 w).mpr ⟨hwj, hge⟩))
      have hconstT : ∀ j j' : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ → a₃ ≤ j'.val → j'.val ≤ a₄ →
          st.bagSet j ∩ terminalSet T = st.bagSet j' ∩ terminalSet T :=
        fun j j' hj1 hj2 hj'1 hj'2 ↦ by
          ext u; simp only [Set.mem_inter_iff]
          exact ⟨fun ⟨_, huT⟩ ↦ ⟨((hT_sec j' hj'1 hj'2 u).mp huT).1, huT⟩,
                 fun ⟨_, huT⟩ ↦ ⟨((hT_sec j hj1 hj2 u).mp huT).1, huT⟩⟩
      set Δ := 3 * r * d_true
      set L := hatL r q d_true
      have hΔL : Δ ≤ L :=
        Nat.le_mul_of_pos_right Δ (by have : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2; omega)
      have hL_pos : 9 ≤ L := le_trans
        (calc 9 = 3 * 1 * (3 * 1) := rfl
          _ ≤ 3 * r * (3 * r) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ 3 * r * d_true := Nat.mul_le_mul_left _ hd_ge) hΔL
      have hmargin := hatRStar_margin_lt hr hq_pos hk_le hd_ge
      have hcardOut0 :
          Nat.card (Quotient (approxBlockLSetoid (G := st.toGraph.induced) (T := T)
            hR (hatR r q k d_true) a₃ a₄ ha₄_lt)) ≤ 2 ^ hatExp2 r q k d_true :=
        (approxBlockL_classes_le (T := T) hR (hatR r q k d_true) a₃ a₄ ha₄_lt hconstT).2
      have hcardIn0 :
          Nat.card (Quotient (approxBlockLSetoid (G := st.toGraph.induced) (T := T)
            hR (2 * L) a₃ a₄ ha₄_lt)) ≤ 2 ^ hatExp1 r q k d_true :=
        (approxBlockL_classes_le (T := T) hR (2 * L) a₃ a₄ ha₄_lt hconstT).2
      have hR_eq0 : hatR r q k d_true = 25 * L * (2 ^ hatExp1 r q k d_true + 1) := rfl
      have hRS_eq0 : hatRStar r q k d_true =
          10 * hatR r q k d_true * ((2 ^ q + 1) * 2 ^ hatExp2 r q k d_true) := rfl
      generalize hE₁_gen : hatExp1 r q k d_true = E₁ at hcardIn0 hR_eq0
      generalize hR_gen : hatR r q k d_true = R at hcardOut0 hR_eq0 hRS_eq0
      generalize hE₂_gen : hatExp2 r q k d_true = E₂ at hcardOut0 hRS_eq0
      generalize hRS_gen : hatRStar r q k d_true = RStar at hmargin hRS_eq0
      have hR_ge : 25 * L ≤ R := hR_eq0 ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hRS_ge : 10 * R * (2 ^ q + 1) ≤ RStar := by
        rw [hRS_eq0, ← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos E₂)
      have hspan_fit : a₃ + (4 * L + 4 * Δ) + RStar + (4 * L + 4 * Δ) ≤ a₄ := by omega
      have hd_lt_cap : d_true < cap := by
        have h1 : d_true ≤ Δ := Nat.le_mul_of_pos_left _ (by omega)
        dsimp [cap]; omega
      have hΔ_eq : satMul cap (3 * r) (satDelta r cap q i₀) = Δ := by
        rw [satDelta_eq, show pathwidthDelta r q i₀ = d_true from rfl,
          min_eq_right hd_lt_cap.le, satMul_of_le (by dsimp [cap, Δ]; omega)]
      have h2q_eq : satPow2 cap q = 2 ^ q := by
        have h2q_le : 2 ^ q ≤ RStar :=
          (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hRS_ge)
        rw [satPow2_eq, min_eq_right (by dsimp [cap]; omega)]
      have hL_eq : satMul cap Δ (2 ^ q - 1) = L :=
        satMul_of_le (by change L ≤ cap; dsimp [cap]; omega)
      simp only [hΔ_eq, h2q_eq, hL_eq] at hst'_eq
      -- Step A: Completeness of `allPairs.find? goodPair` via two-stage pigeonhole!
      have hex_good : ∃ p₀ q₀ : ℕ, p₀ < ℓ ∧ q₀ < ℓ ∧
          a₃ + 4 * L + 4 * Δ ≤ p₀ ∧ p₀ + 6 * L < q₀ ∧ q₀ + 4 * L + 4 * Δ ≤ a₄ ∧
          isBlockIsoBool r st Tlist (p₀ - L) (p₀ + L) (q₀ - L) (q₀ + L) = true ∧
          2 ^ q ≤ (greedyIsoStarts r st Tlist a₄ Δ L p₀ q₀).length := by
        let t₁ := a₃ + 4 * L + 4 * Δ
        let mFam := 2 ^ q + 1
        let NFam := mFam * 2 ^ E₂
        let sGrid (a : Fin NFam) : ℕ := t₁ + a.val * (10 * R)
        have hsG_hi (a : Fin NFam) : sGrid a + R + 4 * L + 4 * Δ ≤ a₄ := by
          have ha_le : a.val + 1 ≤ NFam := a.isLt
          have h1 : a.val * (10 * R) + R ≤ 10 * R * NFam :=
            calc a.val * (10 * R) + R ≤ a.val * (10 * R) + 10 * R := by omega
              _ = (a.val + 1) * (10 * R) := by rw [← Nat.add_one_mul]
              _ ≤ NFam * (10 * R) := Nat.mul_le_mul_right _ ha_le
              _ = 10 * R * NFam := Nat.mul_comm _ _
          have hRSeq : 10 * R * NFam = RStar := hRS_eq0.symm
          dsimp [sGrid, t₁]; omega
        let stOut := approxBlockLSetoid (G := st.toGraph.induced) (T := T) hR R a₃ a₄ ha₄_lt
        let _ : Finite {x : ℕ // a₃ ≤ x ∧ x + R ≤ a₄} :=
          Finite.of_injective (fun x : {x : ℕ // a₃ ≤ x ∧ x + R ≤ a₄} ↦
            (⟨x.val, by have := x.2.2; omega⟩ : Fin ℓ))
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)
        let _ : Finite (Quotient stOut) := Finite.of_surjective _ Quotient.mk_surjective
        let _ : Fintype (Quotient stOut) := Fintype.ofFinite _
        let qOut (a : Fin NFam) : Quotient stOut :=
          Quotient.mk stOut ⟨sGrid a, by dsimp [sGrid, t₁]; omega,
            by have := hsG_hi a; omega⟩
        have hex_out : ∃ yOut : Quotient stOut,
            2 ^ q < (Finset.univ.filter fun a : Fin NFam ↦ qOut a = yOut).card := by
          by_contra hall; push Not at hall
          have hsum : NFam =
              ∑ y ∈ Finset.univ, (Finset.univ.filter fun a : Fin NFam ↦ qOut a = y).card :=
            (Finset.card_fin NFam).symm.trans
              (Finset.card_eq_sum_card_fiberwise fun a _ ↦ Finset.mem_univ (qOut a))
          have hle : NFam ≤ Fintype.card (Quotient stOut) * 2 ^ q := by
            rw [hsum]
            calc ∑ y ∈ Finset.univ, (Finset.univ.filter fun a : Fin NFam ↦ qOut a = y).card
                ≤ ∑ _y ∈ (Finset.univ : Finset (Quotient stOut)), 2 ^ q :=
                  Finset.sum_le_sum fun y _ ↦ hall y
              _ = Fintype.card (Quotient stOut) * 2 ^ q := by simp
          have hcle : Fintype.card (Quotient stOut) ≤ 2 ^ E₂ := by
            rw [← Nat.card_eq_fintype_card]; exact hcardOut0
          have hlt : Fintype.card (Quotient stOut) * 2 ^ q < NFam :=
            calc Fintype.card (Quotient stOut) * 2 ^ q
                ≤ 2 ^ E₂ * 2 ^ q := Nat.mul_le_mul_right _ hcle
              _ < 2 ^ E₂ * 2 ^ q + 2 ^ E₂ := Nat.lt_add_of_pos_right (Nat.two_pow_pos E₂)
              _ = NFam := by dsimp [NFam, mFam]; ring
          omega
        obtain ⟨yOut, hfibOut⟩ := hex_out
        let FOut : Finset (Fin NFam) := Finset.univ.filter fun a ↦ qOut a = yOut
        have hFOut_card : mFam ≤ FOut.card := Nat.succ_le_of_lt hfibOut
        let embOut := FOut.orderEmbOfFin rfl
        let idx (c : Fin mFam) : Fin NFam := embOut ⟨c.val, c.isLt.trans_le hFOut_card⟩
        have hidx_mono : StrictMono idx := fun c₁ c₂ hc ↦ embOut.strictMono (Fin.lt_def.mpr hc)
        have hidx_eq (c : Fin mFam) : qOut (idx c) = yOut :=
          (Finset.mem_filter.mp (FOut.orderEmbOfFin_mem rfl _)).2
        let s (c : Fin mFam) : ℕ := sGrid (idx c)
        have hfam (c₁ c₂ : Fin mFam) :
            ApproxBlockL st.toGraph.induced T st.bagSet (st.rankFin r hr) R (s c₁) (s c₂) :=
          Quotient.exact ((hidx_eq c₁).trans (hidx_eq c₂).symm)
        have hs_sep {c₁ c₂ : Fin mFam} (hc : c₁ < c₂) : s c₁ + 10 * R ≤ s c₂ := by
          have hmul : ((idx c₁).val + 1) * (10 * R) ≤ (idx c₂).val * (10 * R) :=
            Nat.mul_le_mul_right _ (hidx_mono hc)
          rw [Nat.add_one_mul] at hmul
          dsimp [s, sGrid]; omega
        let NIn := 2 ^ E₁ + 1
        let bGrid (a : Fin NIn) : ℕ := s 0 + a.val * (20 * L)
        have hbG (a : Fin NIn) : a.val * (20 * L) + 2 * L < R := by
          have ha_le : a.val + 1 ≤ 2 ^ E₁ + 1 := a.isLt
          have h20 : a.val * (20 * L) ≤ a.val * (25 * L) := Nat.mul_le_mul_left _ (by omega)
          calc a.val * (20 * L) + 2 * L < a.val * (25 * L) + 25 * L := by omega
            _ = (a.val + 1) * (25 * L) := by rw [← Nat.add_one_mul]
            _ ≤ (2 ^ E₁ + 1) * (25 * L) := Nat.mul_le_mul_right _ ha_le
            _ = R := by rw [hR_eq0, Nat.mul_comm]
        let stIn := approxBlockLSetoid (G := st.toGraph.induced) (T := T) hR (2 * L) a₃ a₄ ha₄_lt
        let _ : Finite {x : ℕ // a₃ ≤ x ∧ x + 2 * L ≤ a₄} :=
          Finite.of_injective (fun x : {x : ℕ // a₃ ≤ x ∧ x + 2 * L ≤ a₄} ↦
            (⟨x.val, by have := x.2.2; omega⟩ : Fin ℓ))
            fun a b h ↦ Subtype.ext (congrArg Fin.val h)
        let _ : Finite (Quotient stIn) := Finite.of_surjective _ Quotient.mk_surjective
        let _ : Fintype (Quotient stIn) := Fintype.ofFinite _
        have hbG_lo (a : Fin NIn) : a₃ ≤ bGrid a := by
          have := Nat.le_add_right t₁ ((idx 0).val * (10 * R))
          dsimp [bGrid, s, sGrid, t₁] at *; omega
        have hbG_hi (a : Fin NIn) : bGrid a + 2 * L ≤ a₄ := by
          have := hbG a; have := hsG_hi (idx 0); dsimp [bGrid, s]; omega
        let qIn (a : Fin NIn) : Quotient stIn := Quotient.mk stIn ⟨bGrid a, hbG_lo a, hbG_hi a⟩
        have hcard_in : Fintype.card (Quotient stIn) < Fintype.card (Fin NIn) := by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
          exact Nat.lt_succ_of_le hcardIn0
        obtain ⟨m₁₀, m₂₀, hm_ne, hq_in0⟩ := Fintype.exists_ne_map_eq_of_card_lt qIn hcard_in
        obtain ⟨m₁, m₂, hm_lt, hin_iso⟩ : ∃ m₁ m₂ : Fin NIn, m₁ < m₂ ∧
            ApproxBlockL st.toGraph.induced T st.bagSet (st.rankFin r hr)
              (2 * L) (bGrid m₁) (bGrid m₂) := by
          have hiso0 : ApproxBlockL st.toGraph.induced T st.bagSet (st.rankFin r hr)
              (2 * L) (bGrid m₁₀) (bGrid m₂₀) := Quotient.exact hq_in0
          rcases lt_or_gt_of_ne hm_ne with hlt | hgt
          · exact ⟨m₁₀, m₂₀, hlt, hiso0⟩
          · exact ⟨m₂₀, m₁₀, hgt, hiso0.symm hR⟩
        let j₁ := m₁.val * (20 * L) + L
        let j₂ := m₂.val * (20 * L) + L
        have hj₁_lo : L ≤ j₁ := Nat.le_add_left _ _
        have hj_gap : j₁ + 20 * L ≤ j₂ := by
          have hmul : (m₁.val + 1) * (20 * L) ≤ m₂.val * (20 * L) :=
            Nat.mul_le_mul_right _ hm_lt
          rw [Nat.add_one_mul] at hmul; dsimp [j₁, j₂]; omega
        have hj₂_hi : j₂ + L < R := by have := hbG m₂; dsimp [j₂]; omega
        let p₀ := s 0 + j₁
        let q₀ := s 0 + j₂
        have hs0_lo : t₁ ≤ s 0 := Nat.le_add_right _ _
        have hs0_hi := hsG_hi (idx 0)
        refine ⟨p₀, q₀, by dsimp [p₀, s] at *; omega, by dsimp [q₀, s] at *; omega,
          by dsimp [p₀, t₁] at *; omega, by dsimp [p₀, q₀]; omega,
          by dsimp [q₀, s] at *; omega,
          (isBlockIsoBool_eq_true_iff hv hT_sub _ _ _ _).mpr ?_, ?_⟩
        · have e1 : bGrid m₁ = p₀ - L := by dsimp only [bGrid, p₀, j₁]; omega
          have e2 : bGrid m₁ + 2 * L = p₀ + L := by dsimp only [bGrid, p₀, j₁]; omega
          have e3 : bGrid m₂ = q₀ - L := by dsimp only [bGrid, q₀, j₂]; omega
          have e4 : bGrid m₂ + 2 * L = q₀ + L := by dsimp only [bGrid, q₀, j₂]; omega
          change IsBlockIsomorphic _ _ _ _ _ _ _ _ at hin_iso
          rwa [e2, e1, e4, e3] at hin_iso
        · let span := q₀ - p₀ + 2 * L
          have hspan_eq : j₁ - L + span = j₂ + L := by dsimp [span, p₀, q₀]; omega
          refine greedyIsoStarts_length_ge r st Tlist a₄ Δ L p₀ q₀ ha₄_lt
            (m := 2 ^ q) (fun c ↦ s ⟨c.val + 1, by dsimp [mFam]; omega⟩ + (j₁ - L))
            (fun c ↦ by
              have := hs_sep (show (0 : Fin mFam) < ⟨c.val + 1, by dsimp [mFam]; omega⟩ from
                Fin.lt_def.mpr (by dsimp; omega))
              dsimp [p₀, q₀, span] at *; omega)
            (fun c ↦ by
              have := hsG_hi (idx ⟨c.val + 1, by dsimp [mFam]; omega⟩)
              dsimp [s, span] at *; omega)
            (fun {c₁ c₂} hc ↦ by
              have hc_lt : c₁.val < c₂.val := hc
              have := hs_sep (show (⟨c₁.val + 1, by dsimp [mFam]; omega⟩ : Fin mFam) <
                  ⟨c₂.val + 1, by dsimp [mFam]; omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
              dsimp [span] at *; omega)
            (fun c ↦ (isBlockIsoBool_eq_true_iff hv hT_sub _ _ _ _).mpr ?_)
          have hsub := (hfam 0 ⟨c.val + 1, by dsimp [mFam]; omega⟩).subblock hR
            (a := j₁ - L) (b := j₂ + L) (by omega) (by omega)
          have e1 : s 0 + (j₁ - L) = p₀ - L := by dsimp only [p₀, j₁]; omega
          have e2 : s 0 + (j₂ + L) = q₀ + L := by dsimp only [q₀, j₂]; omega
          have e3 : s ⟨c.val + 1, by dsimp [mFam]; omega⟩ + (j₂ + L) =
              s ⟨c.val + 1, by dsimp [mFam]; omega⟩ + (j₁ - L) + span := by
            omega
          rwa [e1, e2, e3] at hsub
      set allPairs := (List.range ℓ).flatMap fun p₀ ↦ (List.range ℓ).map fun q₀ ↦ (p₀, q₀)
      set goodPair : ℕ × ℕ → Bool := fun pq ↦
        decide (a₃ + 4 * L + 4 * Δ ≤ pq.1) && decide (pq.1 + 6 * L < pq.2) &&
        decide (pq.2 + 4 * L + 4 * Δ ≤ a₄) &&
        isBlockIsoBool r st Tlist (pq.1 - L) (pq.1 + L) (pq.2 - L) (pq.2 + L) &&
        decide (2 ^ q ≤ (greedyIsoStarts r st Tlist a₄ Δ L pq.1 pq.2).length)
      cases hfpq : allPairs.find? goodPair with
      | none =>
        obtain ⟨p₀, q₀, hpℓ, hqℓ, g1, g2, g3, g4, g5⟩ := hex_good
        have hmem : (p₀, q₀) ∈ allPairs := List.mem_flatMap.mpr ⟨p₀, List.mem_range.mpr hpℓ,
          List.mem_map.mpr ⟨q₀, List.mem_range.mpr hqℓ, rfl⟩⟩
        have hbad := List.find?_eq_none.mp hfpq (p₀, q₀) hmem
        dsimp only [goodPair] at hbad
        simp [g1, g2, g3, g4, g5] at hbad
      | some pq =>
        rw [hfpq] at hst'_eq; dsimp only at hst'_eq
        obtain ⟨p₀, q₀⟩ := pq
        rw [hst'_eq]
        obtain ⟨hp₀_lo, hpq_gap, hq₀_hi, hpq_iso_b, hgs_len⟩ :
            a₃ + 4 * L + 4 * Δ ≤ p₀ ∧ p₀ + 6 * L < q₀ ∧ q₀ + 4 * L + 4 * Δ ≤ a₄ ∧
            isBlockIsoBool r st Tlist (p₀ - L) (p₀ + L) (q₀ - L) (q₀ + L) = true ∧
            2 ^ q ≤ (greedyIsoStarts r st Tlist a₄ Δ L p₀ q₀).length := by
          have hs := @List.find?_some _ goodPair _ _ hfpq
          dsimp only [goodPair] at hs
          simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hs
        obtain ⟨h1, h2, h3⟩ := execSplice_spec hr hv hq_pos hi₀_lt ha₄_lt hd_ge hT_sub
          hT_sec hΔ_sec hp₀_lo hpq_gap hq₀_hi hpq_iso_b hgs_len
        exact ⟨h1, h2, Or.inl h3⟩

/-- Unconditional size invariant preserved by `reduceDegreeStep` on all inputs (valid or not). -/
theorem reduceDegreeStep_size_inv (r q : ℕ) (V₀ : List ℕ) (B₀ : ℕ) (R₀ : List (ℕ × ℕ))
    (st : RankedState) (hV : st.verts <+ V₀) (hE : ∀ e ∈ st.edges, e.1 ∈ V₀ ∧ e.2 ∈ V₀)
    (hEl : st.edges.length ≤ V₀.length * V₀.length) (hB : ∀ B ∈ st.bags, B <+ V₀)
    (hBl : st.bags.length ≤ B₀) (hR : st.ranks <+ R₀) :
    let st' := reduceDegreeStep r st q
    st'.verts <+ V₀ ∧ (∀ e ∈ st'.edges, e.1 ∈ V₀ ∧ e.2 ∈ V₀) ∧
    st'.edges.length ≤ V₀.length * V₀.length ∧ (∀ B ∈ st'.bags, B <+ V₀) ∧
    st'.bags.length ≤ B₀ ∧ st'.ranks <+ R₀ := by
  have hflat_len {vs : List ℕ} (hvs : vs <+ V₀) (pred : ℕ → ℕ → Bool) :
      (vs.flatMap fun u ↦ (vs.filter (pred u)).map fun w ↦ (u, w)).length ≤
        V₀.length * V₀.length := by
    have h1 : ∀ l : List ℕ,
        (l.flatMap fun u ↦ (vs.filter (pred u)).map fun w ↦ (u, w)).length ≤
          l.length * vs.length := fun l ↦ by
      induction l with
      | nil => simp
      | cons u ls ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        have := List.length_filter_le (pred u) vs; nlinarith
    exact (h1 vs).trans (Nat.mul_le_mul hvs.length_le hvs.length_le)
  have hdedup_inv {vs : List ℕ} (hvs : vs <+ V₀) (bs : List (List ℕ)) :
      (∀ B ∈ dedupBags vs bs, B <+ V₀) ∧ (dedupBags vs bs).length ≤ bs.length :=
    ⟨fun _ hB ↦ (sublist_of_mem_dedupBags hB).trans hvs, length_dedupBags_le vs bs⟩
  have hexec_inv (Tlist : List ℕ) (L p₀ q₀ : ℕ) (hlt : p₀ < q₀) :
      let sp := execSplice st Tlist L p₀ q₀
      sp.verts <+ V₀ ∧ (∀ e ∈ sp.edges, e.1 ∈ V₀ ∧ e.2 ∈ V₀) ∧
      sp.edges.length ≤ V₀.length * V₀.length ∧ (∀ B ∈ sp.bags, B <+ V₀) ∧
      sp.bags.length ≤ B₀ ∧ sp.ranks <+ R₀ := by
    intro sp
    have hv' : sp.verts <+ V₀ := List.filter_sublist.trans hV
    refine ⟨hv', fun e he ↦ ?_, hflat_len hv' _, fun B hBm ↦ ?_, ?_,
      List.filter_sublist.trans hR⟩
    · obtain ⟨u, hu, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he'
      exact ⟨hv'.subset hu, hv'.subset (List.mem_filter.mp hw).1⟩
    · change B ∈ ((st.bags.take (p₀ + 1)).map _ ++ (st.bags.drop (q₀ + 1)).map _) at hBm
      rcases List.mem_append.mp hBm with hm | hm <;>
        (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; exact List.filter_sublist.trans hv')
    · change ((st.bags.take (p₀ + 1)).map _ ++ (st.bags.drop (q₀ + 1)).map _).length ≤ B₀
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop]; omega
  intro st'
  let ℓ := st.bags.length; let cap := ℓ + 1
  have hst'_eq : st' =
    (match (List.range r).find? fun i ↦ st.verts.any fun u ↦ (st.rankOf u == i) &&
        decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u) with
     | none => st
     | some i₀ =>
       match st.verts.find? fun u ↦ (st.rankOf u == i₀) &&
           decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u) with
       | none => st
       | some v =>
         if q == 0 then
           let vs := st.verts.filter fun u ↦ u != v
           ⟨vs, canonicalEdges st.toGraph vs, dedupBags vs st.bags,
            st.ranks.filter fun vr ↦ vs.elem vr.1⟩
         else
           let a₁ := ((List.range ℓ).find? fun j ↦ (st.bags.getD j []).elem v).getD 0
           let a₂ := ((List.range ℓ).reverse.find? fun j ↦ (st.bags.getD j []).elem v).getD 0
           let sec := longestUncutSection st i₀ a₁ a₂
           let Tl := (st.bags.getD sec.1 []).filter fun u ↦ decide (i₀ ≤ st.rankOf u)
           let Δ := satMul cap (3 * r) (satDelta r cap q i₀); let q2 := satPow2 cap q
           let L := satMul cap Δ (q2 - 1)
           match ((List.range ℓ).flatMap fun p₀ ↦ (List.range ℓ).map fun q₀ ↦ (p₀, q₀)).find?
             fun pq ↦ decide (sec.1 + 4 * L + 4 * Δ ≤ pq.1) && decide (pq.1 + 6 * L < pq.2) &&
               decide (pq.2 + 4 * L + 4 * Δ ≤ sec.2) &&
               isBlockIsoBool r st Tl (pq.1 - L) (pq.1 + L) (pq.2 - L) (pq.2 + L) &&
               decide (q2 ≤ (greedyIsoStarts r st Tl sec.2 Δ L pq.1 pq.2).length) with
           | none => st
           | some pq => execSplice st Tl L pq.1 pq.2) := rfl
  dsimp only [ℓ, cap] at hst'_eq
  cases hfi : (List.range r).find? (fun i ↦ st.verts.any fun u ↦ (st.rankOf u == i) &&
      decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u)) with
  | none => rw [hfi] at hst'_eq; dsimp only at hst'_eq; rw [hst'_eq]; exact ⟨hV, hE, hEl, hB, hBl,
    hR⟩
  | some i₀ =>
    rw [hfi] at hst'_eq; dsimp only at hst'_eq
    cases hfv : st.verts.find? (fun u ↦ (st.rankOf u == i₀) &&
        decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u)) with
    | none =>
      rw [hfv] at hst'_eq; dsimp only at hst'_eq; rw [hst'_eq]; exact ⟨hV, hE, hEl, hB, hBl, hR⟩
    | some v =>
      rw [hfv] at hst'_eq; dsimp only at hst'_eq
      by_cases hq0 : (q == 0) = true
      · simp only [hq0, ↓reduceIte] at hst'_eq; rw [hst'_eq]
        have hv' : (st.verts.filter fun u ↦ u != v) <+ V₀ := List.filter_sublist.trans hV
        obtain ⟨hd1, hd2⟩ := hdedup_inv hv' st.bags
        refine ⟨hv', fun e he ↦ ?_, hflat_len hv' _, hd1, hd2.trans hBl,
          List.filter_sublist.trans hR⟩
        obtain ⟨u, hu, he'⟩ := List.mem_flatMap.mp he
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he'
        exact ⟨hv'.subset hu, hv'.subset (List.mem_filter.mp hw).1⟩
      · simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hst'_eq
        set a₁ := ((List.range ℓ).find? fun j ↦ (st.bags.getD j []).elem v).getD 0
        set a₂ := ((List.range ℓ).reverse.find? fun j ↦ (st.bags.getD j []).elem v).getD 0
        set a₃ := (longestUncutSection st i₀ a₁ a₂).1
        set a₄ := (longestUncutSection st i₀ a₁ a₂).2
        set Tlist := (st.bags.getD a₃ []).filter fun u ↦ decide (i₀ ≤ st.rankOf u)
        set Δ := satMul cap (3 * r) (satDelta r cap q i₀)
        set twoPowQ := satPow2 cap q
        set L := satMul cap Δ (twoPowQ - 1)
        set allPairs := (List.range ℓ).flatMap fun p₀ ↦ (List.range ℓ).map fun q₀ ↦ (p₀, q₀)
        set goodPair : ℕ × ℕ → Bool := fun pq ↦
          decide (a₃ + 4 * L + 4 * Δ ≤ pq.1) && decide (pq.1 + 6 * L < pq.2) &&
          decide (pq.2 + 4 * L + 4 * Δ ≤ a₄) &&
          isBlockIsoBool r st Tlist (pq.1 - L) (pq.1 + L) (pq.2 - L) (pq.2 + L) &&
          decide (twoPowQ ≤ (greedyIsoStarts r st Tlist a₄ Δ L pq.1 pq.2).length)
        cases hfpq : allPairs.find? goodPair with
        | none =>
          rw [hfpq] at hst'_eq; dsimp only at hst'_eq; rw [hst'_eq]
          exact ⟨hV, hE, hEl, hB, hBl, hR⟩
        | some pq =>
          rw [hfpq] at hst'_eq; dsimp only at hst'_eq; rw [hst'_eq]
          have hlt : pq.1 < pq.2 := by
            have hs := @List.find?_some _ goodPair _ _ hfpq
            dsimp only [goodPair] at hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; omega
          exact hexec_inv Tlist L pq.1 pq.2 hlt

end Papers.arxiv_2210_09899
