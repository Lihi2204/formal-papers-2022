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

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.ListColoringHard

/-!
# Precoloring Extension: `W[2d - 3]`-Hardness via Pendant Reduction (Appendix C.2)

Reduction `listColToPrecoloring` from `ListColoring` to `PrecoloringExtension` attaching
precolored pendants for forbidden colors, increasing treedepth outside any modulator by at most
`1`, and proving `precoloring_mod_odd_hard` (`W[2d - 3]`-hardness for `d ≥ 2`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Part 1: Reduction `listColToPrecoloring` and `W[2d - 3]`-hardness -/

/-- Odd pendant vertex ID for forbidding color `c` at vertex `u`. -/
@[expose] def precolPendant (u c : ℕ) : ℕ :=
  2 * pairNat u c + 1

theorem precolPendant_odd (u c : ℕ) : precolPendant u c % 2 = 1 := by
  unfold precolPendant; omega

theorem precolPendant_ne_two_mul (u c v : ℕ) : precolPendant u c ≠ 2 * v := by
  have := precolPendant_odd u c; omega

theorem precolPendant_inj {u₁ c₁ u₂ c₂ : ℕ} (h : precolPendant u₁ c₁ = precolPendant u₂ c₂) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  unfold precolPendant at h
  exact pairNat_inj (by omega)

/-- Pairs `(u, c)` with `u ∈ I.graph.vertices` and `c ∈ 0 :: I.lists.map Prod.snd` that are
absent from `I.lists`. -/
@[expose] def listColMissing (I : ListColoringInstance) : List (ℕ × ℕ) :=
  let C := 0 :: I.lists.map Prod.snd
  I.graph.vertices.flatMap fun u =>
    (C.filter fun c => !I.lists.any fun q => q.1 == u && q.2 == c).map fun c => (u, c)

theorem mem_listColMissing_iff {I : ListColoringInstance} {u c : ℕ} :
    (u, c) ∈ listColMissing I ↔
      u ∈ I.graph.vertices ∧ c ∈ (0 :: I.lists.map Prod.snd) ∧ (u, c) ∉ I.lists := by
  simp only [listColMissing, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq,
    not_exists, not_and]
  constructor
  · rintro ⟨u', hu', c', ⟨hc', hnot⟩, rfl, rfl⟩
    exact ⟨hu', hc', fun h => hnot (u', c') h rfl rfl⟩
  · rintro ⟨hu, hc, hnot⟩
    refine ⟨u, hu, c, ⟨hc, fun q hq h1 h2 => hnot (by cases q; simp_all)⟩, rfl, rfl⟩

/-- Reduction from `ListColoring` to `PrecoloringExtension` (`arXiv:2208.12543` Appendix C.2,
line 1463): for each `u ∈ V(G)` and `c ∈ 𝒞 \ L(u)`, attaches a pendant `precolPendant u c`
precolored with `c`. -/
@[expose] def listColToPrecoloring (I : ListColoringInstance) : PrecoloringInstance :=
  let C := 0 :: I.lists.map Prod.snd
  let miss := listColMissing I
  { graph :=
      { vertices := I.graph.vertices.map (2 * ·) ++ miss.map fun uc => precolPendant uc.1 uc.2
        edges := I.graph.edges.map (fun e => (2 * e.1, 2 * e.2)) ++
          miss.map fun uc => (2 * uc.1, precolPendant uc.1 uc.2) }
    colors := C
    precoloring := miss.map fun uc => (precolPendant uc.1 uc.2, uc.2) }

theorem adj_listColToPrecoloring_iff (I : ListColoringInstance) (x y : ℕ) :
    (listColToPrecoloring I).graph.toSimpleGraph.Adj x y ↔
      (∃ u v, I.graph.toSimpleGraph.Adj u v ∧ x = 2 * u ∧ y = 2 * v) ∨
      (∃ uc ∈ listColMissing I, x = 2 * uc.1 ∧ y = precolPendant uc.1 uc.2) ∨
      (∃ uc ∈ listColMissing I, x = precolPendant uc.1 uc.2 ∧ y = 2 * uc.1) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [listColToPrecoloring, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, (⟨e, he, h1, h2⟩ | ⟨uc, huc, h1, h2⟩) | (⟨e, he, h1, h2⟩ | ⟨uc, huc, h1, h2⟩)⟩
    · refine Or.inl ⟨e.1, e.2, ?_, h1.symm, h2.symm⟩
      rw [Graph.toSimpleGraph_adj]
      exact ⟨by omega, Or.inl (by cases e; exact he)⟩
    · exact Or.inr (Or.inl ⟨uc, huc, h1.symm, h2.symm⟩)
    · refine Or.inl ⟨e.2, e.1, ?_, h2.symm, h1.symm⟩
      rw [Graph.toSimpleGraph_adj]
      exact ⟨by omega, Or.inr (by cases e; exact he)⟩
    · exact Or.inr (Or.inr ⟨uc, huc, h2.symm, h1.symm⟩)
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨uc, huc, rfl, rfl⟩ | ⟨uc, huc, rfl, rfl⟩)
    · rw [Graph.toSimpleGraph_adj] at huv
      refine ⟨by have := huv.1; omega, ?_⟩
      rcases huv.2 with h | h
      · exact Or.inl (Or.inl ⟨(u, v), h, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨(v, u), h, rfl, rfl⟩)
    · exact ⟨(precolPendant_ne_two_mul uc.1 uc.2 uc.1).symm, Or.inl (Or.inr ⟨uc, huc, rfl, rfl⟩)⟩
    · exact ⟨precolPendant_ne_two_mul uc.1 uc.2 uc.1, Or.inr (Or.inr ⟨uc, huc, rfl, rfl⟩)⟩

theorem listColToPrecoloring_mem_iff (I : ListColoringInstance) :
    listColToPrecoloring I ∈ PrecoloringExtension ↔ I ∈ ListColoring := by
  classical
  constructor
  · rintro ⟨f, hcolC, hpre, hprop⟩
    refine ⟨fun u => f (2 * u), ?_, ?_⟩
    · intro u hu
      have hu2 : 2 * u ∈ (listColToPrecoloring I).graph.vertices :=
        List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)
      have hfC : f (2 * u) ∈ (0 :: I.lists.map Prod.snd) := hcolC (2 * u) hu2
      by_contra hnot
      have hmiss : (u, f (2 * u)) ∈ listColMissing I :=
        mem_listColMissing_iff.2 ⟨hu, hfC, hnot⟩
      set p := precolPendant u (f (2 * u))
      have hpV : p ∈ (listColToPrecoloring I).graph.vertices :=
        List.mem_append_right _ (List.mem_map.2 ⟨(u, f (2 * u)), hmiss, rfl⟩)
      have hpPre : (p, f (2 * u)) ∈ (listColToPrecoloring I).precoloring :=
        List.mem_map.2 ⟨(u, f (2 * u)), hmiss, rfl⟩
      have hfp : f p = f (2 * u) := hpre (p, f (2 * u)) hpPre hpV
      have hadj : (listColToPrecoloring I).graph.toSimpleGraph.Adj (2 * u) p :=
        (adj_listColToPrecoloring_iff I (2 * u) p).2
          (Or.inr (Or.inl ⟨(u, f (2 * u)), hmiss, rfl, rfl⟩))
      exact hprop (2 * u) hu2 p hpV hadj hfp.symm
    · intro u hu v hv huv
      exact hprop (2 * u) (List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩))
        (2 * v) (List.mem_append_left _ (List.mem_map.2 ⟨v, hv, rfl⟩))
        ((adj_listColToPrecoloring_iff I (2 * u) (2 * v)).2 (Or.inl ⟨u, v, huv, rfl, rfl⟩))
  · rintro ⟨g, hgL, hgP⟩
    let f : ℕ → ℕ := fun x =>
      if h : ∃ uc ∈ listColMissing I, x = precolPendant uc.1 uc.2 then h.choose.2
      else g (x / 2)
    have hf_even (u : ℕ) : f (2 * u) = g u := by
      have hno : ¬ ∃ uc ∈ listColMissing I, 2 * u = precolPendant uc.1 uc.2 := by
        rintro ⟨uc, _, heq⟩; exact precolPendant_ne_two_mul uc.1 uc.2 u heq.symm
      simp only [f, hno, ↓reduceDIte, Nat.mul_div_right _ (by omega : 0 < 2)]
    have hf_pend (u c : ℕ) (hm : (u, c) ∈ listColMissing I) : f (precolPendant u c) = c := by
      have hex : ∃ uc ∈ listColMissing I, precolPendant u c = precolPendant uc.1 uc.2 :=
        ⟨(u, c), hm, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      exact (precolPendant_inj hex.choose_spec.2).2.symm
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx
      simp only [listColToPrecoloring, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨uc, huc, rfl⟩
      · rw [hf_even u]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(u, g u), hgL u hu, rfl⟩)
      · rw [hf_pend uc.1 uc.2 huc]
        exact (mem_listColMissing_iff.1 huc).2.1
    · intro p hp _
      simp only [listColToPrecoloring, List.mem_map] at hp
      rcases hp with ⟨uc, huc, rfl⟩
      exact hf_pend uc.1 uc.2 huc
    · intro x hx y hy hxy
      rw [adj_listColToPrecoloring_iff] at hxy
      rcases hxy with ⟨u, v, huv, rfl, rfl⟩ | ⟨uc, huc, rfl, rfl⟩ | ⟨uc, huc, rfl, rfl⟩
      · rw [hf_even, hf_even]
        have hxV : u ∈ I.graph.vertices := by
          simp only [listColToPrecoloring, List.mem_append, List.mem_map] at hx
          rcases hx with ⟨u', hu', h2⟩ | ⟨uc, _, hbad⟩
          · have : u' = u := by omega
            exact this ▸ hu'
          · exact absurd hbad (precolPendant_ne_two_mul uc.1 uc.2 u)
        have hyV : v ∈ I.graph.vertices := by
          simp only [listColToPrecoloring, List.mem_append, List.mem_map] at hy
          rcases hy with ⟨v', hv', h2⟩ | ⟨uc, _, hbad⟩
          · have : v' = v := by omega
            exact this ▸ hv'
          · exact absurd hbad (precolPendant_ne_two_mul uc.1 uc.2 v)
        exact hgP u hxV v hyV huv
      · rw [hf_even, hf_pend uc.1 uc.2 huc]
        obtain ⟨hu, _, hnot⟩ := mem_listColMissing_iff.1 huc
        intro heq; exact hnot (heq ▸ hgL uc.1 hu)
      · rw [hf_even, hf_pend uc.1 uc.2 huc]
        obtain ⟨hu, _, hnot⟩ := mem_listColMissing_iff.1 huc
        intro heq; exact hnot (heq.symm ▸ hgL uc.1 hu)

theorem listColToPrecoloring_modTreedepth_le (d : ℕ) (I : ListColoringInstance) :
    graphModToTreedepth (d + 1) (listColToPrecoloring I).graph ≤
      graphModToTreedepth d I.graph := by
  classical
  set G := I.graph
  set G' := (listColToPrecoloring I).graph
  rw [graphModToTreedepth_eq, graphModToTreedepth_eq]
  have hle : modToTreedepthNum d G.induced ≤ modToTreedepthNum d G.induced := le_rfl
  obtain ⟨W, hWcard, RF, hRFd, hRFelim⟩ := (modToTreedepthNum_le_iff d).1 hle
  let W' : Set {v : ℕ // v ∈ G'.vertices} :=
    {v | ∃ w : {u : ℕ // u ∈ G.vertices}, w ∈ W ∧ v.1 = 2 * w.1}
  have hW'card : W'.ncard ≤ W.ncard := by
    let φ : {u : ℕ // u ∈ G.vertices} → {v : ℕ // v ∈ G'.vertices} :=
      fun u => ⟨2 * u.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1, u.2, rfl⟩)⟩
    have hsub : W' ⊆ φ '' W := by
      rintro ⟨v, hv⟩ ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    exact (Set.ncard_le_ncard hsub ((Set.toFinite W).image φ)).trans
      (Set.ncard_image_le (Set.toFinite W))
  refine (modToTreedepthNum_le_iff (d + 1)).2 ⟨W', hW'card.trans hWcard, ?_⟩
  let V' := {v : {x : ℕ // x ∈ G'.vertices} // v ∉ W'}
  have heven_mem (u : ℕ) (hu : u ∈ G.vertices) (hnotW : (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∉ W) :
      (⟨2 * u, List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)⟩ :
        {x // x ∈ G'.vertices}) ∉ W' := by
    rintro ⟨w, hw, h2⟩
    have : w = ⟨u, hu⟩ := Subtype.ext (by dsimp only at h2 ⊢; omega)
    exact hnotW (this ▸ hw)
  let emb : {u : {v : ℕ // v ∈ G.vertices} // u ∉ W} → V' :=
    fun u => ⟨⟨2 * u.1.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1.1, u.1.2, rfl⟩)⟩,
      heven_mem u.1.1 u.1.2 u.2⟩
  let parV' (x : V') : V' :=
    if h1 : ∃ u : {v : ℕ // v ∈ G.vertices}, x.1.1 = 2 * u.1 then
      let u := h1.choose
      have hu : u ∉ W := fun huW => x.2 ⟨u, huW, h1.choose_spec⟩
      emb (RF.parent ⟨u, hu⟩)
    else if h2 : ∃ uc ∈ listColMissing I, x.1.1 = precolPendant uc.1 uc.2 then
      let uc := h2.choose
      have huv : uc.1 ∈ G.vertices := (mem_listColMissing_iff.1 h2.choose_spec.1).1
      let u : {v : ℕ // v ∈ G.vertices} := ⟨uc.1, huv⟩
      if hu : u ∉ W then emb ⟨u, hu⟩ else x
    else x
  have hpar_emb (u : {v : {w // w ∈ G.vertices} // v ∉ W}) :
      parV' (emb u) = emb (RF.parent u) := by
    have h1 : ∃ w : {v : ℕ // v ∈ G.vertices}, (emb u).1.1 = 2 * w.1 := ⟨u.1, rfl⟩
    simp only [parV', h1, ↓reduceDIte]
    have hch : h1.choose = u.1 :=
      Subtype.ext (by have := h1.choose_spec; dsimp [emb] at this; omega)
    congr 1; apply congrArg RF.parent; exact Subtype.ext hch
  have hiter_emb (m : ℕ) (u : {v : {w // w ∈ G.vertices} // v ∉ W}) :
      (parV'^[m] (emb u)) = emb (RF.parent^[m] u) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar_emb]
  let RF' : RootedForest V' := {
    parent := parV'
    depthBound := d + 1
    reachesRoot := fun x => by
      by_cases h1 : ∃ u : {v : ℕ // v ∈ G.vertices}, x.1.1 = 2 * u.1
      · let u := h1.choose
        have hu : u ∉ W := fun huW => x.2 ⟨u, huW, h1.choose_spec⟩
        have hx_eq : x = emb ⟨u, hu⟩ := Subtype.ext (Subtype.ext h1.choose_spec)
        obtain ⟨m, hm, hfix⟩ := RF.reachesRoot ⟨u, hu⟩
        refine ⟨m, by omega, ?_⟩
        rw [hx_eq, hiter_emb, hpar_emb, hfix]
      · by_cases h2 : ∃ uc ∈ listColMissing I, x.1.1 = precolPendant uc.1 uc.2
        · have hcase : parV' x = x ∨ ∃ u, parV' x = emb u := by
            simp only [parV', h1, ↓reduceDIte, h2]
            split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩
          rcases hcase with hfix | ⟨u, hpu⟩
          · exact ⟨0, Nat.succ_pos d, hfix⟩
          · obtain ⟨m, hm, hfix⟩ := RF.reachesRoot u
            refine ⟨m + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply, hpu, hiter_emb, hpar_emb, hfix]
        · exact ⟨0, Nat.succ_pos d,
            by simp only [Function.iterate_zero_apply, parV', h1, h2, ↓reduceDIte]⟩
  }
  refine ⟨RF', le_rfl, fun {x y} hxy => ?_⟩
  have hadj : G'.toSimpleGraph.Adj x.1.1 y.1.1 := hxy
  rw [adj_listColToPrecoloring_iff] at hadj
  have haux_pend : ∀ (a b : V') (uc : ℕ × ℕ), uc ∈ listColMissing I →
      a.1.1 = 2 * uc.1 → b.1.1 = precolPendant uc.1 uc.2 → RF'.IsAncestor a b := by
    intro a b uc huc ha hb
    have hno1 : ¬ ∃ u : {v : ℕ // v ∈ G.vertices}, b.1.1 = 2 * u.1 := by
      rintro ⟨u, hu⟩; rw [hb] at hu; exact precolPendant_ne_two_mul uc.1 uc.2 u.1 hu
    have hyes2 : ∃ uc' ∈ listColMissing I, b.1.1 = precolPendant uc'.1 uc'.2 := ⟨uc, huc, hb⟩
    have hch : hyes2.choose = uc := by
      obtain ⟨h1, h2⟩ := precolPendant_inj (hb.symm.trans hyes2.choose_spec.2)
      exact Prod.ext h1.symm h2.symm
    have huv : uc.1 ∈ G.vertices := (mem_listColMissing_iff.1 huc).1
    have hu : (⟨uc.1, huv⟩ : {v : ℕ // v ∈ G.vertices}) ∉ W := fun huW => a.2 ⟨⟨uc.1, huv⟩, huW, ha⟩
    refine ⟨1, ?_⟩
    change parV' b = a
    simp only [parV', hno1, ↓reduceDIte, hyes2]
    generalize_proofs _ _ _ _
    simp only [hch]
    rw [dite_eq_left hu]
    exact Subtype.ext (Subtype.ext ha.symm)
  rcases hadj with ⟨u, v, huv, hx, hy⟩ | ⟨uc, huc, hx, hy⟩ | ⟨uc, huc, hx, hy⟩
  · have huV : u ∈ G.vertices := by
      have hmx := x.1.2
      simp only [G', listColToPrecoloring, List.mem_append, List.mem_map] at hmx
      rcases hmx with ⟨u', hu', h2⟩ | ⟨uc, _, hbad⟩
      · have : u' = u := by omega
        exact this ▸ hu'
      · exact absurd (hx.symm.trans hbad.symm) (precolPendant_ne_two_mul uc.1 uc.2 u).symm
    have hvV : v ∈ G.vertices := by
      have hmy := y.1.2
      simp only [G', listColToPrecoloring, List.mem_append, List.mem_map] at hmy
      rcases hmy with ⟨v', hv', h2⟩ | ⟨uc, _, hbad⟩
      · have : v' = v := by omega
        exact this ▸ hv'
      · exact absurd (hy.symm.trans hbad.symm) (precolPendant_ne_two_mul uc.1 uc.2 v).symm
    have huW : (⟨u, huV⟩ : {w // w ∈ G.vertices}) ∉ W := fun hw => x.2 ⟨⟨u, huV⟩, hw, hx⟩
    have hvW : (⟨v, hvV⟩ : {w // w ∈ G.vertices}) ∉ W := fun hw => y.2 ⟨⟨v, hvV⟩, hw, hy⟩
    have hx_eq : x = emb ⟨⟨u, huV⟩, huW⟩ := Subtype.ext (Subtype.ext hx)
    have hy_eq : y = emb ⟨⟨v, hvV⟩, hvW⟩ := Subtype.ext (Subtype.ext hy)
    rcases hRFelim (u := ⟨⟨u, huV⟩, huW⟩) (v := ⟨⟨v, hvV⟩, hvW⟩) huv with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m, by change parV'^[m] y = x; rw [hx_eq, hy_eq, hiter_emb, hm]⟩
    · exact Or.inr ⟨m, by change parV'^[m] x = y; rw [hx_eq, hy_eq, hiter_emb, hm]⟩
  · exact Or.inl (haux_pend x y uc huc hx hy)
  · exact Or.inr (haux_pend y x uc huc hy hx)

theorem computableInLogSpace_listColToPrecoloring :
    ComputableInLogSpace listColToPrecoloring encListColoring encPrecoloring := by
  have hG := logSpace_lcGraph
  have hV := logSpace_graphVertices.comp hG
  have hE := logSpace_graphEdges.comp hG
  have hL := logSpace_lcLists
  have hC : ComputableInLogSpace (fun I : ListColoringInstance => 0 :: I.lists.map Prod.snd)
      encListColoring (encList encNat) :=
    ComputableInLogSpace.listCons (ComputableInLogSpace.const (encMid := encNat) 0)
      (ComputableInLogSpace.listMap hL
        ((ComputableInLogSpace.snd encNat encNat).comp
          (ComputableInLogSpace.snd encListColoring (encPair encNat encNat))))
  have hMiss : ComputableInLogSpace listColMissing encListColoring
      (encList (encPair encNat encNat)) := by
    refine (ComputableInLogSpace.listFlatMap hV
      (fg := fun a : ListColoringInstance × ℕ =>
        ((0 :: a.1.lists.map Prod.snd).filter fun c =>
          !a.1.lists.any fun q => q.1 == a.2 && q.2 == c).map fun c => (a.2, c)) ?_).congr_fun
      fun _ => rfl
    let enc1 := encPair encListColoring encNat
    have hI1 : ComputableInLogSpace (fun a : ListColoringInstance × ℕ => a.1)
        enc1 encListColoring := ComputableInLogSpace.fst _ _
    have hu1 : ComputableInLogSpace (fun a : ListColoringInstance × ℕ => a.2) enc1 encNat :=
      ComputableInLogSpace.snd _ _
    have hfilt : ComputableInLogSpace
        (fun a : ListColoringInstance × ℕ =>
          (0 :: a.1.lists.map Prod.snd).filter fun c =>
            !a.1.lists.any fun q => q.1 == a.2 && q.2 == c) enc1 (encList encNat) := by
      refine (ComputableInLogSpace.listFilter (hC.comp hI1)
        (fp := fun b : (ListColoringInstance × ℕ) × ℕ =>
          !b.1.1.lists.any fun q => q.1 == b.1.2 && q.2 == b.2) ?_).congr_fun fun _ => rfl
      let enc2 := encPair enc1 encNat
      have ha2 : ComputableInLogSpace (fun b : (ListColoringInstance × ℕ) × ℕ => b.1) enc2 enc1 :=
        ComputableInLogSpace.fst _ _
      have hI2 := hI1.comp ha2
      have hu2 := hu1.comp ha2
      have hc2 : ComputableInLogSpace (fun b : (ListColoringInstance × ℕ) × ℕ => b.2) enc2 encNat :=
        ComputableInLogSpace.snd _ _
      have hany := ComputableInLogSpace.listAny (hL.comp hI2)
        (logSpace_boolAnd
          (ComputableInLogSpace.equal
            ((ComputableInLogSpace.fst encNat encNat).comp
              (ComputableInLogSpace.snd enc2 (encPair encNat encNat)))
            (hu2.comp (ComputableInLogSpace.fst enc2 (encPair encNat encNat))))
          (ComputableInLogSpace.equal
            ((ComputableInLogSpace.snd encNat encNat).comp
              (ComputableInLogSpace.snd enc2 (encPair encNat encNat)))
            (hc2.comp (ComputableInLogSpace.fst enc2 (encPair encNat encNat)))))
      exact (logSpace_boolNot hany).congr_fun fun _ => rfl
    refine (ComputableInLogSpace.listMap hfilt
      (fg := fun b : (ListColoringInstance × ℕ) × ℕ => (b.1.2, b.2)) ?_).congr_fun fun _ => rfl
    exact (ComputableInLogSpace.pair (hu1.comp (ComputableInLogSpace.fst enc1 encNat))
      (ComputableInLogSpace.snd enc1 encNat)).congr_fun fun _ => rfl
  have hPend : ComputableInLogSpace (fun uc : ℕ × ℕ => precolPendant uc.1 uc.2)
      (encPair encNat encNat) encNat :=
    (computableInLogSpace_twoMulSucc.comp computableInLogSpace_pairNat).congr_fun fun _ => rfl
  have hV' := ComputableInLogSpace.listAppend
    (ComputableInLogSpace.listMap hV
      (computableInLogSpace_twoMul.comp (ComputableInLogSpace.snd encListColoring encNat)))
    (ComputableInLogSpace.listMap hMiss
      (hPend.comp (ComputableInLogSpace.snd encListColoring (encPair encNat encNat))))
  have hE' := ComputableInLogSpace.listAppend
    (ComputableInLogSpace.listMap hE (by
      have he := ComputableInLogSpace.snd encListColoring (encPair encNat encNat)
      exact ComputableInLogSpace.pair
        (computableInLogSpace_twoMul.comp ((ComputableInLogSpace.fst encNat encNat).comp he))
        (computableInLogSpace_twoMul.comp ((ComputableInLogSpace.snd encNat encNat).comp he))))
    (ComputableInLogSpace.listMap hMiss (by
      have huc := ComputableInLogSpace.snd encListColoring (encPair encNat encNat)
      exact ComputableInLogSpace.pair
        (computableInLogSpace_twoMul.comp ((ComputableInLogSpace.fst encNat encNat).comp huc))
        (hPend.comp huc)))
  have hPre := ComputableInLogSpace.listMap hMiss (by
    have huc := ComputableInLogSpace.snd encListColoring (encPair encNat encNat)
    exact ComputableInLogSpace.pair (hPend.comp huc)
      ((ComputableInLogSpace.snd encNat encNat).comp huc))
  exact (ComputableInLogSpace.pair (logSpace_graphMk hV' hE')
    (ComputableInLogSpace.pair hC hPre)).congr fun _ => rfl

/-- **`W[2d - 3]`-hardness of `PrecoloringExtension`** (`arXiv:2208.12543` Appendix C.2):
for every `d ≥ 2`, `PrecoloringExtension` parameterized by `graphModToTreedepth d` is
`W[2d - 3]`-hard. -/
theorem precoloring_mod_odd_hard (d : ℕ) (hd : 2 ≤ d) :
    WHard (2 * d - 3) encPrecoloring (fun I => graphModToTreedepth d I.graph)
      PrecoloringExtension := by
  have hpoly := computableInLogSpace_listColToPrecoloring.computableInPolyTime
  have hred : FPTReducible encListColoring encPrecoloring
      (fun I => graphModToTreedepth (d - 1) I.graph)
      (fun I => graphModToTreedepth d I.graph) ListColoring PrecoloringExtension := by
    refine FPTReducible.of_computableInPolyTime hpoly (h := id) (fun I => ?_)
      (fun I => (listColToPrecoloring_mem_iff I).symm)
    have h1 := listColToPrecoloring_modTreedepth_le (d - 1) I
    have heq : d - 1 + 1 = d := by omega
    rwa [heq] at h1
  rcases Nat.eq_or_lt_of_le hd with rfl | hgt
  · have h1 : WHard 1 encListColoring (fun I => graphModToTreedepth 1 I.graph) ListColoring :=
      listcol_vc_w1_hard.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
        (h := id) (fun I => by rw [graphModToTreedepth_one_eq_vertexCoverNum]; exact le_rfl)
        (fun _ => Iff.rfl))
    exact h1.trans hred
  · have hprev := cor_listcol_mod_hard (d - 1) (by omega)
    have heq : 2 * (d - 1) - 1 = 2 * d - 3 := by omega
    rw [heq] at hprev
    exact hprev.trans hred


end

end Papers.arxiv_2208_12543
