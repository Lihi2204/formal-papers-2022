module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.DecompositionFamily

/-!
# Vertex-Split Leaf Extraction and Edge Blow-Up Embedding Helpers (`arXiv:2206.05162`)

This module extracts the tree-splitting and coloring primitives used in the Case 1/2
embedding step of Theorem 1.4 (`THM:main result 1`, `main.tex:303-313`) of Cheng Chi and
Long-Tu Yuan's paper (`arXiv:2206.05162`), strictly under standard Lean axioms:

1. **Vertex-split singleton-neighbor extraction**: `tree_witness_of_minDegreeOn_eq_one` and
   `exists_vertexSplit_isIndepVertexCover_singleton_neighbor` produce a vertex split
   `T.vertexSplit U` with a minimum independent vertex cover `A_P` of size
   `treeBlowUpParamQ T p` and a leaf edge `(u, v)` with `u ∈ A_P`, `neighborSet u = {v}`,
   and `v ∉ A_P`.
2. **Color-selection and split-edge pairing helpers**: `exists_coloring_avoiding`,
   `finSdiffEquiv`, `pickColor`, `vertexSplitEdgeEquiv_inr_adj_eq`, `splitSingletonEdge`,
   `no_inl_in_sdiff_of_eq_proj_u_or_v`, and `exists_split_edge_pair`.
3. **Embedding target and compatibility**: `PsiTarget`, `PsiCompat`, `psiTargetOtherEdge`,
   and `pickColorThree`, which encode the target roles for embedding `T.edgeBlowUp (p + 1)`
   around an edge inside a residual part `C' i₀`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-! ### 1. Tree Basics and Vertex-Split Singleton-Neighbor Extraction -/

/-- A subset `A` with `T.minDegreeOn A = 1` is nonempty and contains a vertex `u₀ ∈ A` of
degree `1` with a unique neighbor `v₀ ≠ u₀`. -/
theorem tree_witness_of_minDegreeOn_eq_one {W : Type*} {T : SimpleGraph W}
    {A : Set W} (hmin : T.minDegreeOn A = 1) :
    A.Nonempty ∧ ∃ u₀ ∈ A, ∃ v₀ : W,
      T.Adj u₀ v₀ ∧ (T.neighborSet u₀).ncard = 1 ∧ u₀ ≠ v₀ := by
  have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, minDegreeOn_empty] at hmin
    exact absurd hmin (by decide)
  obtain ⟨u₀, hu₀, hdeg₀⟩ := exists_mem_ncard_neighborSet_eq_minDegreeOn T hA_ne
  rw [hmin] at hdeg₀
  obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp hdeg₀
  have huv₀ : T.Adj u₀ v₀ := by
    rw [← mem_neighborSet, hv₀]
    exact Set.mem_singleton v₀
  exact ⟨hA_ne, u₀, hu₀, v₀, huv₀, hdeg₀, huv₀.ne⟩

private theorem exists_leaf_in_bipartite_right {W : Type*} [Finite W] [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) {A B : Set W} (hAB : T.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.ncard ≤ B.ncard) (hne : A.Nonempty) :
    ∃ w₀ ∈ B, (T.neighborSet w₀).ncard = 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  classical
  let sA : Finset W := A.toFinset
  let sB : Finset W := B.toFinset
  have hsA_eq : (sA : Set W) = A := Set.coe_toFinset A
  have hsB_eq : (sB : Set W) = B := Set.coe_toFinset B
  have hAB_fin : T.IsBipartiteWith (sA : Set W) (sB : Set W) := by
    rw [hsA_eq, hsB_eq]
    exact hAB
  have hsum : ∑ b ∈ sB, T.degree b = #T.edgeFinset :=
    isBipartiteWith_sum_degrees_eq_card_edges' hAB_fin
  have hcardE : #T.edgeFinset + 1 = Fintype.card W := by
    have htree := (isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card] at htree
    exact htree
  have hdisj : Disjoint sA sB := by
    rw [← Finset.disjoint_coe, hsA_eq, hsB_eq]
    exact hAB.disjoint
  have hunion : sA ∪ sB = Finset.univ := Finset.coe_injective (by
    rw [Finset.coe_union, Finset.coe_univ, hsA_eq, hsB_eq]
    exact hcov)
  have hcard_W : #sA + #sB = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsA_card : #sA = A.ncard := by
    rw [← Set.ncard_coe_finset sA, hsA_eq]
  have hsB_card : #sB = B.ncard := by
    rw [← Set.ncard_coe_finset sB, hsB_eq]
  have hA_pos : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr hne
  have hlt : ∑ b ∈ sB, T.degree b < 2 * #sB := by omega
  have hex : ∃ w₀ ∈ sB, T.degree w₀ < 2 := by
    by_contra! hge
    have hsum_ge : 2 * #sB ≤ ∑ b ∈ sB, T.degree b := by
      calc
        2 * #sB = ∑ _b ∈ sB, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ b ∈ sB, T.degree b := Finset.sum_le_sum hge
    omega
  obtain ⟨w₀, hw₀, hdeg_lt⟩ := hex
  have hw₀_pos : 1 ≤ T.degree w₀ := by
    obtain ⟨w₁, hw₁⟩ := exists_ne w₀
    obtain ⟨wk⟩ := hT.connected w₀ w₁
    cases wk with
    | nil => exact absurd rfl hw₁
    | cons hadj _ =>
      rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
      exact ⟨_, (mem_neighborFinset T w₀ _).mpr hadj⟩
  have hdeg_eq : (T.neighborSet w₀).ncard = 1 := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    omega
  exact ⟨w₀, (Set.mem_toFinset).mp hw₀, hdeg_eq⟩

/-- For a finite tree `T` with covering bipartition `(A, B)` satisfying `A.ncard ≤ B.ncard`
and `T.minDegreeOn A = 1`, and `3 ≤ p`, there exist a vertex split `T.vertexSplit U`, an
independent vertex cover `A_P` of size `treeBlowUpParamQ T p`, and a vertex `u ∈ A_P` with a
unique neighbor `v ∉ A_P`. -/
theorem exists_vertexSplit_isIndepVertexCover_singleton_neighbor
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) {p : ℕ} (hp : 3 ≤ p)
    {A B : Set W} (hAB : T.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hle : A.ncard ≤ B.ncard) (hmin : T.minDegreeOn A = 1) :
    ∃ (U : Set W) (A_P : Set (VertexSplitVert T U)) (u v : VertexSplitVert T U),
      IsIndepVertexCover (T.vertexSplit U) A_P ∧
      A_P.ncard = treeBlowUpParamQ T p ∧
      u ∈ A_P ∧
      (T.vertexSplit U).neighborSet u = {v} ∧
      v ∉ A_P := by
  obtain ⟨hA_ne, u₀, hu₀A, v₀, _, hdeg₀, hne₀⟩ := tree_witness_of_minDegreeOn_eq_one hmin
  let _ : Nontrivial W := ⟨⟨u₀, v₀, hne₀⟩⟩
  have hT_ne : T ≠ ⊥ := isTree_ne_bot hT
  obtain ⟨P₀, hP₀_mem, hP₀_bip, hP₀_q⟩ := exists_mem_bipartite_indepCoveringNumber_eq
    (exists_mem_treeBlowUpDecompFamily_isBipartite hAB.isBipartite hT_ne hp)
  rw [← treeBlowUpParamQ_def] at hP₀_q
  rw [treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree hT hp,
    mem_vertexSplitFamily_iff] at hP₀_mem
  obtain ⟨U, ⟨eP⟩⟩ := hP₀_mem
  obtain ⟨A₀, hA₀_ic, hA₀_card⟩ :=
    exists_isIndepVertexCover_ncard_eq_indepCoveringNumber hP₀_bip
  let A_P : Set (VertexSplitVert T U) := eP '' A₀
  have hAP_ic : IsIndepVertexCover (T.vertexSplit U) A_P :=
    (Iso.isIndepVertexCover_image_iff eP).mpr hA₀_ic
  have hAP_card : A_P.ncard = treeBlowUpParamQ T p := by
    rw [Set.ncard_image_of_injective A₀ eP.injective, hA₀_card, hP₀_q]
  by_cases h_inr : ∃ p_inr, (.inr p_inr : VertexSplitVert T U) ∈ A_P
  · obtain ⟨p_inr, hp_mem⟩ := h_inr
    obtain ⟨v, hv⟩ := exists_neighborSet_vertexSplit_inr_eq_singleton T U p_inr
    have hadj : (T.vertexSplit U).Adj (.inr p_inr) v := by
      rw [← mem_neighborSet, hv]
      exact Set.mem_singleton v
    have hv_nmem : v ∉ A_P := fun hv_mem ↦
      (isIndepVertexCover_iff.mp hAP_ic).1 hp_mem hv_mem hadj.ne hadj
    exact ⟨U, A_P, .inr p_inr, v, hAP_ic, hAP_card, hp_mem, hv, hv_nmem⟩
  · let A_T : Set W := vertexSplitProj '' A_P
    have hAT_ic : IsIndepVertexCover T A_T := by
      rw [isIndepVertexCover_iff]
      refine ⟨?_, (isIndepVertexCover_iff.mp hAP_ic).2.image_vertexSplitProj⟩
      rintro w₁ ⟨x₁, hx₁, rfl⟩ w₂ ⟨x₂, hx₂, rfl⟩ hw_ne hadj
      rcases x₁ with u₁ | p₁
      · rcases x₂ with u₂ | p₂
        · rw [vertexSplitProj_inl, vertexSplitProj_inl] at hadj hw_ne
          exact (isIndepVertexCover_iff.mp hAP_ic).1 hx₁ hx₂
            (fun heq ↦ hw_ne (congrArg Subtype.val (Sum.inl.inj heq)))
            (vertexSplit_adj_inl_inl.mpr hadj)
        · exact False.elim (h_inr ⟨p₂, hx₂⟩)
      · exact False.elim (h_inr ⟨p₁, hx₁⟩)
    have hw₀ : ∃ w₀ ∈ A_T, (T.neighborSet w₀).ncard = 1 := by
      rcases Connected.isIndepVertexCover_eq_or_eq hT.connected hAB hcov hAT_ic with heq | heq
      · rw [heq]
        exact ⟨u₀, hu₀A, hdeg₀⟩
      · rw [heq]
        exact exists_leaf_in_bipartite_right hT hAB hcov hle hA_ne
    obtain ⟨w₀, ⟨u, hu_mem, hw₀_eq⟩, hw₀_deg⟩ := hw₀
    rcases u with u_sub | p_u
    · have hnbr_card : ((T.vertexSplit U).neighborSet (.inl u_sub)).ncard = 1 := by
        rw [ncard_neighborSet_vertexSplit_inl]
        rw [vertexSplitProj_inl] at hw₀_eq
        rwa [hw₀_eq]
      obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hnbr_card
      have hadj : (T.vertexSplit U).Adj (.inl u_sub) v := by
        rw [← mem_neighborSet, hv]
        exact Set.mem_singleton v
      have hv_nmem : v ∉ A_P := fun hv_mem ↦
        (isIndepVertexCover_iff.mp hAP_ic).1 hu_mem hv_mem hadj.ne hadj
      exact ⟨U, A_P, .inl u_sub, v, hAP_ic, hAP_card, hu_mem, hv, hv_nmem⟩
    · exact False.elim (h_inr ⟨p_u, hu_mem⟩)

/-! ### 2. Embedding `T.edgeBlowUp (p + 1)` from an Edge Inside `C' i₀` -/

private theorem add_mod_eq_ite {a d p : ℕ} (ha : a < p) (hd : d < p) :
    (a + d) % p = if a + d < p then a + d else a + d - p := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hsub : a + d - p < p := by omega
    have hadd : a + d = (a + d - p) + p := by omega
    conv_lhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

/-- Every bipartite graph admits a proper `Fin p`-coloring (`3 ≤ p`) avoiding any prescribed
color `i₀ : Fin p`. -/
theorem exists_coloring_avoiding {W : Type*} {T : SimpleGraph W}
    (hT : T.IsBipartite) {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) :
    ∃ c : T.Coloring (Fin p), ∀ w : W, c w ≠ i₀ := by
  obtain ⟨c₂⟩ := hT
  let c₁ : Fin p := ⟨(i₀.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
  let c₂' : Fin p := ⟨(i₀.1 + 2) % p, Nat.mod_lt _ (by omega)⟩
  have hm1 := add_mod_eq_ite i₀.2 (by omega : 1 < p)
  have hm2 := add_mod_eq_ite i₀.2 (by omega : 2 < p)
  have hc1_ne : c₁ ≠ i₀ := by
    simp only [c₁, ne_eq, Fin.ext_iff, hm1]
    split_ifs <;> omega
  have hc2_ne : c₂' ≠ i₀ := by
    simp only [c₂', ne_eq, Fin.ext_iff, hm2]
    split_ifs <;> omega
  have hc12_ne : c₁ ≠ c₂' := by
    simp only [c₁, c₂', ne_eq, Fin.ext_iff, hm1, hm2]
    split_ifs <;> omega
  refine ⟨Coloring.mk (fun w ↦ if c₂ w = 0 then c₁ else c₂') ?_, fun w ↦ ?_⟩
  · intro x y hxy
    have hne : c₂ x ≠ c₂ y := c₂.valid hxy
    have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (c₂ x) with hx | hx <;> rcases h01 (c₂ y) with hy | hy <;>
      simp_all [hc12_ne.symm]
  · change (if c₂ w = 0 then c₁ else c₂') ≠ i₀
    split_ifs
    · exact hc1_ne
    · exact hc2_ne

/-- Canonical bijection between `Fin (p - #S)` and `(Finset.univ \ S : Finset (Fin p))`. -/
noncomputable def finSdiffEquiv {p : ℕ} (S : Finset (Fin p)) :
    Fin (p - #S) ≃ (Finset.univ \ S : Finset (Fin p)) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin])).symm

/-- Pick the `k`-th color in `Fin p` outside a forbidden color set `S : Finset (Fin p)`. -/
noncomputable def pickColor {p : ℕ} (S : Finset (Fin p)) (k : ℕ) (hk : k < p - #S) :
    Fin p :=
  (finSdiffEquiv S ⟨k, hk⟩).1

/-- Any color selected by `pickColor S k hk` lies outside `S`. -/
theorem pickColor_notMem {p : ℕ} (S : Finset (Fin p)) (k : ℕ) (hk : k < p - #S) :
    pickColor S k hk ∉ S :=
  (Finset.mem_sdiff.mp (finSdiffEquiv S ⟨k, hk⟩).2).2

/-- `pickColor S` is injective in its index `k < p - #S`. -/
theorem pickColor_inj {p : ℕ} (S : Finset (Fin p)) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < p - #S) (hk₂ : k₂ < p - #S)
    (heq : pickColor S k₁ hk₁ = pickColor S k₂ hk₂) : k₁ = k₂ := by
  have hsub := (finSdiffEquiv S).injective (Subtype.ext heq)
  exact Fin.mk.inj hsub

/-- Any edge incident to a split copy `.inr q` in `T.vertexSplit U` maps to `q.1.2` under
`T.vertexSplitEdgeEquiv U`. -/
theorem vertexSplitEdgeEquiv_inr_adj_eq {W : Type*} {T : SimpleGraph W} {U : Set W}
    {q : {p : W × T.edgeSet // p.1 ∈ U ∧ p.1 ∈ (p.2 : Sym2 W)}}
    {y : VertexSplitVert T U} (hadj : (T.vertexSplit U).Adj (.inr q) y) :
    T.vertexSplitEdgeEquiv U ⟨s(.inr q, y), hadj⟩ = q.1.2 := by
  apply Subtype.ext
  rw [vertexSplitEdgeEquiv_apply, Hom.mapEdgeSet_coe]
  change Sym2.map (T.vertexSplitProjHom U) s(.inr q, y) = (q.1.2 : Sym2 W)
  rw [Sym2.map_mk, vertexSplitProjHom_apply, vertexSplitProjHom_apply, vertexSplitProj_inr]
  cases y with
  | inl u =>
    rw [vertexSplit_adj_inr_inl] at hadj
    rw [vertexSplitProj_inl, hadj]
  | inr q' =>
    rw [vertexSplit_adj_inr_inr] at hadj
    rw [vertexSplitProj_inr]
    have hq1 : q.1.1 ∈ (q.1.2 : Sym2 W) := q.2.2
    have hq2 : q'.1.1 ∈ (q.1.2 : Sym2 W) := hadj.1 ▸ q'.2.2
    have hout : s((Quot.out (q.1.2 : Sym2 W)).1, (Quot.out (q.1.2 : Sym2 W)).2) =
        (q.1.2 : Sym2 W) := Quot.out_eq _
    rw [← hout, Sym2.mem_iff] at hq1 hq2
    rw [← hout, Sym2.eq_iff]
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    · exact False.elim (hadj.2 (h1.trans h2.symm))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (hadj.2 (h1.trans h2.symm))

/-- If `G.neighborSet u = {v}`, then `G.Adj u v`. -/
theorem adj_of_neighborSet_eq_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.neighborSet u = {v}) : G.Adj u v := by
  rw [← mem_neighborSet, h]
  exact Set.mem_singleton v

/-- The edge of `T` corresponding to the singleton-neighborhood edge `s(u, v)` in
`T.vertexSplit U`. -/
noncomputable def splitSingletonEdge {W : Type*} {T : SimpleGraph W} (U : Set W)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v}) :
    T.edgeSet :=
  T.vertexSplitEdgeEquiv U
    ⟨s(u, v), (mem_edgeSet (T.vertexSplit U)).mpr (adj_of_neighborSet_eq_singleton hu_nbr)⟩

/-- The underlying unordered pair of `splitSingletonEdge U hu_nbr` is
`s(vertexSplitProj u, vertexSplitProj v)`. -/
theorem splitSingletonEdge_coe {W : Type*} {T : SimpleGraph W} (U : Set W)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v}) :
    (splitSingletonEdge U hu_nbr : Sym2 W) = s(vertexSplitProj u, vertexSplitProj v) := by
  dsimp only [splitSingletonEdge]
  rw [vertexSplitEdgeEquiv_apply, Hom.mapEdgeSet_coe]
  change Sym2.map (T.vertexSplitProjHom U) s(u, v) = s(vertexSplitProj u, vertexSplitProj v)
  rw [Sym2.map_mk, vertexSplitProjHom_apply, vertexSplitProjHom_apply]

/-- Neither `vertexSplitProj u` nor `vertexSplitProj v` can appear as an unsplit `.inl` vertex
in `A_P \ {u}` when `v ∉ A_P`. -/
theorem no_inl_in_sdiff_of_eq_proj_u_or_v {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} {u v : VertexSplitVert T U}
    (hv_nmem : v ∉ A_P) {w : W} (hw_eq : w = vertexSplitProj u ∨ w = vertexSplitProj v) :
    ¬ ∃ hw : w ∉ U, (.inl ⟨w, hw⟩ : VertexSplitVert T U) ∈ A_P \ {u} := by
  rintro ⟨hw, hmem⟩
  rcases hw_eq with rfl | rfl
  · cases hu_eq : u with
    | inl u_sub =>
      have hval : vertexSplitProj u = u_sub.1 := by rw [hu_eq, vertexSplitProj_inl]
      have heq : (.inl ⟨vertexSplitProj u, hw⟩ : VertexSplitVert T U) = u :=
        (congrArg Sum.inl (Subtype.ext hval)).trans hu_eq.symm
      exact hmem.2 heq
    | inr q_u =>
      exact hw (by rw [hu_eq, vertexSplitProj_inr]; exact q_u.2.1)
  · cases hv_eq : v with
    | inl v_sub =>
      have hval : vertexSplitProj v = v_sub.1 := by rw [hv_eq, vertexSplitProj_inl]
      have heq : (.inl ⟨vertexSplitProj v, hw⟩ : VertexSplitVert T U) = v :=
        (congrArg Sum.inl (Subtype.ext hval)).trans hv_eq.symm
      exact hv_nmem (heq ▸ hmem.1)
    | inr q_v =>
      exact hw (by rw [hv_eq, vertexSplitProj_inr]; exact q_v.2.1)

/-- For any edge `e ≠ splitSingletonEdge U hu_nbr`, its lift to `T.vertexSplit U` connects a
unique endpoint `p_A ∈ A_P \ {u}` and `p_B ∉ A_P`, with projected endpoint properties. -/
theorem exists_split_edge_pair {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr) :
    ∃ (p_A : ↑(A_P \ {u})) (p_B : {x : VertexSplitVert T U // x ∉ A_P}),
      ((T.vertexSplitEdgeEquiv U).symm e : Sym2 (VertexSplitVert T U)) = s(p_A.1, p_B.1) ∧
      (T.vertexSplit U).Adj p_A.1 p_B.1 ∧
      (e : Sym2 W) = s(vertexSplitProj p_A.1, vertexSplitProj p_B.1) ∧
      (¬ ∃ hw : vertexSplitProj p_B.1 ∉ U,
        .inl ⟨vertexSplitProj p_B.1, hw⟩ ∈ A_P \ {u}) ∧
      (∀ q_A, p_A.1 = .inr q_A → q_A.1.2 = e ∧
        ¬ ∃ hw : vertexSplitProj p_A.1 ∉ U,
          .inl ⟨vertexSplitProj p_A.1, hw⟩ ∈ A_P \ {u}) := by
  let e_P := (T.vertexSplitEdgeEquiv U).symm e
  let a_P := (Quot.out (e_P : Sym2 (VertexSplitVert T U))).1
  let b_P := (Quot.out (e_P : Sym2 (VertexSplitVert T U))).2
  have hout : s(a_P, b_P) = (e_P : Sym2 (VertexSplitVert T U)) := Quot.out_eq _
  have hadj_ab : (T.vertexSplit U).Adj a_P b_P := by
    rw [← mem_edgeSet, hout]
    exact e_P.2
  have ha_ne_u : a_P ≠ u := by
    rintro rfl
    have hb_eq : b_P = v := by
      have hb_mem : b_P ∈ (T.vertexSplit U).neighborSet a_P := hadj_ab
      rw [hu_nbr] at hb_mem
      exact hb_mem
    subst hb_eq
    apply he
    have heP_eq : e_P = ⟨s(a_P, b_P), (mem_edgeSet (T.vertexSplit U)).mpr hadj_ab⟩ :=
      Subtype.ext hout.symm
    have hmap := congrArg (T.vertexSplitEdgeEquiv U) heP_eq
    rw [Equiv.apply_symm_apply] at hmap
    dsimp only [splitSingletonEdge]
    exact hmap
  have hb_ne_u : b_P ≠ u := by
    rintro rfl
    have ha_eq : a_P = v := by
      have ha_mem : a_P ∈ (T.vertexSplit U).neighborSet b_P := hadj_ab.symm
      rw [hu_nbr] at ha_mem
      exact ha_mem
    subst ha_eq
    apply he
    have heP_eq : e_P = ⟨s(b_P, a_P), (mem_edgeSet (T.vertexSplit U)).mpr hadj_ab.symm⟩ :=
      Subtype.ext (hout.symm.trans Sym2.eq_swap)
    have hmap := congrArg (T.vertexSplitEdgeEquiv U) heP_eq
    rw [Equiv.apply_symm_apply] at hmap
    dsimp only [splitSingletonEdge]
    exact hmap
  have hpair : ∃ (p_A : ↑(A_P \ {u})) (p_B : {x : VertexSplitVert T U // x ∉ A_P}),
      (e_P : Sym2 (VertexSplitVert T U)) = s(p_A.1, p_B.1) ∧
        (T.vertexSplit U).Adj p_A.1 p_B.1 := by
    rcases (isIndepVertexCover_iff.mp hAP).2 hadj_ab with ha_in | hb_in
    · have hb_not : b_P ∉ A_P := fun hb_in ↦
        (isIndepVertexCover_iff.mp hAP).1 ha_in hb_in hadj_ab.ne hadj_ab
      exact ⟨⟨a_P, ha_in, ha_ne_u⟩, ⟨b_P, hb_not⟩, hout.symm, hadj_ab⟩
    · have ha_not : a_P ∉ A_P := fun ha_in ↦
        (isIndepVertexCover_iff.mp hAP).1 ha_in hb_in hadj_ab.ne hadj_ab
      exact ⟨⟨b_P, hb_in, hb_ne_u⟩, ⟨a_P, ha_not⟩, hout.symm.trans Sym2.eq_swap, hadj_ab.symm⟩
  obtain ⟨p_A, p_B, heP_sym, hadj_AB⟩ := hpair
  refine ⟨p_A, p_B, heP_sym, hadj_AB, ?_, ?_, ?_⟩
  · have hmap := congrArg (fun z : T.edgeSet ↦ (z : Sym2 W))
      ((T.vertexSplitEdgeEquiv U).apply_symm_apply e)
    change ((T.vertexSplitEdgeEquiv U e_P : T.edgeSet) : Sym2 W) = (e : Sym2 W) at hmap
    rw [vertexSplitEdgeEquiv_apply, Hom.mapEdgeSet_coe] at hmap
    change Sym2.map (T.vertexSplitProjHom U) (e_P : Sym2 _) = (e : Sym2 W) at hmap
    rw [heP_sym, Sym2.map_mk, vertexSplitProjHom_apply, vertexSplitProjHom_apply] at hmap
    exact hmap.symm
  · rintro ⟨hw, hmem⟩
    cases hpB : p_B.1 with
    | inl x =>
      have hval : vertexSplitProj p_B.1 = x.1 := by rw [hpB, vertexSplitProj_inl]
      have heq : (.inl ⟨vertexSplitProj p_B.1, hw⟩ : VertexSplitVert T U) = p_B.1 :=
        (congrArg Sum.inl (Subtype.ext hval)).trans hpB.symm
      exact p_B.2 (heq ▸ hmem.1)
    | inr q =>
      exact hw (by rw [hpB, vertexSplitProj_inr]; exact q.2.1)
  · intro q_A hpA
    refine ⟨?_, ?_⟩
    · have hadj_q : (T.vertexSplit U).Adj (.inr q_A) p_B.1 := hpA ▸ hadj_AB
      have h1 := vertexSplitEdgeEquiv_inr_adj_eq hadj_q
      have heP_eq : (⟨s(.inr q_A, p_B.1), (mem_edgeSet (T.vertexSplit U)).mpr hadj_q⟩ :
          (T.vertexSplit U).edgeSet) = e_P :=
        Subtype.ext (by rw [heP_sym, hpA])
      rw [heP_eq] at h1
      change T.vertexSplitEdgeEquiv U ((T.vertexSplitEdgeEquiv U).symm e) = q_A.1.2 at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    · rintro ⟨hw, _⟩
      exact hw (by rw [hpA, vertexSplitProj_inr]; exact q_A.2.1)

/-- Internal proof-encoding target roles for embedding `T.edgeBlowUp (p + 1)` into a partition
`(E, B', C')` around an edge `(u', u'')` inside `C' i₀`:
- `uPrime`, `uDoublePrime`: the endpoints `u', u'' ∈ C' i₀`;
- `inE s`: an apex vertex indexed by `s : S`;
- `inB j`: a vertex in part `B' j`. -/
inductive PsiTarget (S : Type*) (p : ℕ) : Type _
  | uPrime
  | uDoublePrime
  | inE (s : S)
  | inB (j : Fin p)

/-- Structural adjacency compatibility between two `PsiTarget` roles relative to a distinguished
part index `i₀ : Fin p`, used in the internal proof of `not_adj_in_part`. -/
@[expose] def PsiCompat {S : Type*} {p : ℕ} (i₀ : Fin p) :
    PsiTarget S p → PsiTarget S p → Prop
  | .uPrime, .uDoublePrime => True
  | .uDoublePrime, .uPrime => True
  | .uPrime, .inB j => j ≠ i₀
  | .inB j, .uPrime => j ≠ i₀
  | .uDoublePrime, .inB j => j ≠ i₀
  | .inB j, .uDoublePrime => j ≠ i₀
  | .inE _, .inB _ => True
  | .inB _, .inE _ => True
  | .inB j₁, .inB j₂ => j₁ ≠ j₂
  | _, _ => False

/-- Symmetry of `PsiCompat`. -/
theorem PsiCompat.symm {S : Type*} {p : ℕ} {i₀ : Fin p} {t₁ t₂ : PsiTarget S p}
    (h : PsiCompat i₀ t₁ t₂) : PsiCompat i₀ t₂ t₁ := by
  cases t₁ <;> cases t₂ <;> first | exact h | exact Ne.symm h

/-- Non-vacuity witness for `PsiCompat`. -/
theorem psiCompat_uPrime_uDoublePrime {S : Type*} {p : ℕ} (i₀ : Fin p) :
    PsiCompat i₀ (.uPrime : PsiTarget S p) .uDoublePrime :=
  trivial

/-- Target assignment for blow-up vertices `(e, k)` over edges `e ≠ splitSingletonEdge U hu_nbr`
in the internal Case 1/2 embedding construction. -/
noncomputable def psiTargetOtherEdge {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    (k : Fin (p + 1 - 2)) : PsiTarget (↑(A_P \ {u})) p := by
  classical
  let hpair := exists_split_edge_pair hAP hu_nbr he
  let p_A := hpair.choose
  let p_B := hpair.choose_spec.choose
  let hspec := hpair.choose_spec.choose_spec
  let w_A := vertexSplitProj p_A.1
  let w_B := vertexSplitProj p_B.1
  exact if _ : ∃ u_A, p_A.1 = .inl u_A then
    .inB (pickColor {c_W w_B} k.1 (by
      have hk : k.1 < p + 1 - 2 := k.2
      rw [Finset.card_singleton]; omega))
  else if _ : k.1 = 0 then
    .inE p_A
  else
    have hadj_W : T.Adj w_A w_B := by
      dsimp only [w_A, w_B]
      rw [← vertexSplitProjHom_apply T U p_A.1, ← vertexSplitProjHom_apply T U p_B.1]
      exact (T.vertexSplitProjHom U).map_rel hspec.2.1
    have hcard2 : #{c_W w_A, c_W w_B} = 2 := Finset.card_pair (hc_W_adj hadj_W)
    .inB (pickColor {c_W w_A, c_W w_B} (k.1 - 1) (by
      have hk : k.1 < p + 1 - 2 := k.2
      rw [hcard2]; omega))

/-- Definitional unfolding of `psiTargetOtherEdge` when `p_A` is an `.inl` vertex. -/
theorem psiTargetOtherEdge_of_inl {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    (k : Fin (p + 1 - 2))
    (h_inl : ∃ u_A, (exists_split_edge_pair hAP hu_nbr he).choose.1 = .inl u_A) :
    psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k =
      .inB (pickColor
        {c_W (vertexSplitProj (exists_split_edge_pair hAP hu_nbr he).choose_spec.choose.1)} k.1
        (by rw [Finset.card_singleton]; have hk : k.1 < p + 1 - 2 := k.2; omega)) := by
  dsimp only [psiTargetOtherEdge]
  exact dite_eq_left h_inl

/-- Definitional unfolding of `psiTargetOtherEdge` when `p_A` is not `.inl` and `k.1 = 0`. -/
theorem psiTargetOtherEdge_of_not_inl_zero {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    (k : Fin (p + 1 - 2))
    (h_inl : ¬ ∃ u_A, (exists_split_edge_pair hAP hu_nbr he).choose.1 = .inl u_A)
    (hk0 : k.1 = 0) :
    psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k =
      .inE (exists_split_edge_pair hAP hu_nbr he).choose := by
  dsimp only [psiTargetOtherEdge]
  rw [dite_eq_right h_inl, dite_eq_left hk0]

/-- Definitional unfolding of `psiTargetOtherEdge` when `p_A` is not `.inl` and `k.1 ≠ 0`. -/
theorem psiTargetOtherEdge_of_not_inl_ne_zero {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    (k : Fin (p + 1 - 2))
    (h_inl : ¬ ∃ u_A, (exists_split_edge_pair hAP hu_nbr he).choose.1 = .inl u_A)
    (hk0 : k.1 ≠ 0) :
    psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k =
      .inB (pickColor
        {c_W (vertexSplitProj (exists_split_edge_pair hAP hu_nbr he).choose.1),
         c_W (vertexSplitProj (exists_split_edge_pair hAP hu_nbr he).choose_spec.choose.1)}
        (k.1 - 1) (by
          have hspec := (exists_split_edge_pair hAP hu_nbr he).choose_spec.choose_spec
          have hadj_W : T.Adj
              (vertexSplitProj (exists_split_edge_pair hAP hu_nbr he).choose.1)
              (vertexSplitProj
                (exists_split_edge_pair hAP hu_nbr he).choose_spec.choose.1) := by
            simpa only [vertexSplitProjHom_apply] using
              (T.vertexSplitProjHom U).map_rel hspec.2.1
          rw [Finset.card_pair (hc_W_adj hadj_W)]
          have hk : k.1 < p + 1 - 2 := k.2
          omega)) := by
  dsimp only [psiTargetOtherEdge]
  rw [dite_eq_right h_inl, dite_eq_right hk0]

/-- `psiTargetOtherEdge` never takes the value `.uPrime`. -/
theorem psiTargetOtherEdge_ne_uPrime {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    (k : Fin (p + 1 - 2)) :
    psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k ≠ .uPrime := by
  dsimp only [psiTargetOtherEdge]
  split_ifs <;> (intro h; cases h)

/-- `psiTargetOtherEdge` never takes the value `.uDoublePrime`. -/
theorem psiTargetOtherEdge_ne_uDoublePrime {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    (k : Fin (p + 1 - 2)) :
    psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k ≠ .uDoublePrime := by
  dsimp only [psiTargetOtherEdge]
  split_ifs <;> (intro h; cases h)

/-- If `psiTargetOtherEdge` maps `(e, k)` to `.inE s`, then `k = 0` and `s` is a split `.inr`
copy over `e`. -/
theorem psiTargetOtherEdge_inE_spec {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (c_W : W → Fin p)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr)
    {k : Fin (p + 1 - 2)} {s : ↑(A_P \ {u})}
    (hx : psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k = .inE s) :
    ∃ q_A, k = ⟨0, by omega⟩ ∧ s.1 = .inr q_A ∧ q_A.1.2 = e := by
  dsimp only [psiTargetOtherEdge] at hx
  split_ifs at hx with h_inl hk0
  cases hx
  set hpair := exists_split_edge_pair hAP hu_nbr he
  rcases hpA : hpair.choose.1 with u_A | q_A
  · exact False.elim (h_inl ⟨u_A, hpA⟩)
  · exact ⟨q_A, Fin.ext hk0, rfl, (hpair.choose_spec.choose_spec.2.2.2.2 q_A hpA).1⟩

/-- The three colors `i₀`, `c_W (vertexSplitProj u)`, and `c_W (vertexSplitProj v)` are pairwise
distinct. -/
theorem card_three_colors {W : Type*} {T : SimpleGraph W} {U : Set W}
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y) :
    #{i₀, c_W (vertexSplitProj u), c_W (vertexSplitProj v)} = 3 := by
  have huv_P : (T.vertexSplit U).Adj u v := adj_of_neighborSet_eq_singleton hu_nbr
  have huv_W : T.Adj (vertexSplitProj u) (vertexSplitProj v) := by
    rw [← vertexSplitProjHom_apply T U u, ← vertexSplitProjHom_apply T U v]
    exact (T.vertexSplitProjHom U).map_rel huv_P
  rw [Finset.card_insert_of_notMem, Finset.card_pair (hc_W_adj huv_W)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(hc_W _).symm, (hc_W _).symm⟩

/-- Choose the `(k - 2)`-th color in `Fin p` avoiding `i₀`, `c_W (vertexSplitProj u)`, and
`c_W (vertexSplitProj v)`. -/
noncomputable def pickColorThree {W : Type*} {T : SimpleGraph W} {U : Set W}
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {k : Fin (p + 1 - 2)} (hk0 : k.1 ≠ 0) (hk1 : k.1 ≠ 1) : Fin p :=
  pickColor {i₀, c_W (vertexSplitProj u), c_W (vertexSplitProj v)} (k.1 - 2) (by
    rw [card_three_colors hu_nbr i₀ c_W hc_W hc_W_adj]; have := k.2; omega)

/-- Any color selected by `pickColorThree` avoids `i₀`, `c_W (vertexSplitProj u)`, and
`c_W (vertexSplitProj v)`. -/
theorem pickColorThree_notMem {W : Type*} {T : SimpleGraph W} {U : Set W}
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {k : Fin (p + 1 - 2)} (hk0 : k.1 ≠ 0) (hk1 : k.1 ≠ 1) :
    pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk0 hk1 ≠ i₀ ∧
    pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk0 hk1 ≠ c_W (vertexSplitProj u) ∧
    pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk0 hk1 ≠ c_W (vertexSplitProj v) := by
  have hnot := pickColor_notMem {i₀, c_W (vertexSplitProj u), c_W (vertexSplitProj v)}
    (k.1 - 2) (by rw [card_three_colors hu_nbr i₀ c_W hc_W hc_W_adj]; have := k.2; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact hnot

/-- Injectivity of `pickColorThree` in the index `k : Fin (p + 1 - 2)` (`k.1 ≠ 0, 1`). -/
theorem pickColorThree_inj {W : Type*} {T : SimpleGraph W} {U : Set W}
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {k₁ k₂ : Fin (p + 1 - 2)} (hk10 : k₁.1 ≠ 0) (hk11 : k₁.1 ≠ 1)
    (hk20 : k₂.1 ≠ 0) (hk21 : k₂.1 ≠ 1)
    (heq : pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk10 hk11 =
      pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk20 hk21) : k₁ = k₂ := by
  have hinj := pickColor_inj {i₀, c_W (vertexSplitProj u), c_W (vertexSplitProj v)}
    (by rw [card_three_colors hu_nbr i₀ c_W hc_W hc_W_adj]; have := k₁.2; omega)
    (by rw [card_three_colors hu_nbr i₀ c_W hc_W hc_W_adj]; have := k₂.2; omega)
    heq
  exact Fin.ext (by omega)

end Papers.arxiv_2206_05162
