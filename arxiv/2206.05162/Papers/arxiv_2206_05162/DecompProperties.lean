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

public import Papers.arxiv_2206_05162.Defs

import Mathlib.Tactic.Ring

/-!
# Decomposition, Vertex-Split, and Boundary Properties for `arXiv:2206.05162`

This module develops structural properties of Simonovits's decomposition family, vertex-split
families, the boundary family $\mathcal{B}(T, p)$, and the extremal blow-up family
$\mathfrak{U}_n(T, p)$ for `arXiv:2206.05162`:

1. **Antisymmetry and minimality in $\mathcal{M}(\mathcal{L})$**: mutual subgraph containment
   between finite simple graphs yields isomorphism (`nonempty_iso_of_isContained_antisymm`),
   existence of minimal decomposable subgraphs (`exists_mem_simonovitsDecompFamily_isContained`),
   and absence of isolated vertices in $\mathcal{M}(\mathcal{L})$
   (`exists_adj_of_mem_simonovitsDecompFamily`).
2. **Vertex-split family $\mathcal{H}(H)$**: isomorphism between full vertex splitting and
   `SimpleGraph.cliqueUnion` (`nonempty_cliqueUnion_iso_vertexSplit_univ`) and containment of
   `singletonFamily H`, `H`, and the matching (`singletonFamily_subset_vertexSplitFamily`,
   `mem_vertexSplitFamily_self`, `mem_vertexSplitFamily_matching`).
3. **Boundary and extremal families**: $\mathcal{B}(T, p)$-freeness of the edgeless graph on
   $q - 1$ vertices (`familyFree_boundaryFamily_bot`), existence of extremal boundary graphs
   (`exists_isFamilyExtremal_boundaryFamily`), and vertex/edge counts and existence in
   $\mathfrak{U}_n(T, p)$ (`IsInExtremalBlowUpFamily.card_verts`,
   `IsInExtremalBlowUpFamily.ncard_edgeSet`, `IsInExtremalBlowUpFamily.card_edgeFinset`,
   `exists_isInExtremalBlowUpFamily`).
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph

private theorem ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private theorem Iso.ncard_edgeSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private theorem Iso.of_copy_of_card_eq_of_ncard_edgeSet_eq {U₁ U₂ : Type*}
    [Fintype U₁] [Fintype U₂] {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    (f : Copy M₁ M₂) (hcard : Fintype.card U₁ = Fintype.card U₂)
    (hedge : M₁.edgeSet.ncard = M₂.edgeSet.ncard) : Nonempty (M₁ ≃g M₂) := by
  have hbijV : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  let _ : Fintype M₁.edgeSet := Fintype.ofFinite M₁.edgeSet
  let _ : Fintype M₂.edgeSet := Fintype.ofFinite M₂.edgeSet
  have hcardE : Fintype.card M₁.edgeSet = Fintype.card M₂.edgeSet := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hedge]
  have hbijE : Function.Bijective f.mapEdgeSet :=
    (Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr ⟨f.mapEdgeSet.injective, hcardE⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f hbijV, map_rel_iff' := ?_ }⟩
  intro x y
  change M₂.Adj (f x) (f y) ↔ M₁.Adj x y
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_rel hadj⟩
  obtain ⟨⟨e₁, he₁⟩, hfe⟩ := hbijE.2 ⟨s(f x, f y), hadj⟩
  have hout : s((Quot.out e₁).1, (Quot.out e₁).2) = e₁ := Quot.out_eq e₁
  have hadj₁ : M₁.Adj (Quot.out e₁).1 (Quot.out e₁).2 := by
    rw [← mem_edgeSet, hout]; exact he₁
  have hsym : s(f (Quot.out e₁).1, f (Quot.out e₁).2) = s(f x, f y) := by
    have hval := congrArg Subtype.val hfe
    rw [Copy.mapEdgeSet, Function.Embedding.coeFn_mk, Hom.mapEdgeSet_coe] at hval
    change Sym2.map f.toHom e₁ = s(f x, f y) at hval
    rw [← hout] at hval
    exact hval
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (f.injective h1) ▸ (f.injective h2) ▸ hadj₁
  · exact (f.injective h2) ▸ (f.injective h1) ▸ hadj₁.symm

/-! ### 1. Antisymmetry and Minimality in $\mathcal{M}(\mathcal{L})$ -/

/-- Mutual subgraph containment between finite simple graphs implies isomorphism. -/
theorem nonempty_iso_of_isContained_antisymm {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂} (h₁₂ : M₁ ⊑ M₂) (h₂₁ : M₂ ⊑ M₁) :
    Nonempty (M₁ ≃g M₂) := by
  let _ : Fintype U₁ := Fintype.ofFinite U₁
  let _ : Fintype U₂ := Fintype.ofFinite U₂
  obtain ⟨f⟩ := h₁₂
  obtain ⟨g⟩ := h₂₁
  have hcard : Fintype.card U₁ = Fintype.card U₂ :=
    le_antisymm (Fintype.card_le_of_injective f f.injective)
      (Fintype.card_le_of_injective g g.injective)
  have hedge : M₁.edgeSet.ncard = M₂.edgeSet.ncard := by
    simp only [← Nat.card_coe_set_eq]
    exact le_antisymm
      (Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective)
      (Nat.card_le_card_of_injective g.mapEdgeSet g.mapEdgeSet.injective)
  exact Iso.of_copy_of_card_eq_of_ncard_edgeSet_eq f hcard hedge

/-- Every finite graph `M` satisfying `IsDecompEmbeddable ℒ M` contains some member of
`simonovitsDecompFamily ℒ` as a subgraph. -/
theorem exists_mem_simonovitsDecompFamily_isContained {ℒ : GraphFamily} {U : Type*} [Finite U]
    {M : SimpleGraph U} (hM : IsDecompEmbeddable ℒ M) :
    ∃ P ∈ simonovitsDecompFamily ℒ, P.2 ⊑ M := by
  let P₀ := finModelOfFinite M
  have hP₀_emb : IsDecompEmbeddable ℒ P₀.2 :=
    (Iso.isDecompEmbeddable_iff (finModelIso M)).mpr hM
  have hP₀_sub : P₀.2 ⊑ M := (finModelIso M).isContained
  let K : Set ℕ := {k : ℕ | ∃ P : Σ m : ℕ, SimpleGraph (Fin m),
    IsDecompEmbeddable ℒ P.2 ∧ P.2 ⊑ M ∧ P.1 + P.2.edgeSet.ncard = k}
  have hne : K.Nonempty := ⟨P₀.1 + P₀.2.edgeSet.ncard, P₀, hP₀_emb, hP₀_sub, rfl⟩
  obtain ⟨P, hP_emb, hP_sub, hP_card⟩ := Nat.sInf_mem hne
  refine ⟨P, mem_simonovitsDecompFamily_iff.mpr ⟨hP_emb, ?_⟩, hP_sub⟩
  intro m' M' hM'_emb hM'P
  have hle_sum : P.1 + P.2.edgeSet.ncard ≤ m' + M'.edgeSet.ncard := by
    rw [hP_card]
    exact Nat.sInf_le ⟨⟨m', M'⟩, hM'_emb, hM'P.trans hP_sub, rfl⟩
  obtain ⟨f⟩ := hM'P
  have hm' : m' ≤ P.1 := by
    simpa using Fintype.card_le_of_injective f f.injective
  have he' : M'.edgeSet.ncard ≤ P.2.edgeSet.ncard := by
    simp only [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective
  have hcard : Fintype.card (Fin m') = Fintype.card (Fin P.1) := by simp; omega
  have hedge : M'.edgeSet.ncard = P.2.edgeSet.ncard := by omega
  obtain ⟨e⟩ := Iso.of_copy_of_card_eq_of_ncard_edgeSet_eq f hcard hedge
  exact e.symm.isContained

/-- No member of `simonovitsDecompFamily ℒ` has isolated vertices. -/
theorem exists_adj_of_mem_simonovitsDecompFamily {ℒ : GraphFamily}
    {P : Σ m : ℕ, SimpleGraph (Fin m)} (hP : P ∈ simonovitsDecompFamily ℒ) (x : Fin P.1) :
    ∃ y : Fin P.1, P.2.Adj x y := by
  rw [mem_simonovitsDecompFamily_iff] at hP
  by_contra! hx
  let S : Set (Fin P.1) := {z : Fin P.1 | z ≠ x}
  have hS_ncard : S.ncard = P.1 - 1 := by
    have hsum : ({x} : Set (Fin P.1)).ncard + ({x}ᶜ : Set (Fin P.1)).ncard = P.1 := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsing : ({x} : Set (Fin P.1)).ncard = 1 := Set.ncard_singleton x
    have hSc : S = {x}ᶜ := rfl
    rw [hSc]
    omega
  let eS : Fin (P.1 - 1) ≃ S :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; exact hS_ncard)).symm
  let M' : SimpleGraph (Fin (P.1 - 1)) := (P.2.induce S).comap eS
  let isoInd : M' ≃g P.2.induce S := { toEquiv := eS, map_rel_iff' := Iff.rfl }
  have hM'_sub_P : M' ⊑ P.2 := isoInd.isContained.trans ⟨Copy.induce P.2 S⟩
  have hP_sub_sum : P.2 ⊑ M' ⊕g (⊥ : SimpleGraph (Fin 1)) := by
    let g : Fin P.1 → Fin (P.1 - 1) ⊕ Fin 1 :=
      fun z ↦ if hz : z = x then .inr 0 else .inl (eS.symm ⟨z, hz⟩)
    refine ⟨{
      toHom := {
        toFun := g
        map_rel' := fun {z₁ z₂} hadj ↦ by
          have hz₁ : z₁ ≠ x := fun h ↦ hx z₂ (h ▸ hadj)
          have hz₂ : z₂ ≠ x := fun h ↦ hx z₁ (h ▸ hadj.symm)
          dsimp only [g]
          simp only [hz₁, hz₂, ↓reduceDIte, sum_adj_inl]
          change (P.2.induce S).Adj (eS (eS.symm ⟨z₁, hz₁⟩)) (eS (eS.symm ⟨z₂, hz₂⟩))
          simp [hadj] }
      injective' := fun z₁ z₂ h ↦ by
        change g z₁ = g z₂ at h
        by_cases hz₁ : z₁ = x <;> by_cases hz₂ : z₂ = x
        · exact hz₁.trans hz₂.symm
        · dsimp only [g] at h
          simp only [hz₁, hz₂, ↓reduceDIte] at h
          cases h
        · dsimp only [g] at h
          simp only [hz₁, hz₂, ↓reduceDIte] at h
          cases h
        · dsimp only [g] at h
          simp only [hz₁, hz₂, ↓reduceDIte] at h
          exact congrArg Subtype.val (eS.symm.injective (Sum.inl.inj h)) }⟩
  have hM'_emb : IsDecompEmbeddable ℒ M' := by
    obtain ⟨t, v, L, hL, hL_cont⟩ := isDecompEmbeddable_iff.mp hP.1
    let isoBot : (⊥ : SimpleGraph (Fin 1)) ⊕g (⊥ : SimpleGraph (Fin v)) ≃g
        (⊥ : SimpleGraph (Fin (1 + v))) :=
      { toEquiv := finSumFinEquiv
        map_rel_iff' := by
          intro a b
          cases a <;> cases b <;> simp }
    have hsum_cont : P.2 ⊕g (⊥ : SimpleGraph (Fin v)) ⊑
        M' ⊕g (⊥ : SimpleGraph (Fin (1 + v))) :=
      (IsContained.sum hP_sub_sum IsContained.rfl).trans
        (Iso.sumAssoc.isContained.trans (Iso.sumCongr Iso.refl isoBot).isContained)
    exact isDecompEmbeddable_iff.mpr
      ⟨t, 1 + v, L, hL, hL_cont.trans (IsContained.join hsum_cont IsContained.rfl)⟩
  obtain ⟨f⟩ := hP.2 M' hM'_emb hM'_sub_P
  have hcard_le : P.1 ≤ P.1 - 1 := by
    simpa using Fintype.card_le_of_injective f f.injective
  have hx_lt : x.1 < P.1 := x.2
  omega

/-! ### 2. Vertex-Split Family $\mathcal{H}(H)$ -/

/-- Full vertex splitting `H.vertexSplit Set.univ` of any finite graph `H` is isomorphic to the
matching `cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2)`. -/
theorem nonempty_cliqueUnion_iso_vertexSplit_univ {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    Nonempty (cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2) ≃g H.vertexSplit Set.univ) := by
  let t : ℕ := H.edgeSet.ncard
  let eEquiv : Fin t ≃ H.edgeSet :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq H.edgeSet)).symm
  have hout : ∀ e : H.edgeSet,
      s((Quot.out (e : Sym2 W)).1, (Quot.out (e : Sym2 W)).2) = (e : Sym2 W) :=
    fun e ↦ Quot.out_eq (e : Sym2 W)
  let ep : H.edgeSet → Bool → W := fun e b ↦
    if b then (Quot.out (e : Sym2 W)).2 else (Quot.out (e : Sym2 W)).1
  have hep_adj : ∀ e : H.edgeSet, H.Adj (ep e false) (ep e true) := fun e ↦ by
    change H.Adj (Quot.out (e : Sym2 W)).1 (Quot.out (e : Sym2 W)).2
    rw [← mem_edgeSet, hout e]
    exact e.2
  have hep_mem : ∀ (e : H.edgeSet) (b : Bool), ep e b ∈ (e : Sym2 W) := fun e b ↦ by
    rw [← hout e]
    cases b <;> simp [ep]
  let φ : (Σ _ : Fin t, Fin 2) → VertexSplitVert H Set.univ := fun x ↦
    .inr ⟨(ep (eEquiv x.1) (decide (x.2.1 = 1)), eEquiv x.1), ⟨Set.mem_univ _, hep_mem _ _⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ hij
      rcases Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hij)) with ⟨hep_eq, he_eq⟩
      obtain rfl : i = j := eEquiv.injective he_eq
      dsimp only at hep_eq
      have hne_ep : ep (eEquiv i) false ≠ ep (eEquiv i) true := (hep_adj (eEquiv i)).ne
      have hab : a = b := by
        by_cases ha : a.1 = 1 <;> by_cases hb : b.1 = 1 <;>
          simp only [ha, hb, decide_true, decide_false] at hep_eq
        · exact Fin.ext (by omega)
        · exact False.elim (hne_ep hep_eq.symm)
        · exact False.elim (hne_ep hep_eq)
        · exact Fin.ext (by omega)
      subst hab
      rfl
    · rintro (⟨v, hv⟩ | ⟨⟨w, e⟩, _, hw_mem⟩)
      · exact False.elim (hv (Set.mem_univ v))
      · have hw_cases : w = ep e false ∨ w = ep e true := by
          rw [← hout e, Sym2.mem_iff] at hw_mem
          exact hw_mem
        rcases hw_cases with rfl | rfl
        · refine ⟨⟨eEquiv.symm e, 0⟩, ?_⟩
          simp [φ]
        · refine ⟨⟨eEquiv.symm e, 1⟩, ?_⟩
          simp [φ]
  refine ⟨{ toEquiv := Equiv.ofBijective φ hbij, map_rel_iff' := ?_ }⟩
  rintro ⟨i, a⟩ ⟨j, b⟩
  change (H.vertexSplit Set.univ).Adj (φ ⟨i, a⟩) (φ ⟨j, b⟩) ↔
    (cliqueUnion (fun _ : Fin t ↦ 2)).Adj ⟨i, a⟩ ⟨j, b⟩
  dsimp only [φ]
  rw [vertexSplit_adj_inr_inr, cliqueUnion_adj, eEquiv.injective.eq_iff]
  dsimp only
  constructor
  · rintro ⟨hij, hne_ep⟩
    refine ⟨?_, hij⟩
    rintro h
    cases h
    exact hne_ep rfl
  · rintro ⟨hne, rfl⟩
    refine ⟨rfl, ?_⟩
    have hne_ep : ep (eEquiv i) false ≠ ep (eEquiv i) true := (hep_adj (eEquiv i)).ne
    have hab : a.1 ≠ b.1 := fun h ↦ hne (congrArg (Sigma.mk i) (Fin.ext h))
    by_cases ha : a.1 = 1 <;> by_cases hb : b.1 = 1
    · omega
    · simp only [ha, hb, decide_true, decide_false]; exact hne_ep.symm
    · simp only [ha, hb, decide_true, decide_false]; exact hne_ep
    · omega

/-- Every representative in `singletonFamily H` belongs to `vertexSplitFamily H` via `U = ∅`. -/
theorem singletonFamily_subset_vertexSplitFamily {W : Type*} (H : SimpleGraph W) :
    singletonFamily H ⊆ vertexSplitFamily H := by
  intro P hP
  obtain ⟨e⟩ := mem_singletonFamily_iff.mp hP
  exact mem_vertexSplitFamily_iff.mpr ⟨∅, ⟨e.trans H.vertexSplitEmptyIso.symm⟩⟩

/-- A graph `H : SimpleGraph (Fin m)` belongs to its own `vertexSplitFamily H` via `U = ∅`. -/
theorem mem_vertexSplitFamily_self {m : ℕ} (H : SimpleGraph (Fin m)) :
    ⟨m, H⟩ ∈ vertexSplitFamily H :=
  singletonFamily_subset_vertexSplitFamily H (mem_singletonFamily_iff.mpr ⟨Iso.refl⟩)

/-- For any finite graph `H`, the matching `cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2)`
belongs to `vertexSplitFamily H` via `U = Set.univ`. -/
theorem mem_vertexSplitFamily_matching {W : Type*} [Finite W] (H : SimpleGraph W) :
    finModelOfFinite (cliqueUnion (fun _ : Fin H.edgeSet.ncard ↦ 2)) ∈ vertexSplitFamily H := by
  obtain ⟨e⟩ := nonempty_cliqueUnion_iso_vertexSplit_univ H
  exact mem_vertexSplitFamily_iff.mpr ⟨Set.univ, ⟨(finModelIso _).trans e⟩⟩

/-! ### 3. Boundary Family $\mathcal{B}(T, p)$ and Extremal Blow-Up Family $\mathfrak{U}_n(T, p)$ -/

/-- Whenever `1 ≤ treeBlowUpParamQ T p`, the edgeless graph on `Fin (treeBlowUpParamQ T p - 1)`
is `boundaryFamily T p`-free. -/
theorem familyFree_boundaryFamily_bot {W : Type*} (T : SimpleGraph W) (p : ℕ)
    (hq : 1 ≤ treeBlowUpParamQ T p) :
    FamilyFree (boundaryFamily T p)
      (⊥ : SimpleGraph (Fin (treeBlowUpParamQ T p - 1))) := by
  rw [familyFree_iff, boundaryFamily_def]
  split_ifs with hex
  · rintro B ⟨P, hP, A, hcov, hAncard, ⟨e⟩⟩ ⟨f⟩
    let g : Copy (P.2.induce A) (⊥ : SimpleGraph (Fin (treeBlowUpParamQ T p - 1))) :=
      f.comp e.symm.toCopy
    have hind : P.2.IsIndepSet A := by
      intro u hu v hv _ hadj
      exact g.toHom.map_rel (show (P.2.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
    have hIC : IsIndepVertexCover P.2 A := isIndepVertexCover_iff.mpr ⟨hind, hcov⟩
    have hbip : P.2.IsBipartite := isBipartite_iff_exists_isIndepVertexCover.mpr ⟨A, hIC⟩
    have hq_le : treeBlowUpParamQ T p ≤ P.2.indepCoveringNumber := by
      rw [treeBlowUpParamQ_def]
      exact familyIndepCoverNum_le_of_mem hP hbip
    have hind_le : P.2.indepCoveringNumber ≤ A.ncard := hIC.indepCoveringNumber_le
    omega
  · rintro B hB ⟨f⟩
    obtain ⟨e⟩ := mem_singletonFamily_iff.mp hB
    let g : Copy (completeGraph (Fin (treeBlowUpParamQ T p)))
        (⊥ : SimpleGraph (Fin (treeBlowUpParamQ T p - 1))) :=
      f.comp e.symm.toCopy
    have hcard_le : treeBlowUpParamQ T p ≤ treeBlowUpParamQ T p - 1 := by
      simpa using Fintype.card_le_of_injective g g.injective
    omega

/-- Whenever `1 ≤ treeBlowUpParamQ T p`, there exists an extremal graph
`Q : SimpleGraph (Fin (treeBlowUpParamQ T p - 1))` for `boundaryFamily T p`. -/
theorem exists_isFamilyExtremal_boundaryFamily {W : Type*} (T : SimpleGraph W) (p : ℕ)
    (hq : 1 ≤ treeBlowUpParamQ T p) :
    ∃ Q : SimpleGraph (Fin (treeBlowUpParamQ T p - 1)),
      IsFamilyExtremal (boundaryFamily T p) Q := by
  obtain ⟨Q, inst, hQ, hcard⟩ :=
    exists_familyFree_card_edgeFinset_eq ⟨⊥, familyFree_boundaryFamily_bot T p hq⟩
  refine ⟨Q, (isFamilyExtremal_iff_card_edgeFinset (G := Q)).mpr ⟨hQ, ?_⟩⟩
  simpa using hcard

/-- Every finite graph `G` satisfying `IsInExtremalBlowUpFamily T p n G` has `n` vertices. -/
theorem IsInExtremalBlowUpFamily.card_verts {W : Type*} {T : SimpleGraph W} {p n : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsInExtremalBlowUpFamily T p n G) : Fintype.card V = n := by
  obtain ⟨hq, Q, _, ⟨e⟩⟩ := isInExtremalBlowUpFamily_iff.mp hG
  rw [Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Exact `edgeSet.ncard` of any graph in $\mathfrak{U}_n(T, p)$. -/
theorem IsInExtremalBlowUpFamily.ncard_edgeSet {W : Type*} {T : SimpleGraph W} {p n : ℕ}
    {V : Type*} {G : SimpleGraph V}
    (hG : IsInExtremalBlowUpFamily T p n G) :
    G.edgeSet.ncard =
      turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) := by
  obtain ⟨_, Q, hQ, ⟨e⟩⟩ := isInExtremalBlowUpFamily_iff.mp hG
  rw [isFamilyExtremal_iff] at hQ
  let _ : DecidableRel Q.Adj := Classical.decRel Q.Adj
  rw [Iso.ncard_edgeSet_eq e, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_join,
    ← ncard_edgeSet_eq_card_edgeFinset Q, hQ.2, Fintype.card_fin, Fintype.card_fin,
    turanIndepEdgeCount_def, turanNumber]
  ring

/-- Exact `G.edgeFinset.card` of any finite graph in $\mathfrak{U}_n(T, p)$:
$h'(n, p, q) + \mathrm{ex}(q - 1, \mathcal{B})$. -/
theorem IsInExtremalBlowUpFamily.card_edgeFinset {W : Type*} {T : SimpleGraph W} {p n : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsInExtremalBlowUpFamily T p n G) :
    G.edgeFinset.card =
      turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) := by
  rw [← ncard_edgeSet_eq_card_edgeFinset]
  exact hG.ncard_edgeSet

/-- Whenever `1 ≤ treeBlowUpParamQ T p` and `treeBlowUpParamQ T p - 1 ≤ n`, there exists a graph
`H : SimpleGraph (Fin n)` belonging to $\mathfrak{U}_n(T, p)$. -/
theorem exists_isInExtremalBlowUpFamily {W : Type*} (T : SimpleGraph W) (p n : ℕ)
    (hq1 : 1 ≤ treeBlowUpParamQ T p) (hqn : treeBlowUpParamQ T p - 1 ≤ n) :
    ∃ H : SimpleGraph (Fin n), IsInExtremalBlowUpFamily T p n H := by
  obtain ⟨Q, hQ⟩ := exists_isFamilyExtremal_boundaryFamily T p hq1
  let q := treeBlowUpParamQ T p
  let J := Q.join (turanGraph (n - (q - 1)) p)
  have hcard : Fintype.card (Fin (q - 1) ⊕ Fin (n - (q - 1))) = n := by simp [q, hqn]
  let eqv : Fin n ≃ Fin (q - 1) ⊕ Fin (n - (q - 1)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨J.comap eqv, isInExtremalBlowUpFamily_iff.mpr
    ⟨hqn, Q, hQ, ⟨{ toEquiv := eqv, map_rel_iff' := Iff.rfl }⟩⟩⟩

end Papers.arxiv_2206_05162
