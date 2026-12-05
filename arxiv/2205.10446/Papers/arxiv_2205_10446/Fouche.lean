module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sławomir Solecki, "Finite Ramsey Theory
   through Category Theory", arXiv:2205.10446, https://arxiv.org/abs/2205.10446. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10446.Basic
public import Papers.arxiv_2205_10446.ConditionFP
public import Papers.arxiv_2205_10446.OrderedTrees
public import Papers.arxiv_2205_10446.ProductRamsey
import Mathlib.Data.Fintype.Card

/-!
# Category of Ordered Trees and Fouché's Ramsey Theorem

This module formalizes the category `𝒯` of finite ordered trees with equal-height
height-preserving embeddings, its top-layer truncation endofunctor `∂*`, frankness and Condition
(FP) for `∂*`, and Fouché's Ramsey theorem for finite ordered trees from Sławomir Solecki,
*Finite Ramsey theory through category theory* (`arXiv:2205.10446v1`), proved under standard Lean
axioms:

1. **Local vs. global order preservation**: equivalence `forall_lexLe_iff_immSucc_lexLe` between
   preservation of the lexicographic linear order `≤_T` and preservation of `≤_T` on immediate
   successors `im_S(v)` for injective meet- and height-preserving maps.
2. **Category `CatT` (`FinOrderedTree`) and truncation functor `partialStar` (`∂*`)**: categorical
   structure on `FinOrderedTree` with morphisms `FinTreeHom`, finiteness of hom-types, endofunctor
   `partialStar`, and frankness `isFrank_partialStar`.
3. **Condition (FP) and Ramsey property for `FinOrderedTree`**: `fulfillsFP_partialStar`,
   `fulfillsP_partialStar`, subsingleton hom-images under `(ht(S) - 1)`-fold iteration of
   `partialStar`, pairwise Ramsey degree bound `ramseyDegreePair S T ≤ 1`, and
   `isRamseyCategory_finOrderedTree`.
4. **Fouché's Ramsey theorem for ordered trees**: categorical form `fouche_finOrderedTree`,
   embedding form `fouche_finOrderedTree_emb` across all relative tree heights, universe-polymorphic
   theorem `fouche_ordered_trees` on `OrderedTree.{u}`, and concrete branching-corolla non-vacuity
   witnesses (`nontrivial_corolla_two_three_hom`, `ramseyDegreePair_corolla_two_three`).

## Main declarations

- `Papers.«arxiv-2205.10446».forall_lexLe_iff_immSucc_lexLe`
- `Papers.«arxiv-2205.10446».CatT`
- `Papers.«arxiv-2205.10446».partialStar`
- `Papers.«arxiv-2205.10446».isFrank_partialStar`
- `Papers.«arxiv-2205.10446».fulfillsFP_partialStar`
- `Papers.«arxiv-2205.10446».fulfillsP_partialStar`
- `Papers.«arxiv-2205.10446».encard_functorHomImage_iter_partialStar_pred_le_one`
- `Papers.«arxiv-2205.10446».ramseyDegreePair_finOrderedTree_le_one`
- `Papers.«arxiv-2205.10446».isRamseyCategory_finOrderedTree`
- `Papers.«arxiv-2205.10446».fouche_finOrderedTree`
- `Papers.«arxiv-2205.10446».fouche_finOrderedTree_emb`
- `Papers.«arxiv-2205.10446».fouche_ordered_trees`
- `Papers.«arxiv-2205.10446».nontrivial_corolla_two_three_hom`
- `Papers.«arxiv-2205.10446».ramseyDegreePair_corolla_two_three`

## Source correspondence

- Section 4.4 (`main.tex:1529–1531`): `forall_lexLe_iff_immSucc_lexLe`.
- Section 4.4 (`main.tex:1552–1571`): `CatT`, `instCategoryFinOrderedTree`, `partialStar`.
- Section 4.4, Lemma 25 (`\label{L:stfr}`, `main.tex:1573–1601`): `isFrank_partialStar`.
- Section 4.4, Proof of Theorem 24 (`main.tex:1605–1674`): `fulfillsFP_partialStar`,
  `fulfillsP_partialStar`, `encard_functorHomImage_iter_partialStar_pred_le_one`,
  `ramseyDegreePair_finOrderedTree_le_one`, `isRamseyCategory_finOrderedTree`.
- Section 4.4, Theorem 24 (`\label{T:fou}`, `main.tex:1542–1549`): `fouche_finOrderedTree`,
  `fouche_finOrderedTree_emb`, `fouche_ordered_trees`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10446

open CategoryTheory

universe u u₁ u₂

/-! ### 1. Local vs. Global Lexicographic Order Preservation -/

section LocalOrderPreservation

/-- For an injective map `f : S → T` between ordered trees preserving `treeMeet` and `nodeHeight`,
global preservation of the lexicographic linear order `lexLe` is equivalent to preservation of
`lexLe` on immediate successors of each node `v : S`. -/
theorem forall_lexLe_iff_immSucc_lexLe {S : OrderedTree.{u₁}} {T : OrderedTree.{u₂}} {f : S → T}
    (hinj : Function.Injective f) (hmeet : ∀ v w : S, f (treeMeet v w) = treeMeet (f v) (f w))
    (hht : ∀ v : S, nodeHeight (f v) = nodeHeight v) :
    (∀ v w : S, lexLe S v w → lexLe T (f v) (f w)) ↔
      ∀ (v w₁ w₂ : S), v ⋖ w₁ → v ⋖ w₂ → lexLe S w₁ w₂ → lexLe T (f w₁) (f w₂) := by
  rw [map_lexLe_iff_immSucc hinj hmeet hht]
  exact ⟨fun h v w₁ w₂ hc₁ hc₂ hle ↦ h v ⟨w₁, hc₁⟩ ⟨w₂, hc₂⟩ hle,
    fun h v w₁ w₂ hle ↦ h v w₁.1 w₂.1 w₁.2 w₂.2 hle⟩

end LocalOrderPreservation

/-! ### 2. Category `𝒯` (`FinOrderedTree`) and Truncation Endofunctor `∂*` (`partialStar`) -/

section CategoryAndFrankness

/-- Category instance on `FinOrderedTree`, whose morphisms `S ⟶ T` are height-preserving embeddings
`FinTreeHom S T` between trees of equal height, with diagrammatic composition `f ≫ g = g.comp f`. -/
instance instCategoryFinOrderedTree : Category FinOrderedTree where
  Hom := FinTreeHom
  id := FinTreeHom.id
  comp f g := g.comp f
  id_comp f := FinTreeHom.comp_id f
  comp_id f := FinTreeHom.id_comp f
  assoc f g h := (FinTreeHom.comp_assoc h g f).symm

/-- Type alias `𝒯` (`CatT`) for the category `FinOrderedTree` of finite ordered trees. -/
abbrev CatT : Type := FinOrderedTree

/-- Every hom-type `S ⟶ T` in `FinOrderedTree` is finite. -/
instance instFiniteHomFinOrderedTree (S T : FinOrderedTree) : Finite (S ⟶ T) :=
  inferInstanceAs (Finite (FinTreeHom S T))

@[simp]
lemma finOrderedTree_id_emb (T : FinOrderedTree) :
    (𝟙 T : T ⟶ T).emb = HeightPreservingEmbedding.id T.toOrderedTree := rfl

@[simp]
lemma finOrderedTree_comp_emb {R S T : FinOrderedTree} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).emb = g.emb.comp f.emb := rfl

/-- The top-layer truncation endofunctor `∂* : FinOrderedTree ⥤ FinOrderedTree`, mapping a tree `T`
to `T.truncate` (`T*`) and a morphism `f : S ⟶ T` to its restriction `f.truncate : S* ⟶ T*`. -/
noncomputable def partialStar : FinOrderedTree ⥤ FinOrderedTree where
  obj T := T.truncate
  map f := f.truncate
  map_id T := FinTreeHom.truncate_id T
  map_comp f g := FinTreeHom.truncate_comp g f

lemma partialStar_def :
    partialStar =
      { obj := FinOrderedTree.truncate
        map := FinTreeHom.truncate
        map_id := FinTreeHom.truncate_id
        map_comp := fun f g ↦ FinTreeHom.truncate_comp g f } := rfl

@[simp, grind =]
lemma partialStar_obj (T : FinOrderedTree) : partialStar.obj T = T.truncate := rfl

@[simp, grind =]
lemma partialStar_map {S T : FinOrderedTree} (f : S ⟶ T) : partialStar.map f = f.truncate := rfl

private lemma nonempty_topLeaf (A : FinOrderedTree) : Nonempty A.TopLeaf :=
  let ⟨w, hw⟩ := exists_nodeHeight_eq_treeHeight A.toOrderedTree
  ⟨⟨w, hw⟩⟩

private lemma nodeHeight_eq_one_of_height_eq_one {A : FinOrderedTree} (hA : A.height = 1)
    (x : A.toOrderedTree) : nodeHeight x = 1 :=
  le_antisymm ((nodeHeight_le_treeHeight x).trans hA.le) (one_le_nodeHeight x)

/-- Unique morphism `S ⟶ T` between two height-`1` finite ordered trees. -/
private noncomputable def homOfHeightEqOne {S T : FinOrderedTree} (hS : S.height = 1)
    (hT : T.height = 1) : S ⟶ T :=
  have : Subsingleton S.toOrderedTree := (subsingleton_iff_treeHeight_eq_one _).mpr hS
  let b₀ : T.toOrderedTree := Classical.arbitrary T.toOrderedTree
  ⟨hS.trans hT.symm,
    ⟨fun _ ↦ b₀,
      fun x y _ ↦ Subsingleton.elim x y,
      fun _ _ _ ↦ lexLe_refl _ b₀,
      fun _ _ ↦ (treeMeet_self b₀).symm,
      fun x ↦ (nodeHeight_eq_one_of_height_eq_one hT b₀).trans
        (nodeHeight_eq_one_of_height_eq_one hS x).symm⟩⟩

/-- The truncation endofunctor `partialStar` (`∂*`) on `FinOrderedTree` is frank. -/
theorem isFrank_partialStar : IsFrank partialStar := by
  rw [isFrank_iff]
  intro S T'
  by_cases h11 : S.height = 1 ∧ T'.height = 1
  · refine ⟨T', T'.truncate_of_height_le_one h11.2.le, fun f' ↦ ?_⟩
    have hS_tr : S.truncate.height = 1 := by simp [h11.1]
    exact ⟨homOfHeightEqOne h11.1 h11.2,
      @Subsingleton.elim (S.truncate ⟶ T'.truncate)
        (FinTreeHom.subsingleton_of_height_eq_one (Or.inl hS_tr)) _ _⟩
  · by_cases hsucc : S.height = T'.height + 1
    · let m : ℕ := max 1 S.branching
      have hm_br : S.branching ≤ m := le_max_right 1 S.branching
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by omega)
      obtain ⟨w₀⟩ := nonempty_topLeaf T'
      have hS_gt1 : 1 < S.height := by have := T'.one_le_height; omega
      refine ⟨T'.extendTopLayer (fun _ ↦ m),
        FinOrderedTree.truncate_extendTopLayer T' (fun _ ↦ m) ⟨w₀, hm_pos⟩, fun f' ↦ ?_⟩
      exact FinTreeHom.exists_finTreeHom_lift_extendTopLayer hS_gt1 hm_br hm_pos f'
    · obtain ⟨w₀⟩ := nonempty_topLeaf T'
      have hpos : ∃ _ : T'.TopLeaf, 0 < 1 := ⟨w₀, Nat.zero_lt_one⟩
      have htrunc : (T'.extendTopLayer (fun _ ↦ 1)).truncate = T' :=
        FinOrderedTree.truncate_extendTopLayer T' (fun _ ↦ 1) hpos
      refine ⟨T'.extendTopLayer (fun _ ↦ 1), htrunc, fun f' ↦ False.elim ?_⟩
      have hfeq : S.truncate.height = T'.height := f'.height_eq.trans (congrArg _ htrunc)
      rw [FinOrderedTree.height_truncate] at hfeq
      have := S.one_le_height
      have := T'.one_le_height
      omega

end CategoryAndFrankness

/-! ### 3. Condition (FP) for `∂*` and the Ramsey Category `FinOrderedTree` -/

section ConditionFPForPartialStar

/-- Number of immediate successors in `A` lying above a top-height leaf `v` of `A.truncate`. -/
private noncomputable def truncChildCount (A : FinOrderedTree) (v : A.truncate.TopLeaf) : ℕ :=
  Nat.card (A.TruncChild v)

/-- Canonical sibling-order-preserving bijection `Fin (truncChildCount A v) ≃ A.TruncChild v`. -/
private noncomputable def truncChildEquivFin (A : FinOrderedTree) (v : A.truncate.TopLeaf) :
    Fin (truncChildCount A v) ≃ A.TruncChild v :=
  let W := RelWrap (A.TruncChild v)
  let lo : LinearOrder W := @LinearOrder.lift' W (A.TruncChild v)
    (A.toOrderedTree.immSuccLinearOrder (A.truncateIncl v.1)) RelWrap.val
    (fun _ _ h ↦ congrArg RelWrap.mk h)
  have _ : Finite W := Finite.of_injective RelWrap.val (fun _ _ h ↦ congrArg RelWrap.mk h)
  let finW : Fintype W := Fintype.ofFinite W
  have hcard : (@Finset.univ W finW).card = truncChildCount A v := by
    rw [@Finset.card_univ W finW, ← @Nat.card_eq_fintype_card W finW]
    exact Nat.card_congr ⟨RelWrap.val, RelWrap.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let oIso := @Finset.orderIsoOfFin W lo (@Finset.univ W finW) (truncChildCount A v) hcard
  oIso.toEquiv.trans
    ⟨fun x ↦ x.1.val, fun c ↦ ⟨⟨c⟩, @Finset.mem_univ W finW ⟨c⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma truncChildEquivFin_sibLe_iff (A : FinOrderedTree) (v : A.truncate.TopLeaf)
    (i j : Fin (truncChildCount A v)) :
    A.toOrderedTree.sibLe (truncChildEquivFin A v i) (truncChildEquivFin A v j) ↔ i ≤ j := by
  let W := RelWrap (A.TruncChild v)
  let lo : LinearOrder W := @LinearOrder.lift' W (A.TruncChild v)
    (A.toOrderedTree.immSuccLinearOrder (A.truncateIncl v.1)) RelWrap.val
    (fun _ _ h ↦ congrArg RelWrap.mk h)
  have _ : Finite W := Finite.of_injective RelWrap.val (fun _ _ h ↦ congrArg RelWrap.mk h)
  let finW : Fintype W := Fintype.ofFinite W
  have hcard : (@Finset.univ W finW).card = truncChildCount A v := by
    rw [@Finset.card_univ W finW, ← @Nat.card_eq_fintype_card W finW]
    exact Nat.card_congr ⟨RelWrap.val, RelWrap.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let oIso := @Finset.orderIsoOfFin W lo (@Finset.univ W finW) (truncChildCount A v) hcard
  exact @OrderIso.le_iff_le _ _ _ _ oIso i j

private lemma eqToHom_emb_val {A B : FinOrderedTree} (h : A = B) (x : A.toOrderedTree) :
    FinOrderedTree.Node.val ((eqToHom h : A ⟶ B).emb x) = FinOrderedTree.Node.val x := by
  subst h; rfl

private lemma extendTopLayerTopLeaf_mapTopLeaf_eqToHom {T' : FinOrderedTree}
    {childCount : T'.TopLeaf → ℕ} (hpos : ∃ w, 0 < childCount w) (w : T'.TopLeaf) :
    FinOrderedTree.extendTopLayerTopLeaf hpos
      ((eqToHom (FinOrderedTree.truncate_extendTopLayer T' childCount hpos).symm).mapTopLeaf w) =
      w :=
  Subtype.ext (FinOrderedTree.Node.ext
    (eqToHom_emb_val (FinOrderedTree.truncate_extendTopLayer T' childCount hpos).symm w.1))

private lemma extendTopLayerTopLeaf_comp_eqToHom {S' T' : FinOrderedTree}
    {childCount : T'.TopLeaf → ℕ} (hpos : ∃ w, 0 < childCount w) (f' : S' ⟶ T')
    (v : S'.TopLeaf) :
    FinOrderedTree.extendTopLayerTopLeaf hpos
      ((f' ≫ eqToHom (FinOrderedTree.truncate_extendTopLayer T' childCount hpos).symm).mapTopLeaf
        v) =
      f'.mapTopLeaf v :=
  Subtype.ext (FinOrderedTree.Node.ext
    (eqToHom_emb_val (FinOrderedTree.truncate_extendTopLayer T' childCount hpos).symm
      (f'.emb v.1)))

private lemma extendTopLayerChildEquiv_val_congr (T' : FinOrderedTree)
    (childCount : T'.TopLeaf → ℕ) (hpos : ∃ w, 0 < childCount w)
    {z₁ z₂ : (T'.extendTopLayer childCount).truncate.TopLeaf} (hz : z₁ = z₂)
    {i₁ : Fin (childCount (FinOrderedTree.extendTopLayerTopLeaf hpos z₁))}
    {i₂ : Fin (childCount (FinOrderedTree.extendTopLayerTopLeaf hpos z₂))}
    (hi : i₁.1 = i₂.1) :
    (FinOrderedTree.extendTopLayerChildEquiv T' childCount hpos z₁ i₁).1 =
      (FinOrderedTree.extendTopLayerChildEquiv T' childCount hpos z₂ i₂).1 := by
  subst hz
  obtain rfl : i₁ = i₂ := Fin.ext hi
  rfl

/-- Strictly monotone `Fin a → Fin b` embedding induced by a subset `s ⊆ Finset.range b` of
cardinality `a`. -/
private noncomputable def finEmbOfSubsetRange {a b : ℕ} (s : Finset ℕ)
    (hs_sub : s ⊆ Finset.range b) (hs_card : s.card = a) (j : Fin a) : Fin b :=
  ⟨s.orderEmbOfFin hs_card j,
    Finset.mem_range.mp (hs_sub (Finset.orderEmbOfFin_mem s hs_card j))⟩

private lemma strictMono_finEmbOfSubsetRange {a b : ℕ} (s : Finset ℕ)
    (hs_sub : s ⊆ Finset.range b) (hs_card : s.card = a) :
    StrictMono (finEmbOfSubsetRange s hs_sub hs_card) :=
  fun _ _ hlt ↦ (s.orderEmbOfFin hs_card).strictMono hlt

private lemma finEmbOfSubsetRange_val_congr {l : ℕ} {m n : Fin l → ℕ}
    (F : ∀ i : Fin l, { s : Finset ℕ // s ⊆ Finset.range (n i) ∧ s.card = m i })
    {i₁ i₂ : Fin l} (hi : i₁ = i₂) (u₁ : Fin (m i₁)) (u₂ : Fin (m i₂)) (hu : u₁.1 = u₂.1) :
    (finEmbOfSubsetRange (F i₁).1 (F i₁).2.1 (F i₁).2.2 u₁).1 =
      (finEmbOfSubsetRange (F i₂).1 (F i₂).2.1 (F i₂).2.2 u₂).1 := by
  subst hi
  obtain rfl : u₁ = u₂ := Fin.ext hu
  rfl

/-- Condition (FP) for `partialStar` at equal-height trees `S, T` of height strictly greater than
`1`. -/
private theorem fulfillsFPAtPair_partialStar_of_one_lt {S T : FinOrderedTree} (hS : 1 < S.height)
    (hST : S.height = T.height) : FulfillsFPAtPair partialStar S T := by
  have hT : 1 < T.height := hST ▸ hS
  rw [fulfillsFPAtPair_iff]
  intro r s _ hs_ne _
  classical
  let f' : S.truncate ⟶ T.truncate := hs_ne.some
  have hf'_mem : f' ∈ s := hs_ne.some_mem
  let finLeaf : Fintype S.truncate.TopLeaf := Fintype.ofFinite S.truncate.TopLeaf
  let l : ℕ := @Fintype.card S.truncate.TopLeaf finLeaf
  let eLeaf : Fin l ≃ S.truncate.TopLeaf := (@Fintype.equivFin S.truncate.TopLeaf finLeaf).symm
  have hinj_leaf : Function.Injective (fun i : Fin l ↦ f'.mapTopLeaf (eLeaf i)) :=
    fun i₁ i₂ heq ↦ eLeaf.injective (Subtype.ext (f'.emb.injective (congrArg Subtype.val heq)))
  let k : Fin l → ℕ := fun i ↦ truncChildCount S (eLeaf i)
  let p : Fin l → ℕ := fun i ↦ truncChildCount T (f'.mapTopLeaf (eLeaf i))
  obtain ⟨q, hq_pos, hq_ramsey⟩ := product_ramsey_finset_pos r l k p
  let childCount : T.truncate.TopLeaf → ℕ := fun w ↦
    if hw : ∃ i : Fin l, f'.mapTopLeaf (eLeaf i) = w then q hw.choose
    else max 1 (truncChildCount T w)
  have hchild_eq : ∀ i : Fin l, childCount (f'.mapTopLeaf (eLeaf i)) = q i := fun i ↦ by
    have hw : ∃ j : Fin l, f'.mapTopLeaf (eLeaf j) = f'.mapTopLeaf (eLeaf i) := ⟨i, rfl⟩
    simp only [childCount, hw, ↓reduceDIte]
    exact congrArg q (hinj_leaf hw.choose_spec)
  have hchild_pos_all : ∀ w : T.truncate.TopLeaf, 0 < childCount w := fun w ↦ by
    dsimp only [childCount]
    split_ifs with hw
    · have := hq_pos hw.choose; omega
    · omega
  have hchild_ge_T : ∀ w : T.truncate.TopLeaf, truncChildCount T w ≤ childCount w := fun w ↦ by
    dsimp only [childCount]
    split_ifs with hw
    · have h1 := hq_pos hw.choose
      have h2 : p hw.choose = truncChildCount T w := by dsimp [p]; rw [hw.choose_spec]
      omega
    · exact le_max_right 1 _
  obtain ⟨w₀⟩ := nonempty_topLeaf T.truncate
  have hpos : ∃ w : T.truncate.TopLeaf, 0 < childCount w := ⟨w₀, hchild_pos_all w₀⟩
  let V : FinOrderedTree := T.truncate.extendTopLayer childCount
  have hV_trunc : V.truncate = T.truncate :=
    FinOrderedTree.truncate_extendTopLayer T.truncate childCount hpos
  have hV_ht : V.height = T.height := by
    rw [FinOrderedTree.height_extendTopLayer T.truncate childCount hpos,
      T.height_truncate_of_one_lt hT]
    omega
  have hSV_ht : S.height = V.height := hST.trans hV_ht.symm
  let g' : T.truncate ⟶ V.truncate := eqToHom hV_trunc.symm
  let f'' : S.truncate ⟶ V.truncate := f' ≫ g'
  -- Baseline lift witnessing `g' ∈ functorHomImage partialStar T V`.
  let ψ₀ : FinTreeHom.ChildLift g' := fun w d ↦
    let hw_eq : FinOrderedTree.extendTopLayerTopLeaf hpos (g'.mapTopLeaf w) = w :=
      extendTopLayerTopLeaf_mapTopLeaf_eqToHom hpos w
    let hle : truncChildCount T w ≤
        childCount (FinOrderedTree.extendTopLayerTopLeaf hpos (g'.mapTopLeaf w)) :=
      hw_eq.symm ▸ hchild_ge_T w
    FinOrderedTree.extendTopLayerChildEquiv T.truncate childCount hpos (g'.mapTopLeaf w)
      (Fin.castLE hle ((truncChildEquivFin T w).symm d))
  have hψ₀_inj : ∀ w, Function.Injective (ψ₀ w) := fun w _ _ h ↦
    (truncChildEquivFin T w).symm.injective
      (Fin.castLE_injective _ ((FinOrderedTree.extendTopLayerChildEquiv _ _ _ _).injective h))
  have hψ₀_sib : ∀ w (d₁ d₂ : T.TruncChild w), T.toOrderedTree.sibLe d₁ d₂ →
      V.toOrderedTree.sibLe (ψ₀ w d₁) (ψ₀ w d₂) := fun w d₁ d₂ hs ↦ by
    rw [FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff]
    exact (truncChildEquivFin_sibLe_iff T w _ _).mp (by simpa using hs)
  have hg'_img : g' ∈ functorHomImage partialStar T V :=
    ⟨FinTreeHom.liftFromTruncate hT hV_ht.symm g' ψ₀ hψ₀_inj hψ₀_sib,
      FinTreeHom.liftFromTruncate_truncate hT hV_ht.symm g' ψ₀ hψ₀_inj hψ₀_sib⟩
  refine ⟨V, f', g', hf'_mem, hg'_img, fun χ ↦ ?_⟩
  -- Build `f_a : S ⟶ V` for each tuple `a` of subsets `a_i ⊆ range (q_i)` with `|a_i| = k_i`.
  let TupK := ∀ i : Fin l, { s : Finset ℕ // s ⊆ Finset.range (q i) ∧ s.card = k i }
  let φ_of (a : TupK) : FinTreeHom.ChildLift f'' := fun v c ↦
    let i : Fin l := eLeaf.symm v
    have hk_v : truncChildCount S v = k i := by dsimp [k, i]; rw [eLeaf.apply_symm_apply]
    have hq_v : q i = childCount (FinOrderedTree.extendTopLayerTopLeaf hpos (f''.mapTopLeaf v)) :=
      by
        rw [extendTopLayerTopLeaf_comp_eqToHom hpos f' v]
        simpa [i, eLeaf.apply_symm_apply] using (hchild_eq i).symm
    let idxS : Fin (k i) := Fin.cast hk_v ((truncChildEquivFin S v).symm c)
    let idxQ : Fin (q i) := finEmbOfSubsetRange (a i).1 (a i).2.1 (a i).2.2 idxS
    FinOrderedTree.extendTopLayerChildEquiv T.truncate childCount hpos (f''.mapTopLeaf v)
      (Fin.cast hq_v idxQ)
  have hφ_inj : ∀ (a : TupK) v, Function.Injective (φ_of a v) := fun a v _ _ h ↦ by
    have h1 := (FinOrderedTree.extendTopLayerChildEquiv T.truncate childCount hpos
      (f''.mapTopLeaf v)).injective h
    have h2 := (strictMono_finEmbOfSubsetRange _ _ _).injective
      (Fin.ext (by simpa using congrArg Fin.val h1))
    exact (truncChildEquivFin S v).symm.injective
      (Fin.ext (by simpa using congrArg Fin.val h2))
  have hφ_sib : ∀ (a : TupK) v (c₁ c₂ : S.TruncChild v),
      S.toOrderedTree.sibLe c₁ c₂ → V.toOrderedTree.sibLe (φ_of a v c₁) (φ_of a v c₂) :=
    fun a v c₁ c₂ hs ↦ by
      dsimp only [φ_of]
      rw [FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff]
      have hleS : (truncChildEquivFin S v).symm c₁ ≤ (truncChildEquivFin S v).symm c₂ :=
        (truncChildEquivFin_sibLe_iff S v _ _).mp (by simpa using hs)
      rw [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast, ← Fin.le_iff_val_le_val]
      apply (strictMono_finEmbOfSubsetRange _ _ _).monotone
      rwa [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast, ← Fin.le_iff_val_le_val]
  let fOf (a : TupK) : S ⟶ V :=
    FinTreeHom.liftFromTruncate hS hSV_ht f'' (φ_of a) (hφ_inj a) (hφ_sib a)
  obtain ⟨b, hb_mono⟩ := hq_ramsey (fun i ↦ Finset.range (q i)) (fun i ↦ Finset.card_range (q i))
    (fun a ↦ χ (fOf a))
  -- Build `g : T ⟶ V` from the monochromatic tuple `b` (`|b_i| = p_i`).
  let ψ : FinTreeHom.ChildLift g' := fun w d ↦
    if hw : ∃ i : Fin l, f'.mapTopLeaf (eLeaf i) = w then
      let i := hw.choose
      have hp_w : truncChildCount T w = p i := by dsimp [p, i]; rw [hw.choose_spec]
      have hq_w : q i =
          childCount (FinOrderedTree.extendTopLayerTopLeaf hpos (g'.mapTopLeaf w)) := by
        rw [extendTopLayerTopLeaf_mapTopLeaf_eqToHom hpos w, ← hw.choose_spec, hchild_eq i]
      let idxP : Fin (p i) := Fin.cast hp_w ((truncChildEquivFin T w).symm d)
      let idxQ : Fin (q i) := finEmbOfSubsetRange (b i).1 (b i).2.1 (b i).2.2 idxP
      FinOrderedTree.extendTopLayerChildEquiv T.truncate childCount hpos (g'.mapTopLeaf w)
        (Fin.cast hq_w idxQ)
    else
      ψ₀ w d
  have hψ_inj : ∀ w, Function.Injective (ψ w) := fun w d₁ d₂ h ↦ by
    dsimp only [ψ] at h
    split_ifs at h with hw
    · have h1 := (FinOrderedTree.extendTopLayerChildEquiv T.truncate childCount hpos
        (g'.mapTopLeaf w)).injective h
      have h2 := (strictMono_finEmbOfSubsetRange _ _ _).injective
        (Fin.ext (by simpa using congrArg Fin.val h1))
      exact (truncChildEquivFin T w).symm.injective
        (Fin.ext (by simpa using congrArg Fin.val h2))
    · exact hψ₀_inj w h
  have hψ_sib : ∀ w (d₁ d₂ : T.TruncChild w),
      T.toOrderedTree.sibLe d₁ d₂ → V.toOrderedTree.sibLe (ψ w d₁) (ψ w d₂) := fun w d₁ d₂ hs ↦ by
    dsimp only [ψ]
    split_ifs with hw
    · rw [FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff]
      have hleT : (truncChildEquivFin T w).symm d₁ ≤ (truncChildEquivFin T w).symm d₂ :=
        (truncChildEquivFin_sibLe_iff T w _ _).mp (by simpa using hs)
      rw [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast, ← Fin.le_iff_val_le_val]
      apply (strictMono_finEmbOfSubsetRange _ _ _).monotone
      rwa [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast, ← Fin.le_iff_val_le_val]
    · exact hψ₀_sib w d₁ d₂ hs
  let g : T ⟶ V := FinTreeHom.liftFromTruncate hT hV_ht.symm g' ψ hψ_inj hψ_sib
  have hg_trunc : partialStar.map g = g' :=
    FinTreeHom.liftFromTruncate_truncate hT hV_ht.symm g' ψ hψ_inj hψ_sib
  -- Show that every `f ∈ homFiber partialStar S T f'` satisfies `f ≫ g = fOf a` for some `a ⊆ b`.
  have hfactor : ∀ f ∈ homFiber partialStar S T f',
      ∃ a : TupK, (∀ i : Fin l, (a i).1 ⊆ (b i).1) ∧ f ≫ g = fOf a := by
    intro f hf
    have hf_tr : f.truncate = f' := hf
    let childCast (i : Fin l) (c : S.TruncChild (eLeaf i)) :
        T.TruncChild (f'.mapTopLeaf (eLeaf i)) :=
      ⟨f.emb c.1, by
        have hc2 : T.truncateIncl (f.truncate.mapTopLeaf (eLeaf i)).1 ⋖ f.emb c.1 :=
          (f.truncChildMap (eLeaf i) c).2
        rwa [hf_tr] at hc2⟩
    let μ (i : Fin l) (j : Fin (k i)) : Fin (p i) :=
      (truncChildEquivFin T (f'.mapTopLeaf (eLeaf i))).symm
        (childCast i (truncChildEquivFin S (eLeaf i) j))
    have hμ_strict : ∀ i : Fin l, StrictMono (μ i) := fun i j₁ j₂ hlt ↦ by
      have hle_S : S.toOrderedTree.sibLe (truncChildEquivFin S (eLeaf i) j₁)
          (truncChildEquivFin S (eLeaf i) j₂) :=
        (truncChildEquivFin_sibLe_iff S (eLeaf i) j₁ j₂).mpr hlt.le
      have hlex_T : lexLe T.toOrderedTree (childCast i (truncChildEquivFin S (eLeaf i) j₁)).1
          (childCast i (truncChildEquivFin S (eLeaf i) j₂)).1 :=
        f.emb.map_lexLe ((lexLe_immSucc_iff _ _).mpr hle_S)
      have hle_T : T.toOrderedTree.sibLe (childCast i (truncChildEquivFin S (eLeaf i) j₁))
          (childCast i (truncChildEquivFin S (eLeaf i) j₂)) :=
        (lexLe_immSucc_iff _ _).mp hlex_T
      have hμ_le : μ i j₁ ≤ μ i j₂ :=
        (truncChildEquivFin_sibLe_iff T (f'.mapTopLeaf (eLeaf i)) _ _).mp (by simpa [μ] using hle_T)
      refine lt_of_le_of_ne hμ_le fun heq ↦ hlt.ne ?_
      have hd_eq := (truncChildEquivFin T (f'.mapTopLeaf (eLeaf i))).symm.injective heq
      have hc_eq : truncChildEquivFin S (eLeaf i) j₁ = truncChildEquivFin S (eLeaf i) j₂ :=
        Subtype.ext (f.emb.injective (congrArg Subtype.val hd_eq))
      exact (truncChildEquivFin S (eLeaf i)).injective hc_eq
    let ν (i : Fin l) (j : Fin (k i)) : Fin (q i) :=
      finEmbOfSubsetRange (b i).1 (b i).2.1 (b i).2.2 (μ i j)
    have hν_strict : ∀ i : Fin l, StrictMono (ν i) := fun i ↦
      (strictMono_finEmbOfSubsetRange (b i).1 (b i).2.1 (b i).2.2).comp (hμ_strict i)
    let aSet (i : Fin l) : Finset ℕ := Finset.univ.image (fun j : Fin (k i) ↦ (ν i j).1)
    have ha_sub_b : ∀ i : Fin l, aSet i ⊆ (b i).1 := fun i x hx ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem (b i).1 (b i).2.2 (μ i j)
    have ha_card : ∀ i : Fin l, (aSet i).card = k i := fun i ↦ by
      have hinj : Function.Injective (fun j : Fin (k i) ↦ (ν i j).1) :=
        (Fin.val_strictMono.comp (hν_strict i)).injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let a : TupK := fun i ↦ ⟨aSet i, (ha_sub_b i).trans (b i).2.1, ha_card i⟩
    have hν_orderEmb : ∀ (i : Fin l) (j : Fin (k i)),
        (finEmbOfSubsetRange (a i).1 (a i).2.1 (a i).2.2 j).1 = (ν i j).1 := fun i j ↦ by
      have hmem : ∀ u : Fin (k i), (ν i u).1 ∈ aSet i :=
        fun u ↦ Finset.mem_image_of_mem _ (Finset.mem_univ u)
      have hmono : StrictMono (fun u : Fin (k i) ↦ (ν i u).1) :=
        Fin.val_strictMono.comp (hν_strict i)
      have hemb := Finset.orderEmbOfFin_unique (ha_card i) hmem hmono
      exact (congrFun hemb j).symm
    refine ⟨a, ha_sub_b, ?_⟩
    refine FinTreeHom.ext_of_truncate_of_truncChildMap hS ?_ fun v c ↦ ?_
    · rw [← partialStar_map, partialStar.map_comp, partialStar_map, hf_tr, hg_trunc,
        FinTreeHom.liftFromTruncate_truncate]
      rfl
    · obtain ⟨i, rfl⟩ := eLeaf.surjective v
      let w : T.truncate.TopLeaf := f'.mapTopLeaf (eLeaf i)
      let d : T.TruncChild w := childCast i c
      have hfg_lhs : ((f ≫ g).truncChildMap (eLeaf i) c).1 = (ψ w d).1 := by
        change g.emb d.1 = (ψ w d).1
        exact FinTreeHom.liftFromTruncate_apply_child hT hV_ht.symm g' ψ hψ_inj hψ_sib w d
      have hfa_rhs : ((fOf a).truncChildMap (eLeaf i) c).1 = (φ_of a (eLeaf i) c).1 :=
        FinTreeHom.liftFromTruncate_apply_child hS hSV_ht f'' (φ_of a) (hφ_inj a) (hφ_sib a)
          (eLeaf i) c
      rw [hfg_lhs, hfa_rhs]
      have hw_ex : ∃ j : Fin l, f'.mapTopLeaf (eLeaf j) = w := ⟨i, rfl⟩
      have hchoose : hw_ex.choose = i := hinj_leaf hw_ex.choose_spec
      simp only [ψ, hw_ex, ↓reduceDIte, φ_of]
      refine extendTopLayerChildEquiv_val_congr T.truncate childCount hpos rfl ?_
      simp only [Fin.val_cast]
      let j₀ : Fin (k i) := (truncChildEquivFin S (eLeaf i)).symm c
      have hd_eq : (truncChildEquivFin T w).symm d = μ i j₀ := by
        dsimp [μ, d, j₀]
        rw [Equiv.apply_symm_apply]
      refine (finEmbOfSubsetRange_val_congr b hchoose _ (μ i j₀) ?_).trans
        ((hν_orderEmb i j₀).symm.trans
          (finEmbOfSubsetRange_val_congr a (eLeaf.symm_apply_apply i) _ j₀ rfl).symm)
      simpa using congrArg Fin.val hd_eq
  refine ⟨g, fun f₁ hf₁ f₂ hf₂ ↦ ?_, fun _ _ ↦ by rw [hg_trunc]⟩
  obtain ⟨a₁, ha₁_sub, hf₁_eq⟩ := hfactor f₁ hf₁
  obtain ⟨a₂, ha₂_sub, hf₂_eq⟩ := hfactor f₂ hf₂
  rw [hf₁_eq, hf₂_eq]
  exact hb_mono a₁ a₂ ha₁_sub ha₂_sub

/-- The truncation endofunctor `partialStar` (`∂*`) on `FinOrderedTree` fulfills Condition (FP). -/
theorem fulfillsFP_partialStar : FulfillsFP partialStar := by
  rw [fulfillsFP_iff]
  intro S T
  by_cases hST : S.height = T.height
  · rcases lt_or_ge 1 S.height with hS_gt1 | hS_le1
    · exact fulfillsFPAtPair_partialStar_of_one_lt hS_gt1 hST
    · have hS1 : S.height = 1 := le_antisymm hS_le1 S.one_le_height
      have : Subsingleton (S ⟶ T) := FinTreeHom.subsingleton_of_height_eq_one (Or.inl hS1)
      exact fulfillsFPAtPair_of_injective_map (fun _ _ _ ↦ Subsingleton.elim _ _)
  · have hemp : IsEmpty (S ⟶ T) := FinTreeHom.isEmpty_of_height_ne hST
    exact fulfillsFPAtPair_of_injective_map (fun f ↦ hemp.elim f)

/-- The truncation endofunctor `partialStar` (`∂*`) on `FinOrderedTree` fulfills Condition (P). -/
theorem fulfillsP_partialStar : FulfillsP partialStar :=
  fulfillsFP_partialStar.fulfillsP

private lemma encard_functorHomImage_iter_partialStar_le_one_of_le (S T : FinOrderedTree) {k : ℕ}
    (hk : S.height - 1 ≤ k) :
    (functorHomImage (functorIter partialStar k) S T).encard ≤ 1 := by
  have hobj : (functorIter partialStar k).obj S = FinOrderedTree.truncate^[k] S :=
    functorIter_obj_eq_iterate partialStar k S
  have hht1 : ((functorIter partialStar k).obj S).height = 1 := by
    rw [hobj, FinOrderedTree.height_iterate_truncate]
    have := S.one_le_height
    omega
  have : Subsingleton ((functorIter partialStar k).obj S ⟶ (functorIter partialStar k).obj T) :=
    FinTreeHom.subsingleton_of_height_eq_one (Or.inl hht1)
  exact Set.encard_le_one_iff.mpr fun h₁ h₂ _ _ ↦ Subsingleton.elim h₁ h₂

/-- Iterating `partialStar` `(S.height - 1)` times sends `S ⟶ T` to a set of cardinality at most
`1`. -/
theorem encard_functorHomImage_iter_partialStar_pred_le_one (S T : FinOrderedTree) :
    (functorHomImage (functorIter partialStar (S.height - 1)) S T).encard ≤ 1 :=
  encard_functorHomImage_iter_partialStar_le_one_of_le S T le_rfl

/-- Every pair of finite ordered trees `(S, T)` in `FinOrderedTree` has Ramsey degree bounded by
`1`. -/
theorem ramseyDegreePair_finOrderedTree_le_one (S T : FinOrderedTree) :
    ramseyDegreePair S T ≤ 1 := by
  have hsem := ramseyDegreePair_le_sInf_semigroup_of_fulfillsFP (Δ := {partialStar}) (a := S)
    (by rintro _ rfl; exact isFrank_partialStar)
    (by rintro _ rfl; exact fulfillsFP_partialStar) T
  let n : ℕ := max 1 (S.height - 1)
  have hmem : functorIter partialStar n ∈ endofunctorSemigroup ({partialStar} : Set _) :=
    pow_mem_endofunctorSemigroup (hδ := rfl) (le_max_left 1 _)
  exact hsem.trans <| (biInf_le (fun F ↦ (functorHomImage F S T).encard) hmem).trans
    (encard_functorHomImage_iter_partialStar_le_one_of_le S T (le_max_right 1 _))

/-- The category `FinOrderedTree` (`𝒯`) is a Ramsey category. -/
theorem isRamseyCategory_finOrderedTree : IsRamseyCategory FinOrderedTree := by
  rw [isRamseyCategory_iff_forall_ramseyDegree_eq_one]
  refine fun S ↦ le_antisymm ?_ (one_le_ramseyDegree S)
  rw [ramseyDegree_def]
  exact iSup_le fun T ↦ ramseyDegreePair_finOrderedTree_le_one S T

end ConditionFPForPartialStar

/-! ### 4. Fouché's Ramsey Theorem for Ordered Trees -/

section FoucheTheorem

/-- Categorical form of Fouché's theorem in `FinOrderedTree`: for every `r : ℕ` and
`S, T : FinOrderedTree`, there exists `V : FinOrderedTree` with `V.height = T.height` such that
every `r`-coloring of `S ⟶ V` is constant on `{f ≫ g | f : S ⟶ T}` for some `g : T ⟶ V`. -/
theorem fouche_finOrderedTree (r : ℕ) (S T : FinOrderedTree) :
    ∃ V : FinOrderedTree, V.height = T.height ∧
      ∀ χ : (S ⟶ V) → Fin r, ∃ g : T ⟶ V,
        ∀ f₁ f₂ : S ⟶ T, χ (f₁ ≫ g) = χ (f₂ ≫ g) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨T, rfl, fun χ ↦ ⟨𝟙 T, fun f₁ _ ↦ Fin.elim0 (χ (f₁ ≫ 𝟙 T))⟩⟩
  · by_cases hST : S.height = T.height
    · have hRP : HasRamseyProperty S := isRamseyCategory_iff.mp isRamseyCategory_finOrderedTree S
      obtain ⟨V, hV⟩ := hasRamseyProperty_iff.mp hRP T r
      obtain ⟨g₀, -⟩ := hV (fun _ ↦ ⟨0, hr_pos⟩)
      exact ⟨V, g₀.height_eq.symm, hV⟩
    · have hemp : IsEmpty (S ⟶ T) := FinTreeHom.isEmpty_of_height_ne hST
      exact ⟨T, rfl, fun _ ↦ ⟨𝟙 T, fun f₁ _ ↦ hemp.elim f₁⟩⟩

/-- Factor any height-preserving embedding `S → A` with `S.height < A.height` uniquely through the
canonical inclusion `A.truncateIncl : A.truncate → A`. -/
private noncomputable def factorThroughTruncate {S A : FinOrderedTree} (hSA : S.height < A.height)
    (e : HeightPreservingEmbedding S.toOrderedTree A.toOrderedTree) :
    HeightPreservingEmbedding S.toOrderedTree A.truncate.toOrderedTree :=
  have hA : 1 < A.height := lt_of_le_of_lt S.one_le_height hSA
  let eFun : S.toOrderedTree → A.truncate.toOrderedTree := fun x ↦
    FinOrderedTree.projTrunc hA (e x)
  have hcomp : ∀ x : S.toOrderedTree, A.truncateIncl (eFun x) = e x := fun x ↦
    FinOrderedTree.projTrunc_of_lt hA <| by
      rw [e.map_height]
      exact (nodeHeight_le_treeHeight x).trans_lt hSA
  ⟨eFun,
    fun x y hxy ↦
      e.injective ((hcomp x).symm.trans ((congrArg A.truncateIncl hxy).trans (hcomp y))),
    fun x y hle ↦ A.truncateIncl.map_lexLe_iff.mp ((hcomp x).symm ▸ (hcomp y).symm ▸
      e.map_lexLe hle),
    fun x y ↦ A.truncateIncl.injective <| by
      rw [hcomp, A.truncateIncl.map_meet, hcomp, hcomp, e.map_meet],
    fun x ↦ by rw [← A.truncateIncl.map_height (eFun x), hcomp, e.map_height]⟩

private lemma truncateIncl_comp_factorThroughTruncate {S A : FinOrderedTree}
    (hSA : S.height < A.height) (e : HeightPreservingEmbedding S.toOrderedTree A.toOrderedTree) :
    A.truncateIncl.comp (factorThroughTruncate hSA e) = e := by
  ext x
  have hA : 1 < A.height := lt_of_le_of_lt S.one_le_height hSA
  exact FinOrderedTree.projTrunc_of_lt hA <| by
    rw [e.map_height]
    exact (nodeHeight_le_treeHeight x).trans_lt hSA

/-- Inductive step across height gap `d = T.height - S.height` for Fouché's theorem on
`HeightPreservingEmbedding`s of concrete finite ordered trees. -/
private theorem fouche_finOrderedTree_emb_of_height_add (r : ℕ) (S : FinOrderedTree) (d : ℕ) :
    ∀ T : FinOrderedTree, T.height = S.height + d →
      ∃ V : FinOrderedTree, V.height = T.height ∧
        ∀ χ : HeightPreservingEmbedding S.toOrderedTree V.toOrderedTree → Fin r,
          ∃ g : HeightPreservingEmbedding T.toOrderedTree V.toOrderedTree,
            ∀ f₁ f₂ : HeightPreservingEmbedding S.toOrderedTree T.toOrderedTree,
              χ (g.comp f₁) = χ (g.comp f₂) := by
  induction d with
  | zero =>
    intro T hd
    have hST : S.height = T.height := by omega
    obtain ⟨V, hVT, hV⟩ := fouche_finOrderedTree r S T
    refine ⟨V, hVT, fun χ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hV (fun h ↦ χ h.emb)
    exact ⟨g.emb, fun f₁ f₂ ↦ hg ⟨hST, f₁⟩ ⟨hST, f₂⟩⟩
  | succ d ih =>
    intro T hd
    have hS_pos := S.one_le_height
    have hT_gt1 : 1 < T.height := by omega
    have hST_lt : S.height < T.height := by omega
    have hT'_ht : T.truncate.height = S.height + d := by
      rw [T.height_truncate_of_one_lt hT_gt1]; omega
    obtain ⟨V', hV'_ht, hV'⟩ := ih T.truncate hT'_ht
    let m : ℕ := max 1 T.branching
    have hm_br : T.branching ≤ m := le_max_right 1 T.branching
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by omega)
    obtain ⟨w₀⟩ := nonempty_topLeaf V'
    have hpos : ∃ _ : V'.TopLeaf, 0 < m := ⟨w₀, hm_pos⟩
    let V : FinOrderedTree := V'.extendTopLayer (fun _ ↦ m)
    have hV_trunc : V.truncate = V' :=
      FinOrderedTree.truncate_extendTopLayer V' (fun _ ↦ m) hpos
    have hV_ht : V.height = T.height := by
      rw [FinOrderedTree.height_extendTopLayer V' (fun _ ↦ m) hpos, hV'_ht, hT'_ht]; omega
    refine ⟨V, hV_ht, fun χ ↦ ?_⟩
    let eqHom : V' ⟶ V.truncate := eqToHom hV_trunc.symm
    let ιV : HeightPreservingEmbedding V'.toOrderedTree V.toOrderedTree :=
      V.truncateIncl.comp eqHom.emb
    obtain ⟨g', hg'⟩ := hV' (fun f' ↦ χ (ιV.comp f'))
    let g'_hom : T.truncate ⟶ V.truncate :=
      (⟨hV'_ht.symm, g'⟩ : T.truncate ⟶ V') ≫ eqHom
    obtain ⟨g_hom, hg_trunc⟩ :=
      FinTreeHom.exists_finTreeHom_lift_extendTopLayer hT_gt1 hm_br hm_pos g'_hom
    refine ⟨g_hom.emb, fun f₁ f₂ ↦ ?_⟩
    let f₁' := factorThroughTruncate hST_lt f₁
    let f₂' := factorThroughTruncate hST_lt f₂
    have hcomp_eq : ∀ f : HeightPreservingEmbedding S.toOrderedTree T.toOrderedTree,
        g_hom.emb.comp f = ιV.comp (g'.comp (factorThroughTruncate hST_lt f)) := fun f ↦ by
      nth_rw 1 [← truncateIncl_comp_factorThroughTruncate hST_lt f]
      ext x
      change g_hom.emb (T.truncateIncl (factorThroughTruncate hST_lt f x)) =
        V.truncateIncl (eqHom.emb (g' (factorThroughTruncate hST_lt f x)))
      rw [← FinTreeHom.truncate_incl_apply, hg_trunc]
      rfl
    rw [hcomp_eq f₁, hcomp_eq f₂]
    exact hg' f₁' f₂'

/-- Fouché's Ramsey theorem for `HeightPreservingEmbedding`s between arbitrary concrete finite
ordered trees `S, T : FinOrderedTree` (without requiring `S.height = T.height`). -/
theorem fouche_finOrderedTree_emb (r : ℕ) (S T : FinOrderedTree) :
    ∃ V : FinOrderedTree, V.height = T.height ∧
      ∀ χ : HeightPreservingEmbedding S.toOrderedTree V.toOrderedTree → Fin r,
        ∃ g : HeightPreservingEmbedding T.toOrderedTree V.toOrderedTree,
          ∀ f₁ f₂ : HeightPreservingEmbedding S.toOrderedTree T.toOrderedTree,
            χ (g.comp f₁) = χ (g.comp f₂) := by
  rcases le_or_gt S.height T.height with hle | hgt
  · exact fouche_finOrderedTree_emb_of_height_add r S (T.height - S.height) T (by omega)
  · refine ⟨T, rfl, fun _ ↦ ⟨HeightPreservingEmbedding.id T.toOrderedTree, fun f₁ _ ↦ ?_⟩⟩
    exact absurd f₁.treeHeight_le (not_le_of_gt hgt)

/-- Fouché's Ramsey theorem for ordered trees: for every `r : ℕ` and ordered trees
`S, T : OrderedTree.{u}`, there exists an ordered tree `V : OrderedTree.{u}` with
`treeHeight V = treeHeight T` such that for every `r`-coloring `χ` of all height-preserving
embeddings `S → V`, there exists a height-preserving embedding `g : T → V` making
`{ g.comp f | f : HeightPreservingEmbedding S T }` monochromatic under `χ`. -/
theorem fouche_ordered_trees (r : ℕ) (S T : OrderedTree.{u}) :
    ∃ V : OrderedTree.{u}, treeHeight V = treeHeight T ∧
      ∀ χ : HeightPreservingEmbedding S V → Fin r,
        ∃ g : HeightPreservingEmbedding T V,
          ∀ f₁ f₂ : HeightPreservingEmbedding S T,
            χ (g.comp f₁) = χ (g.comp f₂) := by
  let S₀ : FinOrderedTree := S.toFinOrderedTree
  let T₀ : FinOrderedTree := T.toFinOrderedTree
  let eS : OrderedTreeIso S S₀.toOrderedTree := S.isoToFinOrderedTree
  let eT : OrderedTreeIso T T₀.toOrderedTree := T.isoToFinOrderedTree
  obtain ⟨V₀, hV₀_ht, hV₀⟩ := fouche_finOrderedTree_emb r S₀ T₀
  let V : OrderedTree.{u} := V₀.toOrderedTreeUniv.{u}
  let eV : OrderedTreeIso V₀.toOrderedTree V := V₀.isoToOrderedTreeUniv.{u}
  have hVT : treeHeight V = treeHeight T := by
    rw [FinOrderedTree.treeHeight_toOrderedTreeUniv, hV₀_ht, OrderedTree.height_toFinOrderedTree]
  refine ⟨V, hVT, fun χ ↦ ?_⟩
  obtain ⟨g₀, hg₀⟩ := hV₀ (fun h₀ ↦ χ ((eV.toHom.comp h₀).comp eS.toHom))
  let g : HeightPreservingEmbedding T V := (eV.toHom.comp g₀).comp eT.toHom
  refine ⟨g, fun f₁ f₂ ↦ ?_⟩
  let f₁' : HeightPreservingEmbedding S₀.toOrderedTree T₀.toOrderedTree :=
    (eT.toHom.comp f₁).comp eS.invHom
  let f₂' : HeightPreservingEmbedding S₀.toOrderedTree T₀.toOrderedTree :=
    (eT.toHom.comp f₂).comp eS.invHom
  have hrew : ∀ f : HeightPreservingEmbedding S T,
      (eV.toHom.comp (g₀.comp ((eT.toHom.comp f).comp eS.invHom))).comp eS.toHom = g.comp f :=
    fun f ↦ by
      ext x
      simp [g, eS.left_inv]
  simpa only [f₁', f₂', hrew] using hg₀ f₁' f₂'

/-! ### 5. Concrete Branching-Tree Non-Vacuity Witnesses -/

/-- Non-vacuity witness on multi-node branching ordered trees of height `2`: the hom-type
`FinOrderedTree.corolla 2 ⟶ FinOrderedTree.corolla 3` has at least two distinct height-preserving
embeddings. -/
theorem nontrivial_corolla_two_three_hom :
    Nontrivial (FinOrderedTree.corolla 2 ⟶ FinOrderedTree.corolla 3) := by
  let S := (FinOrderedTree.singleton 0).extendTopLayer (fun _ ↦ 2)
  let T := (FinOrderedTree.singleton 0).extendTopLayer (fun _ ↦ 3)
  change Nontrivial (S ⟶ T)
  have hS2 : S.height = 2 := FinOrderedTree.height_corolla (by decide)
  have hT2 : T.height = 2 := FinOrderedTree.height_corolla (by decide)
  have hS_gt1 : 1 < S.height := by omega
  have hST : S.height = T.height := hS2.trans hT2.symm
  have hST_tr : S.truncate = T.truncate :=
    (FinOrderedTree.truncate_corolla (by decide)).trans
      (FinOrderedTree.truncate_corolla (by decide)).symm
  let f' : S.truncate ⟶ T.truncate := eqToHom hST_tr
  obtain ⟨w₀⟩ := nonempty_topLeaf (FinOrderedTree.singleton 0)
  have hpos2 : ∃ _ : (FinOrderedTree.singleton 0).TopLeaf, 0 < 2 := ⟨w₀, by decide⟩
  have hpos3 : ∃ _ : (FinOrderedTree.singleton 0).TopLeaf, 0 < 3 := ⟨w₀, by decide⟩
  let e2 := FinOrderedTree.extendTopLayerChildEquiv (FinOrderedTree.singleton 0) (fun _ ↦ 2) hpos2
  let e3 := FinOrderedTree.extendTopLayerChildEquiv (FinOrderedTree.singleton 0) (fun _ ↦ 3) hpos3
  let ι₁ : Fin 2 → Fin 3 := fun i ↦ ⟨i.1, by omega⟩
  let ι₂ : Fin 2 → Fin 3 := fun i ↦ ⟨i.1 + 1, by omega⟩
  let φ₁ : FinTreeHom.ChildLift f' := fun v c ↦ e3 (f'.mapTopLeaf v) (ι₁ ((e2 v).symm c))
  let φ₂ : FinTreeHom.ChildLift f' := fun v c ↦ e3 (f'.mapTopLeaf v) (ι₂ ((e2 v).symm c))
  have hφ₁_inj : ∀ v, Function.Injective (φ₁ v) := fun v _ _ h ↦ by
    have hval := congrArg Fin.val ((e3 (f'.mapTopLeaf v)).injective h)
    dsimp only [ι₁] at hval
    exact (e2 v).symm.injective (Fin.ext hval)
  have hφ₂_inj : ∀ v, Function.Injective (φ₂ v) := fun v _ _ h ↦ by
    have hval := congrArg Fin.val ((e3 (f'.mapTopLeaf v)).injective h)
    dsimp only [ι₂] at hval
    exact (e2 v).symm.injective (Fin.ext (by omega))
  have hφ₁_sib : ∀ v (c₁ c₂ : S.TruncChild v),
      S.toOrderedTree.sibLe c₁ c₂ → T.toOrderedTree.sibLe (φ₁ v c₁) (φ₁ v c₂) := fun v c₁ c₂ hs ↦ by
    dsimp only [φ₁, T, e3]
    rw [FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff]
    have hc : S.toOrderedTree.sibLe (e2 v ((e2 v).symm c₁)) (e2 v ((e2 v).symm c₂)) := by
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff _ _ hpos2 v _ _).mp hc
  have hφ₂_sib : ∀ v (c₁ c₂ : S.TruncChild v),
      S.toOrderedTree.sibLe c₁ c₂ → T.toOrderedTree.sibLe (φ₂ v c₁) (φ₂ v c₂) := fun v c₁ c₂ hs ↦ by
    dsimp only [φ₂, T, e3]
    rw [FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff]
    have hc : S.toOrderedTree.sibLe (e2 v ((e2 v).symm c₁)) (e2 v ((e2 v).symm c₂)) := by
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hle : (e2 v).symm c₁ ≤ (e2 v).symm c₂ :=
      (FinOrderedTree.extendTopLayerChildEquiv_sibLe_iff _ _ hpos2 v _ _).mp hc
    exact Nat.add_le_add_right hle 1
  let f₁ : S ⟶ T := FinTreeHom.liftFromTruncate hS_gt1 hST f' φ₁ hφ₁_inj hφ₁_sib
  let f₂ : S ⟶ T := FinTreeHom.liftFromTruncate hS_gt1 hST f' φ₂ hφ₂_inj hφ₂_sib
  refine ⟨⟨f₁, f₂, fun heq ↦ ?_⟩⟩
  obtain ⟨v₀⟩ := nonempty_topLeaf S.truncate
  let c₀ : S.TruncChild v₀ := e2 v₀ 0
  have hval := congrArg (fun h : S ⟶ T ↦ h.emb c₀.1) heq
  dsimp only [f₁, f₂] at hval
  rw [FinTreeHom.liftFromTruncate_apply_child, FinTreeHom.liftFromTruncate_apply_child] at hval
  dsimp only [φ₁, φ₂, c₀] at hval
  rw [Equiv.symm_apply_apply] at hval
  have hfin := congrArg Fin.val ((e3 (f'.mapTopLeaf v₀)).injective (Subtype.ext hval))
  dsimp only [ι₁, ι₂] at hfin
  omega

/-- Exact Ramsey degree `rd(corolla 2, corolla 3) = 1` on height-`2` branching ordered trees. -/
theorem ramseyDegreePair_corolla_two_three :
    ramseyDegreePair (FinOrderedTree.corolla 2) (FinOrderedTree.corolla 3) = 1 := by
  have : Nontrivial (FinOrderedTree.corolla 2 ⟶ FinOrderedTree.corolla 3) :=
    nontrivial_corolla_two_three_hom
  exact le_antisymm
    (ramseyDegreePair_finOrderedTree_le_one _ _)
    (one_le_ramseyDegreePair_of_nonempty inferInstance)

end FoucheTheorem

end Papers.arxiv_2205_10446
