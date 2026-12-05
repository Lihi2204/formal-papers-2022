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
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Finitely Supported Products of Categories and the Auxiliary Category `P`

This module formalizes the finitely supported product construction on categories and functors,
together with the auxiliary category `P` and endofunctor `∂_P`, from Sławomir Solecki, *Finite
Ramsey theory through category theory* (`arXiv:2205.10446v1`), proved under standard Lean axioms:

1. **Finitely supported products of categories and functors**: `FinSuppProdCat` (`⨂_I C_i`),
   `FinSuppProdHom`, `finSuppProdFunctor` (`⊗_I δ_i`), constant-family specializations
   `FinSuppProdConst` (`⨂_I C`) and `finSuppProdConstFunctor` (`⊗_I δ`), compatibility with
   identity, composition, and `Functor.iter`, finiteness of hom-types, preservation of frankness
   (`IsFrank.finSuppProd`), and transfer of condition (P) (`FulfillsPAt.finSuppProd`,
   `FulfillsP.finSuppProd`).
2. **Auxiliary category `P` and functor `∂_P`**: `CatP`, `CatPHom`, `partialP`, constructors and
   morphism accessors for Hales–Jewett modeling (`CatP.mk0`, `CatP.mk1`, `CatP.mk2`,
   `CatP.threePointHom`), corestricted full subcategory `CatP0` (`tag ≠ 1`) and functor
   `partialPToP0 : CatP ⥤ CatP0`, pigeonhole proof of `FulfillsP partialP`, and product
   transfer to `finSuppProdConstFunctor ℕ partialP`.

## Main declarations

- `Papers.«arxiv-2205.10446».FinSuppProdCat`, `Papers.«arxiv-2205.10446».FinSuppProdHom`,
  `Papers.«arxiv-2205.10446».finSuppProdFunctor`, `Papers.«arxiv-2205.10446».FinSuppProdConst`,
  `Papers.«arxiv-2205.10446».finSuppProdConstFunctor`
- `Papers.«arxiv-2205.10446».IsFrank.finSuppProd`,
  `Papers.«arxiv-2205.10446».FulfillsPAt.finSuppProd`,
  `Papers.«arxiv-2205.10446».FulfillsP.finSuppProd`
- `Papers.«arxiv-2205.10446».CatP`, `Papers.«arxiv-2205.10446».CatPHom`,
  `Papers.«arxiv-2205.10446».partialP`, `Papers.«arxiv-2205.10446».CatP0`,
  `Papers.«arxiv-2205.10446».partialPToP0`, `Papers.«arxiv-2205.10446».catP0Inclusion`
- `Papers.«arxiv-2205.10446».not_isFrank_partialP`,
  `Papers.«arxiv-2205.10446».isFrank_partialPToP0`,
  `Papers.«arxiv-2205.10446».fulfillsP_partialP`,
  `Papers.«arxiv-2205.10446».fulfillsP_partialPToP0`
- `Papers.«arxiv-2205.10446».not_isFrank_finSuppProd_partialP`,
  `Papers.«arxiv-2205.10446».isFrank_finSuppProd_partialPToP0`,
  `Papers.«arxiv-2205.10446».fulfillsP_finSuppProd_partialPToP0`,
  `Papers.«arxiv-2205.10446».fulfillsP_finSuppProd_partialP`

## Source correspondence

- Section 2.4, Example 2 & Lemma 5 (`\label{L:pfr}`, `main.tex:343–443`):
  `CatP`, `CatPHom`, `partialP`, `CatP0`, `partialPToP0`, `not_isFrank_partialP`,
  `isFrank_partialPToP0`, `fulfillsP_partialP`, `fulfillsP_partialPToP0`.
- Section 3.2, Lemma 8 (`\label{L:prfr}`), Theorem 9 (`\label{T:pro}`) & Corollary 10
  (`\label{C:prr}`, `main.tex:637–807`):
  `FinSuppProdCat`, `FinSuppProdHom`, `finSuppProdFunctor`, `FinSuppProdConst`,
  `finSuppProdConstFunctor`, `IsFrank.finSuppProd`, `FulfillsPAt.finSuppProd`,
  `FulfillsP.finSuppProd`, `not_isFrank_finSuppProd_partialP`,
  `isFrank_finSuppProd_partialPToP0`, `fulfillsP_finSuppProd_partialPToP0`,
  `fulfillsP_finSuppProd_partialP`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10446

open CategoryTheory

universe w u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-! ### 1. Finitely Supported Product of Categories and Functors -/

section FinSuppProd

variable {I : Type w}

/-- Object of the finitely supported product category `⨂_I C_i` of an indexed family of categories
`C : I → Type u₁`, consisting of a finite support `supp : Finset I` and coordinate objects
`obj i hi : C i` for `i ∈ supp`. -/
@[ext]
structure FinSuppProdCat (C : I → Type u₁) where
  /-- Finite support `K ⊆ I` of the object `(c_i)_{i ∈ K}`. -/
  supp : Finset I
  /-- Coordinate objects `c_i` for `i ∈ K`. -/
  obj : ∀ i ∈ supp, C i

/-- Equality criterion for objects of `FinSuppProdCat C` avoiding heterogeneous equality. -/
theorem FinSuppProdCat.ext_of_supp_eq {C : I → Type u₁} {a b : FinSuppProdCat C}
    (hsupp : a.supp = b.supp)
    (hobj : ∀ (i : I) (ha : i ∈ a.supp) (hb : i ∈ b.supp), a.obj i ha = b.obj i hb) : a = b := by
  cases a with | mk sa oa =>
  cases b with | mk sb ob =>
  dsimp only at hsupp hobj; subst hsupp; congr; funext i hi; exact hobj i hi hi

/-- Morphism `(f_i)_{i ∈ K}` in the finitely supported product category `⨂_I C_i`, defined between
objects of equal finite support `a.supp = b.supp`. -/
@[ext]
structure FinSuppProdHom {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    (a b : FinSuppProdCat C) where
  /-- Support equality `K = K'` required for morphisms `(f_i)_K`. -/
  supp_eq : a.supp = b.supp
  /-- Coordinate morphisms `f_i : a_i ⟶ b_i` for `i ∈ K`. -/
  mor : ∀ (i : I) (ha : i ∈ a.supp) (hb : i ∈ b.supp), a.obj i ha ⟶ b.obj i hb

instance instCategoryFinSuppProdCat {C : I → Type u₁} [∀ i, Category.{v₁} (C i)] :
    Category.{max w v₁} (FinSuppProdCat C) where
  Hom a b := FinSuppProdHom a b
  id a := { supp_eq := rfl, mor := fun i ha _ ↦ 𝟙 (a.obj i ha) }
  comp f g :=
    { supp_eq := f.supp_eq.trans g.supp_eq
      mor := fun i ha hc ↦ f.mor i ha (f.supp_eq ▸ ha) ≫ g.mor i (f.supp_eq ▸ ha) hc }
  id_comp f := by ext i ha hb; exact Category.id_comp (f.mor i ha hb)
  comp_id f := by ext i ha hb; exact Category.comp_id (f.mor i ha hb)
  assoc _ _ _ := by ext i ha hd; exact Category.assoc _ _ _

/-- Coordinatewise extensionality for morphisms in `FinSuppProdCat C`. -/
@[ext]
theorem FinSuppProdCat.hom_ext {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {a b : FinSuppProdCat C} {f g : a ⟶ b}
    (hmor : ∀ (i : I) (ha : i ∈ a.supp) (hb : i ∈ b.supp), f.mor i ha hb = g.mor i ha hb) :
    f = g :=
  FinSuppProdHom.ext (funext fun i ↦ funext fun ha ↦ funext (hmor i ha))

lemma FinSuppProdCat.id_supp_eq {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    (a : FinSuppProdCat C) : (𝟙 a : a ⟶ a).supp_eq = rfl := rfl

@[simp, grind =]
lemma FinSuppProdCat.id_mor {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    (a : FinSuppProdCat C) (i : I) {ha hb : i ∈ a.supp} :
    (𝟙 a : a ⟶ a).mor i ha hb = 𝟙 (a.obj i ha) := rfl

@[simp, grind =]
lemma FinSuppProdCat.comp_mor {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {a b c : FinSuppProdCat C} (f : a ⟶ b) (g : b ⟶ c) (i : I)
    {ha : i ∈ a.supp} {hc : i ∈ c.supp} :
    (f ≫ g).mor i ha hc = f.mor i ha (f.supp_eq ▸ ha) ≫ g.mor i (f.supp_eq ▸ ha) hc := rfl

/-- Coordinatewise composition formula in `FinSuppProdCat C` with an arbitrary intermediate
membership proof `hb : i ∈ b.supp`. -/
lemma FinSuppProdCat.comp_mor' {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {a b c : FinSuppProdCat C} (f : a ⟶ b) (g : b ⟶ c) (i : I)
    {ha : i ∈ a.supp} (hb : i ∈ b.supp) {hc : i ∈ c.supp} :
    (f ≫ g).mor i ha hc = f.mor i ha hb ≫ g.mor i hb hc := rfl

/-- Whenever `a.supp ≠ b.supp`, the hom-type `a ⟶ b` in `FinSuppProdCat C` is empty. -/
theorem FinSuppProdCat.isEmpty_hom_of_supp_ne {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {a b : FinSuppProdCat C} (h : a.supp ≠ b.supp) : IsEmpty (a ⟶ b) := ⟨fun f ↦ h f.supp_eq⟩

/-- Finiteness of hom-types `a ⟶ b` in `FinSuppProdCat C` from coordinatewise finiteness over
`a.supp`. -/
theorem FinSuppProdCat.finite_hom_of_supp {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    (a b : FinSuppProdCat C) (hfin : ∀ i, i ∈ a.supp → ∀ x y : C i, Finite (x ⟶ y)) :
    Finite (a ⟶ b) := by
  classical
  by_cases hsupp : a.supp = b.supp
  · let _ : ∀ s : a.supp, Fintype (a.obj s.1 s.2 ⟶ b.obj s.1 (hsupp ▸ s.2)) :=
      fun s ↦ @Fintype.ofFinite _ (hfin s.1 s.2 _ _)
    refine Finite.of_injective (fun (f : a ⟶ b) (s : a.supp) ↦ f.mor s.1 s.2 (hsupp ▸ s.2))
      fun f g hfg ↦ ?_
    ext i ha hb; exact congr_fun hfg ⟨i, ha⟩
  · have : IsEmpty (a ⟶ b) := FinSuppProdCat.isEmpty_hom_of_supp_ne hsupp
    infer_instance

instance instFiniteHomFinSuppProdCat {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    (a b : FinSuppProdCat C) [hfin : ∀ (s : a.supp) (x y : C s.1), Finite (x ⟶ y)] :
    Finite (a ⟶ b) :=
  FinSuppProdCat.finite_hom_of_supp a b fun i hi x y ↦ hfin ⟨i, hi⟩ x y

/-- Finitely supported product functor `⊗_I δ_i : ⨂_I C_i ⥤ ⨂_I D_i` induced by an indexed family
of functors `δ : ∀ i, C i ⥤ D i`. -/
def finSuppProdFunctor {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] (δ : ∀ i, C i ⥤ D i) :
    FinSuppProdCat C ⥤ FinSuppProdCat D where
  obj a := { supp := a.supp, obj := fun i ha ↦ (δ i).obj (a.obj i ha) }
  map f := { supp_eq := f.supp_eq, mor := fun i ha hb ↦ (δ i).map (f.mor i ha hb) }
  map_id a := by ext i ha hb; exact (δ i).map_id (a.obj i ha)
  map_comp _ _ := by ext i ha hc; exact (δ i).map_comp _ _

@[simp, grind =]
lemma finSuppProdFunctor_obj_supp {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] (δ : ∀ i, C i ⥤ D i) (a : FinSuppProdCat C) :
    ((finSuppProdFunctor δ).obj a).supp = a.supp := rfl

@[simp, grind =]
lemma finSuppProdFunctor_obj_obj {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] (δ : ∀ i, C i ⥤ D i) (a : FinSuppProdCat C)
    (i : I) {ha : i ∈ a.supp} :
    ((finSuppProdFunctor δ).obj a).obj i ha = (δ i).obj (a.obj i ha) := rfl

@[simp]
lemma finSuppProdFunctor_map_supp_eq {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] (δ : ∀ i, C i ⥤ D i)
    {a b : FinSuppProdCat C} (f : a ⟶ b) : ((finSuppProdFunctor δ).map f).supp_eq = f.supp_eq := rfl

@[simp, grind =]
lemma finSuppProdFunctor_map_mor {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] (δ : ∀ i, C i ⥤ D i)
    {a b : FinSuppProdCat C} (f : a ⟶ b) (i : I) {ha : i ∈ a.supp} {hb : i ∈ b.supp} :
    ((finSuppProdFunctor δ).map f).mor i ha hb = (δ i).map (f.mor i ha hb) := rfl

@[simp]
theorem finSuppProdFunctor_id (C : I → Type u₁) [∀ i, Category.{v₁} (C i)] :
    finSuppProdFunctor (fun i : I ↦ 𝟭 (C i)) = 𝟭 (FinSuppProdCat C) := rfl

@[simp]
theorem finSuppProdFunctor_comp {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] {E : I → Type u₃} [∀ i, Category.{v₃} (E i)]
    (γ : ∀ i, C i ⥤ D i) (δ : ∀ i, D i ⥤ E i) :
    finSuppProdFunctor (fun i ↦ γ i ⋙ δ i) = finSuppProdFunctor γ ⋙ finSuppProdFunctor δ := rfl

/-- Finitely supported product category `⨂_I C` of a constant family with fiber `C`. -/
abbrev FinSuppProdConst (I : Type w) (C : Type u₁) : Type (max w u₁) :=
  FinSuppProdCat (fun _ : I ↦ C)

/-- Finitely supported product functor `⊗_I δ : ⨂_I C ⥤ ⨂_I D` of a single functor `δ : C ⥤ D`. -/
abbrev finSuppProdConstFunctor (I : Type w) {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (δ : C ⥤ D) :
    FinSuppProdConst I C ⥤ FinSuppProdConst I D := finSuppProdFunctor (fun _ : I ↦ δ)

@[simp]
theorem finSuppProdConstFunctor_id (I : Type w) (C : Type u₁) [Category.{v₁} C] :
    finSuppProdConstFunctor I (𝟭 C) = 𝟭 (FinSuppProdConst I C) := rfl

@[simp]
theorem finSuppProdConstFunctor_comp (I : Type w) {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] (γ : C ⥤ D) (δ : D ⥤ E) :
    finSuppProdConstFunctor I (γ ⋙ δ) =
      finSuppProdConstFunctor I γ ⋙ finSuppProdConstFunctor I δ := rfl

/-- Compatibility of `finSuppProdConstFunctor` with endofunctor iteration `functorIter`. -/
@[simp]
theorem finSuppProdConstFunctor_iter (I : Type w) {C : Type u₁} [Category.{v₁} C]
    (δ : C ⥤ C) (n : ℕ) :
    functorIter (finSuppProdConstFunctor I δ) n = finSuppProdConstFunctor I (functorIter δ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change functorIter (finSuppProdConstFunctor I δ) n ⋙ finSuppProdConstFunctor I δ =
      finSuppProdConstFunctor I (functorIter δ n ⋙ δ)
    rw [ih, finSuppProdConstFunctor_comp]

/-- If each coordinate functor image `(δ i)(hom(a_i, b_i))` has cardinality at most `1`, then the
product functor image `(⊗_I δ_i)(hom(a, b))` has cardinality at most `1`. -/
theorem functorHomImage_finSuppProd_encard_le_one {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] (δ : ∀ i, C i ⥤ D i) (a b : FinSuppProdCat C)
    (h : ∀ (i : I) (ha : i ∈ a.supp) (hb : i ∈ b.supp),
      (functorHomImage (δ i) (a.obj i ha) (b.obj i hb)).encard ≤ 1) :
    (functorHomImage (finSuppProdFunctor δ) a b).encard ≤ 1 := by
  rw [Set.encard_le_one_iff]; rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; ext i ha hb
  exact Set.encard_le_one_iff.mp (h i ha hb) _ _ ⟨f₁.mor i ha hb, rfl⟩ ⟨f₂.mor i ha hb, rfl⟩

/-! ### 2. Frankness and Condition (P) for Finitely Supported Products -/

/-- If each coordinate functor `δ i : C i ⥤ D i` is frank and each category `C i` is nonempty,
then `finSuppProdFunctor δ : FinSuppProdCat C ⥤ FinSuppProdCat D` is frank. -/
theorem IsFrank.finSuppProd {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] [∀ i, Nonempty (C i)]
    {δ : ∀ i, C i ⥤ D i} (hδ : ∀ i, IsFrank (δ i)) : IsFrank (finSuppProdFunctor δ) := by
  intro a b'
  by_cases hsupp : a.supp = b'.supp
  · choose b_obj hb_eq hb_surj using fun (i : I) (hb' : i ∈ b'.supp) ↦
      hδ i (a.obj i (hsupp.symm ▸ hb')) (b'.obj i hb')
    let b : FinSuppProdCat C := { supp := b'.supp, obj := b_obj }
    refine ⟨b, FinSuppProdCat.ext_of_supp_eq rfl fun i _ hb' ↦ hb_eq i hb', fun g ↦ ?_⟩
    choose f_mor hf_mor using fun (i : I) (ha : i ∈ a.supp) (hb : i ∈ b.supp) ↦
      hb_surj i hb (g.mor i ha hb)
    exact ⟨{ supp_eq := hsupp, mor := f_mor }, FinSuppProdCat.hom_ext hf_mor⟩
  · choose b_obj hb_eq _ using fun (i : I) (hb' : i ∈ b'.supp) ↦
      hδ i (Classical.arbitrary (C i)) (b'.obj i hb')
    exact ⟨{ supp := b'.supp, obj := b_obj },
      FinSuppProdCat.ext_of_supp_eq rfl fun i _ hb' ↦ hb_eq i hb',
      fun g ↦ False.elim (hsupp g.supp_eq)⟩

/-- Constant-family specialization of `IsFrank.finSuppProd`. -/
theorem IsFrank.finSuppProdConst (I : Type w) {C : Type u₁} [Category.{v₁} C] [Nonempty C]
    {D : Type u₂} [Category.{v₂} D] {δ : C ⥤ D} (hδ : IsFrank δ) :
    IsFrank (finSuppProdConstFunctor I δ) := IsFrank.finSuppProd fun _ ↦ hδ

private structure BinProdCat (C₁ : Type u₁) (C₂ : Type u₂) where
  fst : C₁
  snd : C₂

private instance instCategoryBinProdCat {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] : Category.{max v₁ v₂} (BinProdCat C₁ C₂) where
  Hom x y := (x.fst ⟶ y.fst) × (x.snd ⟶ y.snd)
  id x := (𝟙 x.fst, 𝟙 x.snd)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)

private def binProdFunctor {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
    {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
    (γ : C₁ ⥤ D₁) (δ : C₂ ⥤ D₂) : BinProdCat C₁ C₂ ⥤ BinProdCat D₁ D₂ where
  obj x := ⟨γ.obj x.fst, δ.obj x.snd⟩
  map f := (γ.map f.1, δ.map f.2)
  map_id x := Prod.ext (γ.map_id x.fst) (δ.map_id x.snd)
  map_comp f g := Prod.ext (γ.map_comp f.1 g.1) (δ.map_comp f.2 g.2)

private lemma isFrank_binProdFunctor {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {C₂ : Type u₃} [Category.{v₃} C₂]
    {D₂ : Type u₄} [Category.{v₄} D₂] {γ : C₁ ⥤ D₁} {δ : C₂ ⥤ D₂}
    (hγ : IsFrank γ) (hδ : IsFrank δ) : IsFrank (binProdFunctor γ δ) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁', b₂'⟩
  obtain ⟨b₁, rfl, hsurj₁⟩ := hγ a₁ b₁'; obtain ⟨b₂, rfl, hsurj₂⟩ := hδ a₂ b₂'
  refine ⟨⟨b₁, b₂⟩, rfl, fun ⟨g₁, g₂⟩ ↦ ?_⟩
  obtain ⟨f₁, rfl⟩ := hsurj₁ g₁; obtain ⟨f₂, rfl⟩ := hsurj₂ g₂; exact ⟨(f₁, f₂), rfl⟩

private lemma fulfillsPAt_binProd_fst {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {C₂ : Type u₃} [Category.{v₃} C₂]
    {γ : C₁ ⥤ D₁} {a₁ : C₁} (a₂ : C₂) [∀ y₂ : C₂, Finite (a₂ ⟶ y₂)] (hP₁ : FulfillsPAt γ a₁) :
    FulfillsPAt (binProdFunctor γ (𝟭 C₂)) ⟨a₁, a₂⟩ := by
  rintro ⟨b₁, b₂⟩ r; classical
  let _ : Fintype (a₂ ⟶ b₂) := Fintype.ofFinite (a₂ ⟶ b₂)
  let eqv := Fintype.equivFin ((a₂ ⟶ b₂) → Fin r)
  obtain ⟨c₁, hc₁⟩ := hP₁ b₁ (Fintype.card ((a₂ ⟶ b₂) → Fin r))
  refine ⟨⟨c₁, b₂⟩, fun χ ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := hc₁ (fun h₁ ↦ eqv (fun f₂ ↦ χ (h₁, f₂)))
  refine ⟨(g₁, 𝟙 b₂), fun ⟨f₁, f₂⟩ ⟨f₁', f₂'⟩ hmap ↦ ?_⟩
  cases (congr_arg Prod.snd hmap : f₂ = f₂')
  change χ (f₁ ≫ g₁, f₂ ≫ 𝟙 b₂) = χ (f₁' ≫ g₁, f₂ ≫ 𝟙 b₂); simp only [Category.comp_id]
  exact congr_fun (eqv.injective (hg₁ f₁ f₁' (congr_arg Prod.fst hmap))) f₂

private lemma fulfillsPAt_binProd_snd {D₁ : Type u₂} [Category.{v₂} D₁]
    {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
    (d₁ : D₁) [∀ y₁ : D₁, Finite (d₁ ⟶ y₁)] {δ : C₂ ⥤ D₂} {a₂ : C₂} (hP₂ : FulfillsPAt δ a₂) :
    FulfillsPAt (binProdFunctor (𝟭 D₁) δ) ⟨d₁, a₂⟩ := by
  rintro ⟨b₁', b₂⟩ r; classical
  let _ : Fintype (d₁ ⟶ b₁') := Fintype.ofFinite (d₁ ⟶ b₁')
  let eqv := Fintype.equivFin ((d₁ ⟶ b₁') → Fin r)
  obtain ⟨c₂, hc₂⟩ := hP₂ b₂ (Fintype.card ((d₁ ⟶ b₁') → Fin r))
  refine ⟨⟨b₁', c₂⟩, fun χ ↦ ?_⟩
  obtain ⟨g₂, hg₂⟩ := hc₂ (fun h₂ ↦ eqv (fun f₁ ↦ χ (f₁, h₂)))
  refine ⟨(𝟙 b₁', g₂), fun ⟨f₁, f₂⟩ ⟨f₁', f₂'⟩ hmap ↦ ?_⟩
  cases (congr_arg Prod.fst hmap : f₁ = f₁')
  change χ (f₁ ≫ 𝟙 b₁', f₂ ≫ g₂) = χ (f₁ ≫ 𝟙 b₁', f₂' ≫ g₂); simp only [Category.comp_id]
  exact congr_fun (eqv.injective (hg₂ f₂ f₂' (congr_arg Prod.snd hmap))) f₁

private lemma fulfillsPAt_binProd {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {C₂ : Type u₃} [Category.{v₃} C₂]
    {D₂ : Type u₄} [Category.{v₄} D₂] {γ : C₁ ⥤ D₁} {δ : C₂ ⥤ D₂}
    [∀ x₁ y₁ : C₁, Finite (x₁ ⟶ y₁)] [∀ x₂ y₂ : C₂, Finite (x₂ ⟶ y₂)]
    (hγ_frank : IsFrank γ) {a₁ : C₁} {a₂ : C₂}
    (hP₁ : FulfillsPAt γ a₁) (hP₂ : FulfillsPAt δ a₂) :
    FulfillsPAt (binProdFunctor γ δ) ⟨a₁, a₂⟩ := by
  have : Nonempty C₁ := ⟨a₁⟩
  have : ∀ y₁ : D₁, Finite (γ.obj a₁ ⟶ y₁) := fun y₁ ↦ hγ_frank.finite_hom (γ.obj a₁) y₁
  change FulfillsPAt (binProdFunctor γ (𝟭 C₂) ⋙ binProdFunctor (𝟭 D₁) δ) ⟨a₁, a₂⟩
  exact FulfillsPAt.comp_of_isFrank (isFrank_binProdFunctor hγ_frank isFrank_id)
    (fulfillsPAt_binProd_fst a₂ hP₁) (fulfillsPAt_binProd_snd (γ.obj a₁) hP₂)

private def SubProdCat {κ : Type w} (S : Finset κ) (C : κ → Type u₁) : Type (max w u₁) :=
  ∀ s : S, C s.1

private instance instCategorySubProdCat {κ : Type w} (S : Finset κ) (C : κ → Type u₁)
    [∀ k, Category.{v₁} (C k)] : Category.{max w v₁} (SubProdCat S C) where
  Hom x y := ∀ s : S, x s ⟶ y s
  id x s := 𝟙 (x s)
  comp f g s := f s ≫ g s

private instance instFiniteHomSubProdCat {κ : Type w} (S : Finset κ) (C : κ → Type u₁)
    [∀ k, Category.{v₁} (C k)] [∀ k (x y : C k), Finite (x ⟶ y)]
    (x y : SubProdCat S C) : Finite (x ⟶ y) := by
  classical
  let _ : ∀ s : S, Fintype (x s ⟶ y s) := fun s ↦ Fintype.ofFinite (x s ⟶ y s)
  exact Finite.of_fintype (∀ s : S, x s ⟶ y s)

private def subProdFunctor {κ : Type w} (S : Finset κ) {C : κ → Type u₁}
    [∀ k, Category.{v₁} (C k)] {D : κ → Type u₂} [∀ k, Category.{v₂} (D k)]
    (δ : ∀ k, C k ⥤ D k) : SubProdCat S C ⥤ SubProdCat S D where
  obj x s := (δ s.1).obj (x s)
  map f s := (δ s.1).map (f s)
  map_id x := funext fun s ↦ (δ s.1).map_id (x s)
  map_comp f g := funext fun s ↦ (δ s.1).map_comp (f s) (g s)

private def castCatObj {κ : Type w} {C : κ → Type u₁} {k₁ k₂ : κ} (h : k₁ = k₂)
    (x : C k₁) : C k₂ := h ▸ x

private def castCatHom {κ : Type w} {C : κ → Type u₁} [∀ k, Category.{v₁} (C k)]
    {k₁ k₂ : κ} (h : k₁ = k₂) {x y : C k₁} (f : x ⟶ y) : castCatObj h x ⟶ castCatObj h y := by
  subst h; exact f

private lemma fulfillsPAt_subProdFunctor {κ : Type w} (S : Finset κ) {C : κ → Type u₁}
    [∀ k, Category.{v₁} (C k)] {D : κ → Type u₂} [∀ k, Category.{v₂} (D k)]
    [∀ k (x y : C k), Finite (x ⟶ y)] {δ : ∀ k, C k ⥤ D k}
    (hδ_frank : ∀ k, IsFrank (δ k)) (a₀ : ∀ k, C k) (hP : ∀ k, FulfillsPAt (δ k) (a₀ k)) :
    FulfillsPAt (subProdFunctor S δ) (fun s : S ↦ a₀ s.1) := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine fun b _ ↦ ⟨b, fun _ ↦ ⟨𝟙 b, fun f₁ f₂ _ ↦ ?_⟩⟩
    rw [show f₁ = f₂ from funext fun s ↦ (Finset.notMem_empty s.1 s.2).elim]
  | @insert k₀ S hk₀ ih =>
    intro b r
    let aIns : SubProdCat (insert k₀ S) C := fun s ↦ a₀ s.1
    let aS : SubProdCat S C := fun s ↦ a₀ s.1
    let b_pair : BinProdCat (C k₀) (SubProdCat S C) :=
      ⟨b ⟨k₀, Finset.mem_insert_self k₀ S⟩, fun s ↦ b ⟨s.1, Finset.mem_insert_of_mem s.2⟩⟩
    obtain ⟨⟨c₀, cS⟩, hc⟩ := fulfillsPAt_binProd (hδ_frank k₀) (hP k₀) ih b_pair r
    let c : SubProdCat (insert k₀ S) C := fun s ↦
      if hs : s.1 = k₀ then castCatObj hs.symm c₀
      else cS ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left hs⟩
    let toHom (fp : (⟨a₀ k₀, aS⟩ : BinProdCat (C k₀) (SubProdCat S C)) ⟶ ⟨c₀, cS⟩) :
        aIns ⟶ c := fun s ↦
      if hs : s.1 = k₀ then
        eqToHom (by rcases s with ⟨k, _⟩; dsimp only at hs; subst hs; rfl) ≫
          castCatHom hs.symm fp.1 ≫ eqToHom (by change castCatObj _ _ = dite _ _ _; split_ifs; rfl)
      else fp.2 ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left hs⟩ ≫
        eqToHom (by change cS _ = dite _ _ _; split_ifs; rfl)
    refine ⟨c, fun χ ↦ ?_⟩
    obtain ⟨g_pair, hg⟩ := hc (fun fp ↦ χ (toHom fp))
    let g : b ⟶ c := fun s ↦
      if hs : s.1 = k₀ then
        eqToHom (by rcases s with ⟨k, _⟩; dsimp only at hs; subst hs; rfl) ≫
          castCatHom hs.symm g_pair.1 ≫
          eqToHom (by change castCatObj _ _ = dite _ _ _; split_ifs; rfl)
      else g_pair.2 ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left hs⟩ ≫
        eqToHom (by change cS _ = dite _ _ _; split_ifs; rfl)
    let toPair (f : aIns ⟶ b) : (⟨a₀ k₀, aS⟩ : BinProdCat (C k₀) (SubProdCat S C)) ⟶ b_pair :=
      (f ⟨k₀, Finset.mem_insert_self k₀ S⟩, fun s ↦ f ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
    refine ⟨g, fun f₁ f₂ hmap ↦ ?_⟩
    have hcomp_eq : ∀ f : aIns ⟶ b, toHom (toPair f ≫ g_pair) = f ≫ g := by
      intro f; funext ⟨k, hk⟩
      change toHom (f ⟨k₀, _⟩ ≫ g_pair.1, fun s : S ↦ f ⟨s.1, _⟩ ≫ g_pair.2 s) ⟨k, hk⟩ =
        f ⟨k, hk⟩ ≫ g ⟨k, hk⟩
      by_cases hkk : k = k₀
      · subst hkk; cases (Subsingleton.elim hk (Finset.mem_insert_self k S))
        dsimp only [toHom, g, castCatHom, castCatObj, aIns, b_pair, c]; simp
      · dsimp only [toHom, g]; simp only [hkk, ↓reduceDIte, Category.assoc]
    have hχ := hg (toPair f₁) (toPair f₂) (Prod.ext
      (congr_fun hmap ⟨k₀, Finset.mem_insert_self k₀ S⟩)
      (funext fun s ↦ congr_fun hmap ⟨s.1, Finset.mem_insert_of_mem s.2⟩))
    rwa [hcomp_eq f₁, hcomp_eq f₂] at hχ

/-- Transfer of condition (P) to finitely supported products: if each `δ i : C i ⥤ D i` is frank,
all hom-types in `C i` are finite for `i ∈ a.supp`, and `δ i` fulfills (P) at `a_i` for each
`i ∈ a.supp`, then `finSuppProdFunctor δ` fulfills (P) at `a`. -/
theorem FulfillsPAt.finSuppProd {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] {δ : ∀ i : I, C i ⥤ D i}
    (hδ_frank : ∀ i, IsFrank (δ i)) (a : FinSuppProdCat C)
    [hfin : ∀ (s : a.supp) (x y : C s.1), Finite (x ⟶ y)]
    (hP : ∀ i (hi : i ∈ a.supp), FulfillsPAt (δ i) (a.obj i hi)) :
    FulfillsPAt (finSuppProdFunctor δ) a := by
  intro b
  by_cases hsupp : a.supp = b.supp
  · intro r
    let κ := { i : I // i ∈ a.supp }
    obtain ⟨c_sub, hc_sub⟩ := fulfillsPAt_subProdFunctor (Finset.univ : Finset κ)
      (fun s ↦ hδ_frank s.1) (fun s ↦ a.obj s.1 s.2) (fun s ↦ hP s.1 s.2)
      (fun u ↦ b.obj u.1.1 (hsupp ▸ u.1.2)) r
    let c : FinSuppProdCat C :=
      { supp := a.supp, obj := fun i hi ↦ c_sub ⟨⟨i, hi⟩, Finset.mem_univ _⟩ }
    refine ⟨c, fun χ ↦ ?_⟩
    let a_sub : SubProdCat (Finset.univ : Finset κ) (fun s : κ ↦ C s.1) :=
      fun u ↦ a.obj u.1.1 u.1.2
    let liftAC (h : a_sub ⟶ c_sub) : a ⟶ c :=
      { supp_eq := rfl, mor := fun i ha _ ↦ h ⟨⟨i, ha⟩, Finset.mem_univ _⟩ }
    obtain ⟨g_sub, hg_sub⟩ := hc_sub (fun h ↦ χ (liftAC h))
    exact ⟨{ supp_eq := hsupp.symm,
             mor := fun i hb _ ↦ g_sub ⟨⟨i, hsupp.symm ▸ hb⟩, Finset.mem_univ _⟩ },
      fun f₁ f₂ hmap ↦ hg_sub (fun u ↦ f₁.mor u.1.1 u.1.2 (hsupp ▸ u.1.2))
        (fun u ↦ f₂.mor u.1.1 u.1.2 (hsupp ▸ u.1.2))
        (funext fun u ↦ congr_arg (fun m ↦ m.mor u.1.1 u.1.2 (hsupp ▸ u.1.2)) hmap)⟩
  · exact fun _ ↦ ⟨b, fun _ ↦ ⟨𝟙 b, fun f₁ _ _ ↦
      (FinSuppProdCat.isEmpty_hom_of_supp_ne hsupp).elim f₁⟩⟩

/-- Global transfer of condition (P) to finitely supported products when all coordinate functors
are frank, fulfill (P), and have finite domain hom-types. -/
theorem FulfillsP.finSuppProd {C : I → Type u₁} [∀ i, Category.{v₁} (C i)]
    {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] {δ : ∀ i : I, C i ⥤ D i}
    [∀ i (x y : C i), Finite (x ⟶ y)]
    (hδ_frank : ∀ i, IsFrank (δ i)) (hP : ∀ i, FulfillsP (δ i)) :
    FulfillsP (finSuppProdFunctor δ) :=
  fun a b ↦ FulfillsPAt.finSuppProd hδ_frank a (fun i _ ↦ (hP i).atObj _) b

/-- Constant-family specialization of `FulfillsPAt.finSuppProd`. -/
theorem FulfillsPAt.finSuppProdConst (I : Type w) {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {δ : C ⥤ D} [∀ x y : C, Finite (x ⟶ y)]
    (hδ_frank : IsFrank δ) (a : FinSuppProdConst I C)
    (hP : ∀ i (hi : i ∈ a.supp), FulfillsPAt δ (a.obj i hi)) :
    FulfillsPAt (finSuppProdConstFunctor I δ) a :=
  FulfillsPAt.finSuppProd (fun _ ↦ hδ_frank) a hP

/-- Constant-family specialization of `FulfillsP.finSuppProd`. -/
theorem FulfillsP.finSuppProdConst (I : Type w) {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {δ : C ⥤ D} [∀ x y : C, Finite (x ⟶ y)]
    (hδ_frank : IsFrank δ) (hP : FulfillsP δ) :
    FulfillsP (finSuppProdConstFunctor I δ) :=
  FulfillsP.finSuppProd (fun _ ↦ hδ_frank) (fun _ ↦ hP)

end FinSuppProd

/-! ### 3. Auxiliary Category `P`, Endofunctor `∂_P`, and Corestricted Subcategory `P₀` -/

section CategoryP

/-- Predicate for unit-step monotone surjections `p : [m] → [l]`, represented on `ℤ → ℤ`. -/
def IsUnitStepSurj (l m : ℕ) (p : ℤ → ℤ) : Prop :=
  (∀ w ∈ natInterval l, ∃ t ∈ natInterval m, p t = w) ∧
    ∀ j, j ∈ natInterval m → j + 1 ∈ natInterval m → p j ≤ p (j + 1) ∧ p (j + 1) ≤ p j + 1

/-- Predicate for 3-interval piecewise-constant maps `x : [l] → [k]` with prescribed endpoint
values `firstVal` on `[1, a]`, a constant value on `[a + 1, b - 1]`, and `lastVal` on `[b, l]`
for some `1 ≤ a < a + 1 < b ≤ l`. -/
def IsThreePiece (l : ℕ) (firstVal lastVal : ℤ) (x : ℤ → ℤ) : Prop :=
  ∃ a b : ℤ, 1 ≤ a ∧ a + 1 < b ∧ b ≤ (l : ℤ) ∧
    (∀ t ∈ natInterval l, t ≤ a → x t = firstVal) ∧
    (∀ t₁ ∈ natInterval l, ∀ t₂ ∈ natInterval l,
      a + 1 ≤ t₁ → t₁ ≤ b - 1 → a + 1 ≤ t₂ → t₂ ≤ b - 1 → x t₁ = x t₂) ∧
    (∀ t ∈ natInterval l, b ≤ t → x t = lastVal)

private lemma IsThreePiece.congr {l : ℕ} {v₁ v₂ : ℤ} {f g : ℤ → ℤ}
    (heq : ∀ t ∈ natInterval l, f t = g t) (hf : IsThreePiece l v₁ v₂ f) :
    IsThreePiece l v₁ v₂ g := by
  obtain ⟨a, b, ha1, hab, hbl, hf1, hfm, hf2⟩ := hf
  exact ⟨a, b, ha1, hab, hbl,
    fun t ht hta ↦ (heq t ht).symm.trans (hf1 t ht hta),
    fun t₁ ht₁ t₂ ht₂ h1 h2 h3 h4 ↦
      (heq t₁ ht₁).symm.trans ((hfm t₁ ht₁ t₂ ht₂ h1 h2 h3 h4).trans (heq t₂ ht₂)),
    fun t ht hbt ↦ (heq t ht).symm.trans (hf2 t ht hbt)⟩

private lemma IsUnitStepSurj.monotone {l m : ℕ} {p : ℤ → ℤ} (hp : IsUnitStepSurj l m p)
    {t₁ t₂ : ℤ} (ht₁ : t₁ ∈ natInterval m) (ht₂ : t₂ ∈ natInterval m) (hle : t₁ ≤ t₂) :
    p t₁ ≤ p t₂ := by
  obtain ⟨d, rfl⟩ := Int.le.dest hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hmid : t₁ + (d : ℤ) ∈ natInterval m := by
      simp only [mem_natInterval] at ht₁ ht₂ ⊢; push_cast at ht₂; omega
    have hnext : t₁ + (d : ℤ) + 1 ∈ natInterval m := by
      simp only [mem_natInterval] at ht₁ ht₂ ⊢; push_cast at ht₂; omega
    rw [show t₁ + ↑(d + 1) = t₁ + (d : ℤ) + 1 by push_cast; omega]
    exact (ih hmid (by omega)).trans (hp.2 (t₁ + (d : ℤ)) hmid hnext).1

private lemma IsUnitStepSurj.le_length {l m : ℕ} {p : ℤ → ℤ} (hp : IsUnitStepSurj l m p) :
    l ≤ m := by
  classical
  have hsub : finsetNatInterval l ⊆ (finsetNatInterval m).image p := fun w hw ↦ by
    obtain ⟨t, ht, rfl⟩ := hp.1 w (mem_finsetNatInterval.mp hw)
    exact Finset.mem_image_of_mem p (mem_finsetNatInterval.mpr ht)
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma IsUnitStepSurj.apply_one {l m : ℕ} (hl : 1 ≤ l) {p : ℤ → ℤ}
    (hp : IsUnitStepSurj l m p) (hp_lo : ∀ t ∈ natInterval m, 1 ≤ p t) : p 1 = 1 := by
  have hm : 1 ≤ m := le_trans hl hp.le_length
  obtain ⟨s, hs, hps⟩ := hp.1 1 ⟨le_rfl, by omega⟩
  have h1 : (1 : ℤ) ∈ natInterval m := ⟨le_rfl, by omega⟩
  have := hp.monotone h1 hs hs.1; have := hp_lo 1 h1; omega

private lemma IsUnitStepSurj.apply_last {l m : ℕ} (hl : 1 ≤ l) {p : ℤ → ℤ}
    (hp : IsUnitStepSurj l m p) (hp_hi : ∀ t ∈ natInterval m, p t ≤ (l : ℤ)) :
    p (m : ℤ) = (l : ℤ) := by
  have hm : 1 ≤ m := le_trans hl hp.le_length
  obtain ⟨s, hs, hps⟩ := hp.1 (l : ℤ) ⟨by omega, le_rfl⟩
  have hm_mem : (m : ℤ) ∈ natInterval m := ⟨by omega, le_rfl⟩
  have := hp.monotone hs hm_mem hs.2; have := hp_hi (m : ℤ) hm_mem; omega

private lemma IsUnitStepSurj.exists_cutoff {l m : ℕ} {p : ℤ → ℤ} (hp : IsUnitStepSurj l m p)
    (hmaps : ∀ t ∈ natInterval m, p t ∈ natInterval l) {v : ℤ} (hv1 : 1 ≤ v) (hvl : v < (l : ℤ)) :
    ∃ j : ℤ, 1 ≤ j ∧ j < (m : ℤ) ∧ (∀ t ∈ natInterval m, t ≤ j ↔ p t ≤ v) := by
  have hl : 1 ≤ l := by omega
  have hm : 1 ≤ m := le_trans hl hp.le_length
  let Sv : Finset ℤ := (finsetNatInterval m).filter (fun t ↦ p t ≤ v)
  have h1_Sv : (1 : ℤ) ∈ Sv := Finset.mem_filter.mpr ⟨mem_finsetNatInterval.mpr ⟨le_rfl, by omega⟩,
    by rw [hp.apply_one hl fun t ht ↦ (hmaps t ht).1]; exact hv1⟩
  let j : ℤ := Sv.max' ⟨1, h1_Sv⟩
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem Sv ⟨1, h1_Sv⟩)
  have hj_nt : j ∈ natInterval m := mem_finsetNatInterval.mp hj_mem.1
  have hjm : j < (m : ℤ) := by
    by_contra hge
    have hjm_le : j ≤ (m : ℤ) := hj_nt.2
    have heq : j = (m : ℤ) := by omega
    have hpm := hp.apply_last hl fun t ht ↦ (hmaps t ht).2
    have hle_v : p (m : ℤ) ≤ v := heq ▸ hj_mem.2
    omega
  exact ⟨j, Finset.le_max' Sv 1 h1_Sv, hjm, fun t ht ↦
    ⟨fun htj ↦ (hp.monotone ht hj_nt htj).trans hj_mem.2,
     fun hpt ↦ Finset.le_max' Sv t (Finset.mem_filter.mpr ⟨mem_finsetNatInterval.mpr ht, hpt⟩)⟩⟩

private lemma IsThreePiece.comp_unitStepSurj {l m : ℕ} {v₁ v₂ : ℤ} {x p fg : ℤ → ℤ}
    (hx : IsThreePiece l v₁ v₂ x) (hp : IsUnitStepSurj l m p)
    (hp_maps : ∀ t ∈ natInterval m, p t ∈ natInterval l)
    (hfg : ∀ t ∈ natInterval m, fg t = x (p t)) : IsThreePiece m v₁ v₂ fg := by
  obtain ⟨a, b, ha1, hab, hbl, hfirst, hmid, hlast⟩ := hx
  obtain ⟨a', ha'1, ha'm, ha'_iff⟩ := hp.exists_cutoff hp_maps ha1 (by omega)
  obtain ⟨b₀, hb₀1, hb₀m, hb₀_iff⟩ := hp.exists_cutoff hp_maps (v := b - 1) (by omega) (by omega)
  have ha'b₀ : a' < b₀ := by
    have ha'_nt : a' ∈ natInterval m := ⟨ha'1, by omega⟩
    have ha'1_nt : a' + 1 ∈ natInterval m := ⟨by omega, by omega⟩
    have := (ha'_iff a' ha'_nt).mp le_rfl; have := (hp.2 a' ha'_nt ha'1_nt).2
    have := (hb₀_iff (a' + 1) ha'1_nt).mpr (by omega); omega
  refine ⟨a', b₀ + 1, ha'1, by omega, by omega,
    fun t ht hta' ↦ by rw [hfg t ht]; exact hfirst (p t) (hp_maps t ht) ((ha'_iff t ht).mp hta'),
    fun t₁ ht₁ t₂ ht₂ h1lo h1hi h2lo h2hi ↦ ?_, fun t ht hbt ↦ ?_⟩
  · rw [hfg t₁ ht₁, hfg t₂ ht₂]
    have hn1 : ¬ p t₁ ≤ a := fun h ↦ by have := (ha'_iff t₁ ht₁).mpr h; omega
    have hn2 : ¬ p t₂ ≤ a := fun h ↦ by have := (ha'_iff t₂ ht₂).mpr h; omega
    exact hmid (p t₁) (hp_maps t₁ ht₁) (p t₂) (hp_maps t₂ ht₂)
      (by omega) ((hb₀_iff t₁ ht₁).mp (by omega)) (by omega) ((hb₀_iff t₂ ht₂).mp (by omega))
  · rw [hfg t ht]
    have hnb : ¬ p t ≤ b - 1 := fun h ↦ by have := (hb₀_iff t ht).mpr h; omega
    exact hlast (p t) (hp_maps t ht) (by omega)

/-- Object `(k, i)` of the auxiliary category `P`, where `k : ℕ`, `tag : Fin 3` (`i ∈ {0, 1, 2}`),
`1 ≤ k` if `i ∈ {0, 2}`, and `2 ≤ k` if `i = 1`. -/
@[ext]
structure CatP where
  /-- Positive integer parameter `k` specifying the interval `[k] = [1, k]`. -/
  k : ℕ
  /-- Second coordinate `i ∈ {0, 1, 2}`. -/
  tag : Fin 3
  /-- Domain constraint: `1 ≤ k` for `i ∈ {0, 2}`, and `2 ≤ k` for `i = 1`. -/
  valid : ((tag.val = 0 ∨ tag.val = 2) ∧ 1 ≤ k) ∨ (tag.val = 1 ∧ 2 ≤ k)
  deriving DecidableEq

/-- Every object `(k, i)` of `CatP` satisfies `1 ≤ k`. -/
lemma CatP.one_le_k (x : CatP) : 1 ≤ x.k := by rcases x.valid with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega

/-- Every object `(k, 1)` of `CatP` satisfies `2 ≤ k`. -/
lemma CatP.two_le_k_of_tag_one {x : CatP} (h : x.tag.val = 1) : 2 ≤ x.k := by
  rcases x.valid with ⟨h02, _⟩ | ⟨_, hk⟩ <;> omega

/-- Constructor for objects `(k, 0)` of `CatP` with `1 ≤ k`. -/
def CatP.mk0 (k : ℕ) (hk : 1 ≤ k) : CatP := ⟨k, ⟨0, by decide⟩, Or.inl ⟨Or.inl rfl, hk⟩⟩

/-- Constructor for objects `(k, 1)` of `CatP` with `2 ≤ k`. -/
def CatP.mk1 (k : ℕ) (hk : 2 ≤ k) : CatP := ⟨k, ⟨1, by decide⟩, Or.inr ⟨rfl, hk⟩⟩

/-- Constructor for objects `(l, 2)` of `CatP` with `1 ≤ l`. -/
def CatP.mk2 (l : ℕ) (hl : 1 ≤ l) : CatP := ⟨l, ⟨2, by decide⟩, Or.inl ⟨Or.inr rfl, hl⟩⟩

@[simp] lemma CatP.mk0_k (k : ℕ) (hk : 1 ≤ k) : (CatP.mk0 k hk).k = k := rfl
@[simp] lemma CatP.mk0_tag (k : ℕ) (hk : 1 ≤ k) : (CatP.mk0 k hk).tag = ⟨0, by decide⟩ := rfl
@[simp] lemma CatP.mk1_k (k : ℕ) (hk : 2 ≤ k) : (CatP.mk1 k hk).k = k := rfl
@[simp] lemma CatP.mk1_tag (k : ℕ) (hk : 2 ≤ k) : (CatP.mk1 k hk).tag = ⟨1, by decide⟩ := rfl
@[simp] lemma CatP.mk2_k (l : ℕ) (hl : 1 ≤ l) : (CatP.mk2 l hl).k = l := rfl
@[simp] lemma CatP.mk2_tag (l : ℕ) (hl : 1 ≤ l) : (CatP.mk2 l hl).tag = ⟨2, by decide⟩ := rfl

instance instInhabitedCatP : Inhabited CatP := ⟨CatP.mk0 1 le_rfl⟩

/-- Defining condition for an interval map `f : ℤ → ℤ` (supported on `[y.k]` with values in
`[x.k]`) to represent a morphism `x ⟶ y` in `CatP`. -/
def CatPMorCond (x y : CatP) (f : ℤ → ℤ) : Prop :=
  (x.tag.val = 2 ∧ y.tag.val = 2 ∧ IsUnitStepSurj x.k y.k f) ∨
  (x.tag.val = 1 ∧ y.tag.val = 2 ∧ IsThreePiece y.k (x.k : ℤ) ((x.k : ℤ) - 1) f) ∨
  (x.tag.val = 0 ∧ y.tag.val = 2 ∧ IsThreePiece y.k (x.k : ℤ) (x.k : ℤ) f) ∨
  ((x.tag.val = 0 ∨ x.tag.val = 1) ∧ x = y ∧ ∀ t ∈ natInterval y.k, f t = t)

/-- Morphism in `CatP` from `x` to `y`, represented by its underlying function `val : ℤ → ℤ`
mapping `natInterval y.k` into `natInterval x.k` and normalized to `0` outside `natInterval y.k`. -/
@[ext]
structure CatPHom (x y : CatP) where
  /-- Underlying integer map representing `[y.k] → [x.k]`, extended by `0` outside `[y.k]`. -/
  val : ℤ → ℤ
  /-- Canonical support normalization outside `natInterval y.k`. -/
  support_zero : ∀ t, t ∉ natInterval y.k → val t = 0
  /-- Range condition mapping `natInterval y.k` into `natInterval x.k`. -/
  maps_to : ∀ t ∈ natInterval y.k, val t ∈ natInterval x.k
  /-- Morphism condition determined by `(x.tag, y.tag)`. -/
  cond : CatPMorCond x y val

private lemma catPMorCond_congr {x y : CatP} {f g : ℤ → ℤ}
    (heq : ∀ t ∈ natInterval y.k, f t = g t) (hf : CatPMorCond x y f) : CatPMorCond x y g := by
  rcases hf with ⟨hx2, hy2, hsurj, hstep⟩ | ⟨hx1, hy2, hf3⟩ | ⟨hx0, hy2, hf3⟩ | ⟨hx01, hxy, hfid⟩
  · refine Or.inl ⟨hx2, hy2, fun w hw ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
    · obtain ⟨t, ht, hpt⟩ := hsurj w hw; exact ⟨t, ht, (heq t ht).symm.trans hpt⟩
    · rw [← heq j hj1, ← heq (j + 1) hj2]; exact hstep j hj1 hj2
  · exact Or.inr (Or.inl ⟨hx1, hy2, hf3.congr heq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx0, hy2, hf3.congr heq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx01, hxy, fun t ht ↦ (heq t ht).symm.trans (hfid t ht)⟩))

private lemma catPMorCond_id (x : CatP) :
    CatPMorCond x x (fun t ↦ if 1 ≤ t ∧ t ≤ (x.k : ℤ) then t else 0) := by
  have htag := x.tag.isLt
  rcases Nat.lt_trichotomy x.tag.val 1 with h0 | h1 | h2
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inl (by omega), rfl, fun t ht ↦ by
      rw [mem_natInterval] at ht; simp [ht]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inr h1, rfl, fun t ht ↦ by
      rw [mem_natInterval] at ht; simp [ht]⟩))
  · refine Or.inl ⟨by omega, by omega, fun w hw ↦ ⟨w, hw, ?_⟩, fun j hj1 hj2 ↦ ?_⟩
    · rw [mem_natInterval] at hw; simp [hw]
    · rw [mem_natInterval] at hj1 hj2; simp only [hj1, hj2, and_self, ↓reduceIte]; omega

private lemma unitStep_of_hom_from_tag_two {y z : CatP} (hy2 : y.tag.val = 2)
    (g : CatPHom y z) : z.tag.val = 2 ∧ IsUnitStepSurj y.k z.k g.val := by
  rcases g.cond with ⟨_, hz2, hgp⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h01, _, _⟩
  · exact ⟨hz2, hgp⟩
  · omega
  · omega
  · rcases h01 with h | h <;> omega

private lemma catPMorCond_comp {x y z : CatP} (f : CatPHom x y) (g : CatPHom y z) :
    CatPMorCond x z (fun t ↦ if 1 ≤ t ∧ t ≤ (z.k : ℤ) then f.val (g.val t) else 0) := by
  have hfg : ∀ t ∈ natInterval z.k,
      (if 1 ≤ t ∧ t ≤ (z.k : ℤ) then f.val (g.val t) else 0) = f.val (g.val t) := fun t ht ↦ by
    rw [mem_natInterval] at ht; simp [ht]
  rcases f.cond with ⟨hx2, hy2, hfp⟩ | ⟨hx1, hy2, hfp⟩ | ⟨hx0, hy2, hfp⟩ | ⟨hx01, rfl, hfid⟩
  · obtain ⟨hz2, hgp⟩ := unitStep_of_hom_from_tag_two hy2 g
    refine Or.inl ⟨hx2, hz2, fun w hw ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
    · obtain ⟨u, hu, hfu⟩ := hfp.1 w hw; obtain ⟨t, ht, hgt⟩ := hgp.1 u hu
      refine ⟨t, ht, ?_⟩; dsimp only; rw [hfg t ht, hgt, hfu]
    · dsimp only; rw [hfg j hj1, hfg (j + 1) hj2]
      rcases Int.lt_or_eq_of_le (hgp.2 j hj1 hj2).1 with hlt | heq
      · have hgj : g.val (j + 1) = g.val j + 1 := by have := (hgp.2 j hj1 hj2).2; omega
        rw [hgj]; exact hfp.2 (g.val j) (g.maps_to j hj1) (hgj ▸ g.maps_to (j + 1) hj2)
      · rw [← heq]; omega
  · obtain ⟨hz2, hgp⟩ := unitStep_of_hom_from_tag_two hy2 g
    exact Or.inr (Or.inl ⟨hx1, hz2, hfp.comp_unitStepSurj hgp g.maps_to hfg⟩)
  · obtain ⟨hz2, hgp⟩ := unitStep_of_hom_from_tag_two hy2 g
    exact Or.inr (Or.inr (Or.inl ⟨hx0, hz2, hfp.comp_unitStepSurj hgp g.maps_to hfg⟩))
  · refine catPMorCond_congr (fun t ht ↦ ?_) g.cond
    rw [hfg t ht, hfid (g.val t) (g.maps_to t ht)]

instance instCategoryCatP : Category CatP where
  Hom x y := CatPHom x y
  id x :=
    { val := fun t ↦ if 1 ≤ t ∧ t ≤ (x.k : ℤ) then t else 0
      support_zero := fun t ht ↦ by rw [mem_natInterval] at ht; simp [ht]
      maps_to := fun t ht ↦ by rw [mem_natInterval] at ht ⊢; simp [ht]
      cond := by exact catPMorCond_id x }
  comp {x y z} f g :=
    { val := fun t ↦ if 1 ≤ t ∧ t ≤ (z.k : ℤ) then f.val (g.val t) else 0
      support_zero := fun t ht ↦ by rw [mem_natInterval] at ht; simp [ht]
      maps_to := fun t ht ↦ by
        have ht' := mem_natInterval.mp ht; simp only [ht', and_self, ↓reduceIte]
        exact f.maps_to (g.val t) (g.maps_to t ht)
      cond := by exact catPMorCond_comp f g }
  id_comp {x y} f := CatPHom.ext <| funext fun t ↦ by
    by_cases ht : 1 ≤ t ∧ t ≤ (y.k : ℤ)
    · dsimp only; simp [ht, mem_natInterval.mp (f.maps_to t ht)]
    · dsimp only; simp [ht, f.support_zero t (by rwa [mem_natInterval])]
  comp_id {x y} f := CatPHom.ext <| funext fun t ↦ by
    by_cases ht : 1 ≤ t ∧ t ≤ (y.k : ℤ)
    · dsimp only; simp [ht]
    · dsimp only; simp [ht, f.support_zero t (by rwa [mem_natInterval])]
  assoc {w x y z} f g h := CatPHom.ext <| funext fun t ↦ by
    by_cases ht : 1 ≤ t ∧ t ≤ (z.k : ℤ)
    · dsimp only; simp [ht, mem_natInterval.mp (h.maps_to t ht)]
    · dsimp only; simp [ht]

/-- Extensionality for morphisms in `CatP` via pointwise agreement on `natInterval y.k`. -/
@[ext]
theorem CatP.hom_ext {x y : CatP} {f g : x ⟶ y}
    (h : ∀ t ∈ natInterval y.k, f.val t = g.val t) : f = g := by
  refine CatPHom.ext (funext fun t ↦ ?_)
  by_cases ht : t ∈ natInterval y.k
  · exact h t ht
  · exact (f.support_zero t ht).trans (g.support_zero t ht).symm

@[simp]
lemma CatP.id_val_of_mem (x : CatP) {t : ℤ} (ht : t ∈ natInterval x.k) :
    (𝟙 x : x ⟶ x).val t = t := by
  rw [mem_natInterval] at ht; change (if 1 ≤ t ∧ t ≤ (x.k : ℤ) then t else 0) = t; simp [ht]

@[simp]
lemma CatP.comp_val_of_mem {x y z : CatP} (f : x ⟶ y) (g : y ⟶ z) {t : ℤ}
    (ht : t ∈ natInterval z.k) : (f ≫ g).val t = f.val (g.val t) := by
  rw [mem_natInterval] at ht
  change (if 1 ≤ t ∧ t ≤ (z.k : ℤ) then f.val (g.val t) else 0) = f.val (g.val t); simp [ht]

/-- Typed interval function `natInterval y.k → natInterval x.k` induced by `f : x ⟶ y` in `CatP`. -/
def CatPHom.toFun {x y : CatP} (f : x ⟶ y) : natInterval y.k → natInterval x.k :=
  fun t ↦ ⟨f.val t.1, f.maps_to t.1 t.2⟩

@[simp]
lemma CatPHom.coe_toFun {x y : CatP} (f : x ⟶ y) (t : natInterval y.k) :
    (f.toFun t : ℤ) = f.val t.1 := rfl

@[simp, grind =]
lemma CatP.id_toFun (x : CatP) : (𝟙 x : x ⟶ x).toFun = id := by
  ext t; simp [CatPHom.toFun, CatP.id_val_of_mem x t.2]

@[simp, grind =]
lemma CatP.comp_toFun {x y z : CatP} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).toFun = f.toFun ∘ g.toFun := by
  ext t; simp [CatPHom.toFun, CatP.comp_val_of_mem f g t.2]

/-- All hom-types in `CatP` are finite. -/
instance instFiniteHomCatP (x y : CatP) : Finite (x ⟶ y) :=
  Finite.of_injective
    (fun (f : x ⟶ y) (t : finsetNatInterval y.k) ↦
      (⟨f.val t.1, mem_finsetNatInterval.mpr (f.maps_to t.1 (mem_finsetNatInterval.mp t.2))⟩ :
        finsetNatInterval x.k))
    fun _ _ hfg ↦ CatP.hom_ext fun t ht ↦
      congr_arg Subtype.val (congr_fun hfg ⟨t, mem_finsetNatInterval.mpr ht⟩)

/-! #### Constructors and Accessors for `CatP` Morphisms -/

/-- Any object `z : CatP` receiving a morphism from `(l, 2)` satisfies `z.tag.val = 2` and
`l ≤ z.k`. -/
theorem CatP.tag_eq_two_of_hom_from_mk2 {l : ℕ} {hl : 1 ≤ l} {z : CatP}
    (p : CatP.mk2 l hl ⟶ z) : z.tag.val = 2 ∧ l ≤ z.k :=
  let ⟨hz2, hp⟩ := unitStep_of_hom_from_tag_two rfl p
  ⟨hz2, hp.le_length⟩

/-- Underlying surjectivity of `p.toFun` for any morphism `p : x ⟶ y` in `CatP` with
`x.tag.val = 2`. -/
theorem CatPHom.surjective_of_tag_two {x y : CatP} (hx : x.tag.val = 2)
    (p : x ⟶ y) : Function.Surjective p.toFun := fun w ↦
  let ⟨t, ht, hpt⟩ := (unitStep_of_hom_from_tag_two hx p).2.1 w.1 w.2
  ⟨⟨t, ht⟩, Subtype.ext hpt⟩

/-- Unit-step monotonicity of any morphism `p : x ⟶ y` in `CatP` with `x.tag.val = 2`. -/
theorem CatPHom.unit_step_of_tag_two {x y : CatP} (hx : x.tag.val = 2) (p : x ⟶ y) :
    IsUnitStepSurj x.k y.k p.val := (unitStep_of_hom_from_tag_two hx p).2

/-- Constructor for 3-piece morphisms `(k₁, 1) ⟶ (m, 2)` in `CatP` taking value `k₁` on `[1, a]`,
constant value `c` on `[a + 1, b - 1]`, and `k₁ - 1` on `[b, m]`. -/
def CatP.mkThreePieceHom {k₁ m : ℕ} (hk₁ : 2 ≤ k₁) (hm : 1 ≤ m) (a b c : ℤ)
    (ha : 1 ≤ a) (hab : a + 1 < b) (hbm : b ≤ (m : ℤ)) (hc : c ∈ natInterval k₁) :
    CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 m hm where
  val t :=
    if 1 ≤ t ∧ t ≤ (m : ℤ) then
      if t ≤ a then (k₁ : ℤ) else if t < b then c else (k₁ : ℤ) - 1
    else 0
  support_zero t ht := by rw [CatP.mk2_k, mem_natInterval] at ht; simp [ht]
  maps_to t ht := by
    have hc' := mem_natInterval.mp hc; rw [CatP.mk2_k, mem_natInterval] at ht
    rw [CatP.mk1_k, mem_natInterval]; simp only [ht, and_self, ↓reduceIte]; split_ifs <;> omega
  cond := by
    refine Or.inr (Or.inl ⟨rfl, rfl, a, b, ha, hab, hbm,
      fun t ht hta ↦ ?_, fun t₁ ht₁ t₂ ht₂ h1 h2 h3 h4 ↦ ?_, fun t ht hbt ↦ ?_⟩)
    · rw [CatP.mk2_k, mem_natInterval] at ht; simp [ht, hta]
    · rw [CatP.mk2_k, mem_natInterval] at ht₁ ht₂
      have hn1 : ¬ t₁ ≤ a := by omega
      have hn2 : ¬ t₂ ≤ a := by omega
      have hb1 : t₁ < b := by omega
      have hb2 : t₂ < b := by omega
      simp [ht₁, ht₂, hn1, hn2, hb1, hb2]
    · rw [CatP.mk2_k, mem_natInterval] at ht
      have hna : ¬ t ≤ a := by omega
      have hnb : ¬ t < b := by omega
      simp [ht, hna, hnb]

/-- Canonical 3-point morphism `[3] → [k₁]` in `CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 3 (by decide)` sending
`1 ↦ k₁`, `2 ↦ val`, and `3 ↦ k₁ - 1`. -/
def CatP.threePointHom (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁) :
    CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 3 (by decide) :=
  CatP.mkThreePieceHom hk₁ (by decide) 1 3 (val : ℤ) le_rfl (by omega) le_rfl (by exact val.2)

@[simp] lemma CatP.threePointHom_val_one (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁) :
    (CatP.threePointHom k₁ hk₁ val).val 1 = (k₁ : ℤ) := rfl
@[simp] lemma CatP.threePointHom_val_two (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁) :
    (CatP.threePointHom k₁ hk₁ val).val 2 = (val : ℤ) := rfl
@[simp] lemma CatP.threePointHom_val_three (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁) :
    (CatP.threePointHom k₁ hk₁ val).val 3 = (k₁ : ℤ) - 1 := rfl
@[simp] lemma CatP.threePointHom_apply_one (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁)
    {h1 : (1 : ℤ) ∈ natInterval 3} :
    ((CatP.threePointHom k₁ hk₁ val).toFun ⟨1, h1⟩ : ℤ) = (k₁ : ℤ) := rfl
@[simp] lemma CatP.threePointHom_apply_two (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁)
    {h2 : (2 : ℤ) ∈ natInterval 3} :
    (CatP.threePointHom k₁ hk₁ val).toFun ⟨2, h2⟩ = val := Subtype.ext rfl
@[simp] lemma CatP.threePointHom_apply_three (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val : natInterval k₁)
    {h3 : (3 : ℤ) ∈ natInterval 3} :
    ((CatP.threePointHom k₁ hk₁ val).toFun ⟨3, h3⟩ : ℤ) = (k₁ : ℤ) - 1 := rfl

/-! #### Endofunctor `∂_P` (`partialP`) and Full Subcategory `P₀` (`CatP0`) -/

/-- Object map of the functor `∂_P : P → P`: sends `(k, 1)` to `(k - 1, 0)` and fixes `(k, i)`
for `i ≠ 1`. -/
def partialPObj (x : CatP) : CatP :=
  if h : x.tag.val = 1 then CatP.mk0 (x.k - 1) (by have := x.two_le_k_of_tag_one h; omega) else x

private lemma partialPObj_eq_self {x : CatP} (h : x.tag.val ≠ 1) : partialPObj x = x := by
  simp [partialPObj, h]
private lemma partialPObj_k_of_ne_one {x : CatP} (h : x.tag.val ≠ 1) : (partialPObj x).k = x.k := by
  simp [partialPObj, h]
private lemma partialPObj_k_of_eq_one {x : CatP} (h : x.tag.val = 1) :
    (partialPObj x).k = x.k - 1 := by simp [partialPObj, h]

private lemma not_hom_to_tag_one {x y : CatP} (hx : x.tag.val ≠ 1) (hy : y.tag.val = 1)
    (f : x ⟶ y) : False := by
  rcases f.cond with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, hxy, _⟩
  · omega
  · omega
  · omega
  · subst hxy; exact hx hy

private lemma eq_of_hom_tag_one {x y : CatP} (hx : x.tag.val = 1) (hy : y.tag.val = 1)
    (f : x ⟶ y) : x = y ∧ ∀ t ∈ natInterval y.k, f.val t = t := by
  rcases f.cond with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, hxy, hfid⟩ <;> [omega; omega; omega;
    exact ⟨hxy, hfid⟩]

private lemma threePiece_of_mk1_mk2 {k₁ l : ℕ} {hk₁ : 2 ≤ k₁} {hl : 1 ≤ l}
    (f : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l hl) : IsThreePiece l (k₁ : ℤ) ((k₁ : ℤ) - 1) f.val := by
  rcases f.cond with ⟨h, _, _⟩ | ⟨_, _, hf⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
  · simp at h
  · exact hf
  · simp at h
  · injection h with _ htag; exact absurd (congr_arg Fin.val htag) (by decide)

/-- Morphism map of `∂_P`: lowers the top value `k₁` to `k₁ - 1` on `hom((k₁, 1), (l, 2))`, sends
`𝟙_{(k₁, 1)}` to `𝟙_{(k₁ - 1, 0)}`, and acts as the identity on all other morphisms. -/
def partialPMap {x y : CatP} (f : x ⟶ y) : partialPObj x ⟶ partialPObj y where
  val t :=
    if x.tag.val = 1 then
      if y.tag.val = 1 then if 1 ≤ t ∧ t ≤ ((partialPObj y).k : ℤ) then t else 0
      else if 1 ≤ t ∧ t ≤ (y.k : ℤ) then min (f.val t) ((x.k : ℤ) - 1) else 0
    else f.val t
  support_zero t ht := by
    by_cases hx : x.tag.val = 1
    · by_cases hy : y.tag.val = 1
      · rw [mem_natInterval] at ht; simp [hx, hy, ht]
      · rw [partialPObj_k_of_ne_one hy, mem_natInterval] at ht; simp [hx, hy, ht]
    · rw [partialPObj_k_of_ne_one (fun hy1 ↦ not_hom_to_tag_one hx hy1 f)] at ht
      simp [hx, f.support_zero t ht]
  maps_to t ht := by
    by_cases hx : x.tag.val = 1
    · by_cases hy : y.tag.val = 1
      · obtain ⟨rfl, -⟩ := eq_of_hom_tag_one hx hy f; rw [mem_natInterval] at ht ⊢; simp [hx, ht]
      · have hk₁ := x.two_le_k_of_tag_one hx; rw [partialPObj_k_of_ne_one hy] at ht
        have hft := mem_natInterval.mp (f.maps_to t ht); have ht' := mem_natInterval.mp ht
        rw [partialPObj_k_of_eq_one hx, mem_natInterval]
        simp only [hx, hy, ↓reduceIte, ht', and_self]; omega
    · rw [partialPObj_k_of_ne_one (fun hy1 ↦ not_hom_to_tag_one hx hy1 f)] at ht
      rw [partialPObj_k_of_ne_one hx]; simpa [hx] using f.maps_to t ht
  cond := by
    by_cases hx : x.tag.val = 1
    · by_cases hy : y.tag.val = 1
      · obtain ⟨rfl, -⟩ := eq_of_hom_tag_one hx hy f
        refine Or.inr (Or.inr (Or.inr ⟨Or.inl (by simp [partialPObj, hx]), rfl, fun t ht ↦ ?_⟩))
        rw [mem_natInterval] at ht; simp [hx, ht]
      · have hk₁ := x.two_le_k_of_tag_one hx
        have h3 : y.tag.val = 2 ∧ IsThreePiece y.k (x.k : ℤ) ((x.k : ℤ) - 1) f.val := by
          rcases f.cond with ⟨h, _, _⟩ | ⟨_, hy2, hf3⟩ | ⟨h, _, _⟩ | ⟨_, hxy, _⟩
          · omega
          · exact ⟨hy2, hf3⟩
          · omega
          · subst hxy; exact False.elim (hy hx)
        obtain ⟨hy2, a, b, ha1, hab, hbl, hf1, hfm, hf2⟩ := h3
        have hkx := partialPObj_k_of_eq_one hx; have hky := partialPObj_k_of_ne_one hy
        refine Or.inr (Or.inr (Or.inl ⟨by simp [partialPObj, hx],
          by simpa [partialPObj, hy] using hy2, a, b, ha1, hab, by rw [hky]; exact hbl,
          fun t ht hta ↦ ?_, fun t₁ ht₁ t₂ ht₂ h1 h2 h3 h4 ↦ ?_, fun t ht hbt ↦ ?_⟩))
        · rw [hky] at ht; have ht' := mem_natInterval.mp ht
          simp only [hx, hy, ↓reduceIte, ht', and_self, hf1 t ht hta, hkx]; omega
        · rw [hky] at ht₁ ht₂
          simp only [hx, hy, ↓reduceIte, mem_natInterval.mp ht₁, mem_natInterval.mp ht₂,
            and_self, hfm t₁ ht₁ t₂ ht₂ h1 h2 h3 h4]
        · rw [hky] at ht; have ht' := mem_natInterval.mp ht
          simp only [hx, hy, ↓reduceIte, ht', and_self, hf2 t ht hbt, hkx]; omega
    · have hy : y.tag.val ≠ 1 := fun hy1 ↦ not_hom_to_tag_one hx hy1 f
      cases x with | mk xk xtag xval =>
      cases y with | mk yk ytag yval =>
      dsimp only [partialPObj] at hx hy ⊢; simp only [hx, hy, ↓reduceDIte, ↓reduceIte]; exact f.cond

/-- The endofunctor `∂_P : CatP ⥤ CatP`, fixing objects `(k, i)` with `i ≠ 1`, sending `(k, 1)` to
`(k - 1, 0)`, and clamping `hom((k₁, 1), (l, 2))` via `min(x, k₁ - 1)`. -/
def partialP : CatP ⥤ CatP where
  obj := partialPObj
  map f := partialPMap f
  map_id x := CatP.hom_ext fun t ht ↦ by
    by_cases hx : x.tag.val = 1
    · rw [CatP.id_val_of_mem _ ht]; rw [mem_natInterval] at ht; simp [partialPMap, hx, ht]
    · rw [CatP.id_val_of_mem _ ht]; rw [partialPObj_k_of_ne_one hx] at ht
      simp [partialPMap, hx, CatP.id_val_of_mem x ht]
  map_comp {x y z} f g := CatP.hom_ext fun t ht ↦ by
    rw [CatP.comp_val_of_mem _ _ ht]
    by_cases hx : x.tag.val = 1
    · by_cases hy : y.tag.val = 1
      · obtain ⟨rfl, hfid⟩ := eq_of_hom_tag_one hx hy f
        by_cases hz : z.tag.val = 1
        · obtain ⟨rfl, -⟩ := eq_of_hom_tag_one hx hz g
          rw [mem_natInterval] at ht; simp [partialPMap, hx, ht]
        · rw [partialPObj_k_of_ne_one hz] at ht
          have hk₁ := x.two_le_k_of_tag_one hx; have hkx := partialPObj_k_of_eq_one hx
          have hgt := g.maps_to t ht; have hgt' := mem_natInterval.mp hgt
          simp only [partialPMap, hx, hz, ↓reduceIte, mem_natInterval.mp ht, and_self,
            CatP.comp_val_of_mem f g ht, hfid (g.val t) hgt, hkx]
          split_ifs <;> omega
      · have hz : z.tag.val ≠ 1 := fun hz1 ↦ not_hom_to_tag_one hy hz1 g
        rw [partialPObj_k_of_ne_one hz] at ht
        simp [partialPMap, hx, hy, hz, mem_natInterval.mp ht,
          mem_natInterval.mp (g.maps_to t ht), CatP.comp_val_of_mem f g ht]
    · have hy : y.tag.val ≠ 1 := fun hy1 ↦ not_hom_to_tag_one hx hy1 f
      rw [partialPObj_k_of_ne_one (fun hz1 ↦ not_hom_to_tag_one hy hz1 g)] at ht
      simp [partialPMap, hx, hy, CatP.comp_val_of_mem f g ht]

@[simp] lemma partialP_obj_mk0 (k : ℕ) (hk : 1 ≤ k) :
    partialP.obj (CatP.mk0 k hk) = CatP.mk0 k hk := rfl
@[simp] lemma partialP_obj_mk1 (k : ℕ) (hk : 2 ≤ k) :
    partialP.obj (CatP.mk1 k hk) = CatP.mk0 (k - 1) (by omega) := rfl
@[simp] lemma partialP_obj_mk2 (l : ℕ) (hl : 1 ≤ l) :
    partialP.obj (CatP.mk2 l hl) = CatP.mk2 l hl := rfl

@[simp]
lemma partialP_map_mk1_mk2_val_of_mem {k₁ l : ℕ} (hk₁ : 2 ≤ k₁) (hl : 1 ≤ l)
    (f : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l hl) {t : ℤ} (ht : t ∈ natInterval l) :
    (partialP.map f).val t = min (f.val t) ((k₁ : ℤ) - 1) := by
  rw [mem_natInterval] at ht; simp [partialP, partialPMap, ht]

@[simp]
lemma partialP_map_mk1_mk2_toFun_coe {k₁ l : ℕ} (hk₁ : 2 ≤ k₁) (hl : 1 ≤ l)
    (f : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l hl) (t : natInterval l) :
    ((partialP.map f).toFun t : ℤ) = min (f.toFun t : ℤ) ((k₁ : ℤ) - 1) :=
  partialP_map_mk1_mk2_val_of_mem hk₁ hl f t.2

@[simp]
lemma partialP_map_mk0_mk2 {k₀ l : ℕ} (hk₀ : 1 ≤ k₀) (hl : 1 ≤ l)
    (f : CatP.mk0 k₀ hk₀ ⟶ CatP.mk2 l hl) : partialP.map f = f := CatP.hom_ext fun _ _ ↦ rfl

@[simp]
lemma partialP_map_mk2_mk2 {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (p : CatP.mk2 l hl ⟶ CatP.mk2 m hm) : partialP.map p = p := CatP.hom_ext fun _ _ ↦ rfl

/-- Equality of `partialP` images on canonical 3-point morphisms `[3] → [k₁]` reduces to equality
of `min(val, k₁ - 1)`. -/
@[simp]
theorem partialP_map_threePointHom_eq_iff (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (val₁ val₂ : natInterval k₁) :
    partialP.map (CatP.threePointHom k₁ hk₁ val₁) =
        partialP.map (CatP.threePointHom k₁ hk₁ val₂) ↔
      min (val₁ : ℤ) ((k₁ : ℤ) - 1) = min (val₂ : ℤ) ((k₁ : ℤ) - 1) := by
  refine ⟨fun h ↦ ?_, fun hmin ↦ CatP.hom_ext fun t ht ↦ ?_⟩
  · simpa only [partialP_map_mk1_mk2_val_of_mem hk₁ _ _ (by simp : (2 : ℤ) ∈ natInterval 3),
      CatP.threePointHom_val_two] using congr_arg (fun m ↦ m.val 2) h
  · have ht3 : t ∈ natInterval 3 := ht
    rw [partialP_map_mk1_mk2_val_of_mem hk₁ _ _ ht3, partialP_map_mk1_mk2_val_of_mem hk₁ _ _ ht3]
    rw [mem_natInterval] at ht3
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;> simp [hmin]

/-- Every image object `partialP.obj x` has `tag.val ≠ 1`. -/
lemma partialP_obj_tag_ne_one (x : CatP) : (partialP.obj x).tag.val ≠ 1 := by
  by_cases h : x.tag.val = 1 <;> simp [partialP, partialPObj, h]

/-- Counterexample showing `partialP : CatP ⥤ CatP` is not frank: no object `b : CatP` satisfies
`partialP.obj b = CatP.mk1 2 (by decide)`. -/
theorem not_isFrank_partialP : ¬ IsFrank partialP := fun hfrank ↦ by
  obtain ⟨b, hb, -⟩ := hfrank (CatP.mk0 1 le_rfl) (CatP.mk1 2 (by decide))
  exact partialP_obj_tag_ne_one b (by rw [hb]; rfl)

/-- Full subcategory `P₀` of `CatP` on objects `(k, i)` with `i ≠ 1` (`i ∈ {0, 2}`), forming the
exact object range of `partialP`. -/
@[ext]
structure CatP0 where
  /-- Underlying object of `CatP`. -/
  toCatP : CatP
  /-- Exclusion of tag `1`. -/
  tag_ne_one : toCatP.tag.val ≠ 1
  deriving DecidableEq

instance instCategoryCatP0 : Category CatP0 where
  Hom x y := x.toCatP ⟶ y.toCatP
  id x := 𝟙 x.toCatP
  comp f g := f ≫ g

@[ext]
theorem CatP0.hom_ext {x y : CatP0} {f g : x ⟶ y}
    (h : ∀ t ∈ natInterval y.toCatP.k, f.val t = g.val t) : f = g := CatP.hom_ext h

instance instFiniteHomCatP0 (x y : CatP0) : Finite (x ⟶ y) := instFiniteHomCatP x.toCatP y.toCatP
instance instInhabitedCatP0 : Inhabited CatP0 := ⟨⟨CatP.mk0 1 le_rfl, by decide⟩⟩

/-- Full and faithful inclusion functor `CatP0 ⥤ CatP`. -/
def catP0Inclusion : CatP0 ⥤ CatP where
  obj x := x.toCatP
  map f := f

/-- Corestricted functor `∂_P : CatP ⥤ CatP0` onto the full subcategory `CatP0`. -/
def partialPToP0 : CatP ⥤ CatP0 where
  obj x := ⟨partialP.obj x, by exact partialP_obj_tag_ne_one x⟩
  map f := partialP.map f
  map_id x := partialP.map_id x
  map_comp f g := partialP.map_comp f g

/-- `partialP` factors definitionally as `partialPToP0 ⋙ catP0Inclusion`. -/
@[simp]
theorem partialPToP0_comp_inclusion : partialPToP0 ⋙ catP0Inclusion = partialP := rfl

private lemma lift_hom_ne_one {a b : CatP} (ha : a.tag.val ≠ 1) (hb : b.tag.val ≠ 1)
    (g : partialP.obj a ⟶ partialP.obj b) : ∃ f : a ⟶ b, partialP.map f = g := by
  have hpa : partialP.obj a = a := partialPObj_eq_self ha
  have hpb : partialP.obj b = b := partialPObj_eq_self hb
  let gv : ℤ → ℤ := g.val
  have hsupp : ∀ t, t ∉ natInterval (partialP.obj b).k → gv t = 0 := g.support_zero
  have hmaps : ∀ t ∈ natInterval (partialP.obj b).k, gv t ∈ natInterval (partialP.obj a).k :=
    g.maps_to
  have hcond : CatPMorCond (partialP.obj a) (partialP.obj b) gv := g.cond
  rw [hpb] at hsupp; rw [hpa, hpb] at hmaps hcond
  exact ⟨⟨gv, hsupp, hmaps, hcond⟩, CatP.hom_ext fun _ _ ↦ by simp [partialP, partialPMap, ha, gv]⟩

private lemma lift_id_tag_one {a b : CatP} (hab : a = b) (g : partialP.obj a ⟶ partialP.obj b)
    (hg : ∀ t ∈ natInterval (partialP.obj b).k, g.val t = t) : ∃ f : a ⟶ b, partialP.map f = g := by
  subst hab; exact ⟨𝟙 a, by
    rw [partialP.map_id]
    exact CatP.hom_ext fun t ht ↦ (CatP.id_val_of_mem _ ht).trans (hg t ht).symm⟩

private lemma lift_tag_one_two {a b : CatP} (ha1 : a.tag.val = 1) (hb2 : b.tag.val = 2)
    (g : partialP.obj a ⟶ partialP.obj b) : ∃ f : a ⟶ b, partialP.map f = g := by
  have hk₁ : 2 ≤ a.k := a.two_le_k_of_tag_one ha1
  have hl : 1 ≤ b.k := b.one_le_k
  rcases a with ⟨k₁, atag, aval⟩; rcases b with ⟨l, btag, bval⟩
  dsimp only at ha1 hb2 hk₁ hl
  have hatag : atag = ⟨1, by decide⟩ := Fin.ext ha1
  have hbtag : btag = ⟨2, by decide⟩ := Fin.ext hb2
  subst hatag hbtag
  change partialP.obj (CatP.mk1 k₁ hk₁) ⟶ partialP.obj (CatP.mk2 l hl) at g
  change ∃ f : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l hl, partialP.map f = g
  have hg3 : IsThreePiece l ((k₁ : ℤ) - 1) ((k₁ : ℤ) - 1) g.val := by
    rcases g.cond with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hg3⟩ | ⟨_, hxy, _⟩
    · simp at h
    · simp at h
    · convert hg3 using 2 <;> simp <;> omega
    · injection hxy with _ htag; exact absurd (congr_arg Fin.val htag) (by decide)
  obtain ⟨a₀, b₀, ha₀1, hab₀, hb₀l, hg_first, hg_mid, hg_last⟩ := hg3
  have ha₀_mem : a₀ + 1 ∈ natInterval l := ⟨by omega, by omega⟩
  have hga₀ : g.val (a₀ + 1) ∈ natInterval k₁ := by
    have h := mem_natInterval.mp (g.maps_to (a₀ + 1) ha₀_mem)
    simp only [partialP_obj_mk1, CatP.mk0_k] at h; exact ⟨h.1, by omega⟩
  let hf := CatP.mkThreePieceHom hk₁ hl a₀ b₀ (g.val (a₀ + 1)) ha₀1 hab₀ hb₀l hga₀
  refine ⟨hf, CatP.hom_ext fun t ht ↦ ?_⟩
  have ht_l : t ∈ natInterval l := ht
  rw [partialP_map_mk1_mk2_val_of_mem hk₁ hl hf ht_l]
  have hgt := mem_natInterval.mp (g.maps_to t ht_l)
  simp only [partialP_obj_mk1, CatP.mk0_k] at hgt
  have ht' := mem_natInterval.mp ht_l
  dsimp only [hf, CatP.mkThreePieceHom]; simp only [ht', and_self, ↓reduceIte]
  by_cases hta₀ : t ≤ a₀
  · simp only [hta₀, ↓reduceIte, hg_first t ht_l hta₀]; omega
  · by_cases htb₀ : t < b₀
    · simp only [hta₀, htb₀, ↓reduceIte,
        ← hg_mid t ht_l (a₀ + 1) ha₀_mem (by omega) (by omega) le_rfl (by omega)]
      omega
    · simp only [hta₀, htb₀, ↓reduceIte, hg_last t ht_l (by omega)]; omega

/-- Sharp repair for frankness of `∂_P`: the corestricted functor `partialPToP0 : CatP ⥤ CatP0`
is frank. -/
theorem isFrank_partialPToP0 : IsFrank partialPToP0 := by
  intro a b'
  have hb'_tag : b'.toCatP.tag.val = 0 ∨ b'.toCatP.tag.val = 2 := by
    have := b'.toCatP.tag.isLt; have := b'.tag_ne_one; omega
  rcases hb'_tag with hb'0 | hb'2
  · by_cases ha1 : a.tag.val = 1
    · let b : CatP := CatP.mk1 (b'.toCatP.k + 1) (by have := b'.toCatP.one_le_k; omega)
      have hb_obj : partialPToP0.obj b = b' := by
        ext1; refine CatP.ext (by simp [partialPToP0, partialP, partialPObj, b]) ?_
        ext; simp [partialPToP0, partialP, partialPObj, b, hb'0]
      refine ⟨b, hb_obj, fun g ↦ ?_⟩
      change partialP.obj a ⟶ partialP.obj b at g
      have ha0 : (partialP.obj a).tag.val = 0 := by simp [partialP, partialPObj, ha1]
      have hb0 : (partialP.obj b).tag.val = 0 := by simp [partialP, partialPObj, b]
      have hg_cond : (partialP.obj a).k = (partialP.obj b).k ∧
          ∀ t ∈ natInterval (partialP.obj b).k, g.val t = t := by
        rcases g.cond with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, hxy, hgid⟩ <;>
          [omega; omega; omega; exact ⟨congr_arg CatP.k hxy, hgid⟩]
      have hk₁ : 2 ≤ a.k := a.two_le_k_of_tag_one ha1
      have hkeq : a.k - 1 = b'.toCatP.k := by simpa [partialP, partialPObj, ha1, b] using hg_cond.1
      exact lift_id_tag_one (CatP.ext (by simp [b]; omega) (Fin.ext (by simp [b, ha1]))) g hg_cond.2
    · exact ⟨b'.toCatP, CatP0.ext (partialPObj_eq_self b'.tag_ne_one),
        fun g ↦ lift_hom_ne_one ha1 b'.tag_ne_one g⟩
  · refine ⟨b'.toCatP, CatP0.ext (partialPObj_eq_self b'.tag_ne_one), fun g ↦ ?_⟩
    by_cases ha1 : a.tag.val = 1
    · exact lift_tag_one_two ha1 hb'2 g
    · exact lift_hom_ne_one ha1 b'.tag_ne_one g

/-! #### Pigeonhole Proof of Condition (P) for `partialP` and `partialPToP0` -/

private def stepHomP (k₁ m : ℕ) (hk₁ : 2 ≤ k₁) (hm : 3 ≤ m) (j : ℤ)
    (hj : j ∈ natInterval (m - 1)) : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 m (by omega) :=
  if hjm : j ≤ (m : ℤ) - 2 then
    CatP.mkThreePieceHom hk₁ (by omega) j (j + 2) ((k₁ : ℤ) - 1)
      hj.1 (by omega) (by omega) ⟨by omega, by omega⟩
  else
    CatP.mkThreePieceHom hk₁ (by omega) ((m : ℤ) - 2) (m : ℤ) (k₁ : ℤ)
      (by omega) (by omega) le_rfl ⟨by omega, le_rfl⟩

private lemma stepHomP_val_of_mem {k₁ m : ℕ} (hk₁ : 2 ≤ k₁) (hm : 3 ≤ m) {j : ℤ}
    (hj : j ∈ natInterval (m - 1)) {t : ℤ} (ht : t ∈ natInterval m) :
    (stepHomP k₁ m hk₁ hm j hj).val t = if t ≤ j then (k₁ : ℤ) else (k₁ : ℤ) - 1 := by
  rw [mem_natInterval] at hj ht
  dsimp only [stepHomP]; split_ifs with hjm <;>
    { dsimp only [CatP.mkThreePieceHom]; simp only [ht, and_self, ↓reduceIte]; split_ifs <;> omega }

private lemma isUnitStepSurj_of_endpoints {l m : ℕ} (hm : 1 ≤ m) {p : ℤ → ℤ}
    (hp1 : p 1 = 1) (hpm : p (m : ℤ) = (l : ℤ))
    (hstep : ∀ j, j ∈ natInterval m → j + 1 ∈ natInterval m →
      p j ≤ p (j + 1) ∧ p (j + 1) ≤ p j + 1) : IsUnitStepSurj l m p := by
  refine ⟨fun w hw ↦ ?_, hstep⟩
  suffices ∀ k : ℕ, 1 + (k : ℤ) ≤ (m : ℤ) → ∀ v : ℤ, 1 ≤ v → v ≤ p (1 + (k : ℤ)) →
      ∃ t ∈ natInterval m, p t = v by
    have hkeq : 1 + ((m - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
    exact this (m - 1) (by omega) w hw.1 (by rw [hkeq, hpm]; exact hw.2)
  intro k
  induction k with
  | zero =>
    intro hk v hv1 hvp; simp only [Nat.cast_zero, add_zero, hp1] at hvp
    exact ⟨1, ⟨le_rfl, by omega⟩, by omega⟩
  | succ k ih =>
    intro hk v hv1 hvp
    have hmem1 : 1 + (k : ℤ) ∈ natInterval m := ⟨by omega, by push_cast at hk; omega⟩
    have hmem2 : 1 + (k : ℤ) + 1 ∈ natInterval m := ⟨by omega, by push_cast at hk; omega⟩
    rw [show 1 + ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) + 1 by push_cast; omega] at hvp
    by_cases hle : v ≤ p (1 + (k : ℤ))
    · exact ih (by push_cast at hk; omega) v hv1 hle
    · have := (hstep (1 + (k : ℤ)) hmem1 hmem2).2; exact ⟨1 + (k : ℤ) + 1, hmem2, by omega⟩

private lemma jumpSet_p_hom {l m : ℕ} (hl : 3 ≤ l) (hm : 3 ≤ m)
    {J₀ : Finset ℤ} (hJ₀_sub : J₀ ⊆ finsetNatInterval (m - 1)) (hJ₀_card : J₀.card = l - 1) :
    ∃ p : CatP.mk2 l (by omega) ⟶ CatP.mk2 m (by omega),
      ∀ j, j ∈ natInterval m → j + 1 ∈ natInterval m → (p.val j < p.val (j + 1) ↔ j ∈ J₀) := by
  let praw : ℤ → ℤ := fun t ↦ 1 + ((J₀.filter (fun x ↦ x < t)).card : ℤ)
  let pval : ℤ → ℤ := fun t ↦ if 1 ≤ t ∧ t ≤ (m : ℤ) then praw t else 0
  have hp1 : pval 1 = 1 := by
    have hemp : J₀.filter (fun x ↦ x < (1 : ℤ)) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj ↦ by
      have := mem_finsetNatInterval.mp (hJ₀_sub hj); omega
    simp [pval, praw, hemp]; omega
  have hpm : pval (m : ℤ) = (l : ℤ) := by
    have hall : J₀.filter (fun x ↦ x < (m : ℤ)) = J₀ := Finset.filter_eq_self.mpr fun j hj ↦ by
      have := mem_finsetNatInterval.mp (hJ₀_sub hj); omega
    simp only [pval, praw, hall, hJ₀_card]; split_ifs <;> omega
  have hstep_iff : ∀ j, j ∈ natInterval m → j + 1 ∈ natInterval m →
      pval (j + 1) = if j ∈ J₀ then pval j + 1 else pval j := fun j hj1 hj2 ↦ by
    have hj1' := mem_natInterval.mp hj1; have hj2' := mem_natInterval.mp hj2
    by_cases hjJ : j ∈ J₀
    · have hins : J₀.filter (fun x ↦ x < j + 1) = insert j (J₀.filter (fun x ↦ x < j)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hxJ, hlt⟩ ↦ (Int.lt_or_eq_of_le (by omega : x ≤ j)).elim
          (fun h ↦ Or.inr ⟨hxJ, h⟩) Or.inl,
          fun h ↦ h.elim (fun hxeq ↦ ⟨hxeq ▸ hjJ, by omega⟩) (fun ⟨hxJ, hlt⟩ ↦ ⟨hxJ, by omega⟩)⟩
      simp only [pval, praw, hj1', hj2', and_self, ↓reduceIte, hjJ, hins,
        Finset.card_insert_of_notMem (by simp : j ∉ J₀.filter (fun x ↦ x < j))]
      push_cast; omega
    · have heq : J₀.filter (fun x ↦ x < j + 1) = J₀.filter (fun x ↦ x < j) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hxJ, hlt⟩ ↦ ⟨hxJ, by have : x ≠ j := fun h ↦ hjJ (h ▸ hxJ); omega⟩,
          fun ⟨hxJ, hlt⟩ ↦ ⟨hxJ, by omega⟩⟩
      simp [pval, praw, hj1', hj2', hjJ, heq]
  have hunit : IsUnitStepSurj l m pval := isUnitStepSurj_of_endpoints (by omega) hp1 hpm
    fun j hj1 hj2 ↦ by rw [hstep_iff j hj1 hj2]; split_ifs <;> omega
  refine ⟨{ val := pval
            support_zero := fun t ht ↦ by rw [CatP.mk2_k, mem_natInterval] at ht; simp [pval, ht]
            maps_to := fun t ht ↦ by
              rw [CatP.mk2_k, mem_natInterval] at ht ⊢
              have hle : (J₀.filter (fun x ↦ x < t)).card ≤ l - 1 :=
                hJ₀_card ▸ Finset.card_filter_le J₀ _
              simp only [pval, praw, ht, and_self, ↓reduceIte]; omega
            cond := Or.inl ⟨rfl, rfl, hunit⟩ },
    fun j hj1 hj2 ↦ ?_⟩
  change pval j < pval (j + 1) ↔ j ∈ J₀
  rw [hstep_iff j hj1 hj2]; split_ifs with hjJ <;> simp [hjJ]

private lemma low_iff_mid {k₁ l : ℕ} {f : ℤ → ℤ} {a b : ℤ}
    (hfirst : ∀ t ∈ natInterval l, t ≤ a → f t = (k₁ : ℤ))
    (hmid : ∀ t₁ ∈ natInterval l, ∀ t₂ ∈ natInterval l,
      a + 1 ≤ t₁ → t₁ ≤ b - 1 → a + 1 ≤ t₂ → t₂ ≤ b - 1 → f t₁ = f t₂)
    (hlast : ∀ t ∈ natInterval l, b ≤ t → f t = (k₁ : ℤ) - 1)
    {s₀ : ℤ} (hs₀_mem : s₀ ∈ natInterval l) (hs₀ : min (f s₀) ((k₁ : ℤ) - 1) < (k₁ : ℤ) - 1)
    {t : ℤ} (ht : t ∈ natInterval l) :
    min (f t) ((k₁ : ℤ) - 1) < (k₁ : ℤ) - 1 ↔ a + 1 ≤ t ∧ t ≤ b - 1 := by
  have in_mid : ∀ u ∈ natInterval l,
      min (f u) ((k₁ : ℤ) - 1) < (k₁ : ℤ) - 1 → a + 1 ≤ u ∧ u ≤ b - 1 := fun u hu hlt ↦ by
    by_contra hnot
    rcases le_or_gt u a with hle | hgt
    · have := hfirst u hu hle; omega
    · have := hlast u hu (by omega); omega
  have hs₀_mid := in_mid s₀ hs₀_mem hs₀
  exact ⟨in_mid t ht, fun ⟨hlo, hhi⟩ ↦ by
    rw [hmid t ht s₀ hs₀_mem hlo hhi hs₀_mid.1 hs₀_mid.2]; exact hs₀⟩

private lemma eq_or_both_step_of_partialP_eq {k₁ l : ℕ} (hk₁ : 2 ≤ k₁) (hl : 3 ≤ l)
    {f₁ f₂ : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l (by omega)} (heq : partialP.map f₁ = partialP.map f₂) :
    f₁ = f₂ ∨
      ((∃ i₁ ∈ natInterval (l - 1), ∀ t ∈ natInterval l,
          f₁.val t = if t ≤ i₁ then (k₁ : ℤ) else (k₁ : ℤ) - 1) ∧
       (∃ i₂ ∈ natInterval (l - 1), ∀ t ∈ natInterval l,
          f₂.val t = if t ≤ i₂ then (k₁ : ℤ) else (k₁ : ℤ) - 1)) := by
  have hmin_eq : ∀ t ∈ natInterval l,
      min (f₁.val t) ((k₁ : ℤ) - 1) = min (f₂.val t) ((k₁ : ℤ) - 1) := fun t ht ↦ by
    simpa only [partialP_map_mk1_mk2_val_of_mem hk₁ _ _ ht] using congr_arg (fun m ↦ m.val t) heq
  by_cases hlow : ∃ s₀ ∈ natInterval l, min (f₁.val s₀) ((k₁ : ℤ) - 1) < (k₁ : ℤ) - 1
  · left
    obtain ⟨s₀, hs₀_mem, hs₀⟩ := hlow
    obtain ⟨a₁, b₁, ha₁1, hab₁, hb₁l, hfirst₁, hmid₁, hlast₁⟩ := threePiece_of_mk1_mk2 f₁
    obtain ⟨a₂, b₂, ha₂1, hab₂, hb₂l, hfirst₂, hmid₂, hlast₂⟩ := threePiece_of_mk1_mk2 f₂
    have hiff₁ := fun t ht ↦ low_iff_mid hfirst₁ hmid₁ hlast₁ hs₀_mem hs₀ (t := t) ht
    have hiff₂ := fun t ht ↦
      low_iff_mid hfirst₂ hmid₂ hlast₂ hs₀_mem (hmin_eq s₀ hs₀_mem ▸ hs₀) (t := t) ht
    have mid_equiv : ∀ z ∈ natInterval l, (a₁ + 1 ≤ z ∧ z ≤ b₁ - 1) ↔ (a₂ + 1 ≤ z ∧ z ≤ b₂ - 1) :=
      fun z hz ↦ by rw [← hiff₁ z hz, ← hiff₂ z hz, hmin_eq z hz]
    have ha_eq : a₁ = a₂ := by
      have := (mid_equiv (a₁ + 1) ⟨by omega, by omega⟩).mp ⟨le_rfl, by omega⟩
      have := (mid_equiv (a₂ + 1) ⟨by omega, by omega⟩).mpr ⟨le_rfl, by omega⟩; omega
    have hb_eq : b₁ = b₂ := by
      have := (mid_equiv (b₁ - 1) ⟨by omega, by omega⟩).mp ⟨by omega, le_rfl⟩
      have := (mid_equiv (b₂ - 1) ⟨by omega, by omega⟩).mpr ⟨by omega, le_rfl⟩; omega
    subst ha_eq hb_eq
    refine CatP.hom_ext fun t ht ↦ ?_
    rcases le_or_gt t a₁ with hta | hta
    · exact (hfirst₁ t ht hta).trans (hfirst₂ t ht hta).symm
    · rcases lt_or_ge t b₁ with htb | htb
      · have := (hiff₁ t ht).mpr ⟨by omega, by omega⟩
        have := (hiff₂ t ht).mpr ⟨by omega, by omega⟩
        have := hmin_eq t ht; omega
      · exact (hlast₁ t ht htb).trans (hlast₂ t ht htb).symm
  · right; push Not at hlow
    have step_of_high : ∀ (f : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l (by omega)),
        (∀ s ∈ natInterval l, (k₁ : ℤ) - 1 ≤ min (f.val s) ((k₁ : ℤ) - 1)) →
        ∃ i ∈ natInterval (l - 1), ∀ t ∈ natInterval l,
          f.val t = if t ≤ i then (k₁ : ℤ) else (k₁ : ℤ) - 1 := fun f hge ↦ by
      obtain ⟨a, b, ha1, hab, hbl, hfirst, hmid, hlast⟩ := threePiece_of_mk1_mk2 f
      have ha1_mem : a + 1 ∈ natInterval l := ⟨by omega, by omega⟩
      have : (k₁ : ℤ) - 1 ≤ f.val (a + 1) := by have := hge (a + 1) ha1_mem; omega
      have : f.val (a + 1) ≤ (k₁ : ℤ) := (f.maps_to (a + 1) ha1_mem).2
      rcases (by omega : f.val (a + 1) = (k₁ : ℤ) ∨ f.val (a + 1) = (k₁ : ℤ) - 1) with hc | hc
      · refine ⟨b - 1, ⟨by omega, by omega⟩, fun t ht ↦ ?_⟩
        split_ifs with htb
        · rcases le_or_gt t a with hta | hta
          · exact hfirst t ht hta
          · exact (hmid t ht (a + 1) ha1_mem (by omega) htb le_rfl (by omega)).trans hc
        · exact hlast t ht (by omega)
      · refine ⟨a, ⟨ha1, by omega⟩, fun t ht ↦ ?_⟩
        split_ifs with hta
        · exact hfirst t ht hta
        · rcases le_or_gt t (b - 1) with htb | htb
          · exact (hmid t ht (a + 1) ha1_mem (by omega) htb le_rfl (by omega)).trans hc
          · exact hlast t ht (by omega)
    exact ⟨step_of_high f₁ hlow, step_of_high f₂ fun s hs ↦ hmin_eq s hs ▸ hlow s hs⟩

/-- The endofunctor `partialP : CatP ⥤ CatP` fulfills condition (P) at all pairs of objects. -/
theorem fulfillsP_partialP : FulfillsP partialP := by
  intro x y r
  by_cases hxy : x.tag.val = 1 ∧ y.tag.val = 2
  · obtain ⟨hx1, hy2⟩ := hxy
    have hk₁ : 2 ≤ x.k := x.two_le_k_of_tag_one hx1
    have hly : 1 ≤ y.k := y.one_le_k
    rcases x with ⟨k₁, xtag, xval⟩; rcases y with ⟨l, ytag, yval⟩
    dsimp only at hx1 hy2 hk₁ hly
    have hxtag : xtag = ⟨1, by decide⟩ := Fin.ext hx1
    have hytag : ytag = ⟨2, by decide⟩ := Fin.ext hy2
    subst hxtag hytag
    change ∃ c : CatP, ∀ χ : (CatP.mk1 k₁ hk₁ ⟶ c) → Fin r,
      ∃ g : CatP.mk2 l hly ⟶ c, ∀ f₁ f₂ : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l hly,
        partialP.map f₁ = partialP.map f₂ → χ (f₁ ≫ g) = χ (f₂ ≫ g)
    by_cases hl : 3 ≤ l
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exact ⟨CatP.mk2 l hly, fun χ ↦ ⟨𝟙 _, fun f₁ _ _ ↦ Fin.elim0 (χ (f₁ ≫ 𝟙 _))⟩⟩
      · let m : ℕ := (l - 1) * r + 2
        have hm3 : 3 ≤ m := by
          have := le_trans (by omega : 2 ≤ (l - 1) * 1) (Nat.mul_le_mul_left _ hr_pos); omega
        refine ⟨CatP.mk2 m (by omega), fun χ ↦ ?_⟩
        let S : Finset ℤ := finsetNatInterval (m - 1)
        let χ' : ℤ → Fin r := fun j ↦
          if hj : 1 ≤ j ∧ j ≤ ((m - 1 : ℕ) : ℤ) then χ (stepHomP k₁ m hk₁ hm3 j hj)
          else ⟨0, hr_pos⟩
        have hcard_S : (Finset.univ : Finset (Fin r)).card * (l - 1) ≤ S.card := by
          simp only [Finset.card_univ, Fintype.card_fin, S, card_finsetNatInterval]
          have := Nat.mul_comm r (l - 1); omega
        obtain ⟨c₀, -, hc₀⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
          (f := χ') (fun _ _ ↦ Finset.mem_univ _) ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ hcard_S
        obtain ⟨J₀, hJ₀_sub_fib, hJ₀_card⟩ := Finset.exists_subset_card_eq hc₀
        obtain ⟨p, hp_jump⟩ := jumpSet_p_hom hl hm3
          (fun j hj ↦ (Finset.mem_filter.mp (hJ₀_sub_fib hj)).1) hJ₀_card
        refine ⟨p, fun f₁ f₂ hmap ↦ ?_⟩
        rcases eq_or_both_step_of_partialP_eq hk₁ hl hmap with rfl |
          ⟨⟨i₁, hi₁, hstep₁⟩, ⟨i₂, hi₂, hstep₂⟩⟩
        · rfl
        · have hp_unit : IsUnitStepSurj l m p.val := p.unit_step_of_tag_two rfl
          have find_jump : ∀ (f : CatP.mk1 k₁ hk₁ ⟶ CatP.mk2 l hly) (i : ℤ),
              i ∈ natInterval (l - 1) →
              (∀ t ∈ natInterval l, f.val t = if t ≤ i then (k₁ : ℤ) else (k₁ : ℤ) - 1) →
              ∃ (j : ℤ) (hj : j ∈ natInterval (m - 1)),
                j ∈ J₀ ∧ f ≫ p = stepHomP k₁ m hk₁ hm3 j hj := fun f i hi hfi ↦ by
            rw [mem_natInterval] at hi
            obtain ⟨j, hj1, hjm, hj_iff⟩ := hp_unit.exists_cutoff p.maps_to hi.1 (by omega)
            have hj_nt : j ∈ natInterval (m - 1) := ⟨hj1, by omega⟩
            have hj_m : j ∈ natInterval m := ⟨hj1, by omega⟩
            have hj1_m : j + 1 ∈ natInterval m := ⟨by omega, by omega⟩
            have hpj : p.val j ≤ i := (hj_iff j hj_m).mp le_rfl
            have hpj1 : ¬ p.val (j + 1) ≤ i :=
              fun h ↦ by have := (hj_iff (j + 1) hj1_m).mpr h; omega
            refine ⟨j, hj_nt, (hp_jump j hj_m hj1_m).mp (by omega), CatP.hom_ext fun t ht ↦ ?_⟩
            change t ∈ natInterval m at ht
            rw [CatP.comp_val_of_mem f p ht, hfi (p.val t) (p.maps_to t ht),
              stepHomP_val_of_mem hk₁ hm3 hj_nt ht]
            simp only [← hj_iff t ht]
          obtain ⟨j₁, hj₁, hj₁_J₀, hfp₁⟩ := find_jump f₁ i₁ hi₁ hstep₁
          obtain ⟨j₂, hj₂, hj₂_J₀, hfp₂⟩ := find_jump f₂ i₂ hi₂ hstep₂
          have hj₁' := mem_natInterval.mp hj₁; have hj₂' := mem_natInterval.mp hj₂
          have hχ₁ : χ (stepHomP k₁ m hk₁ hm3 j₁ hj₁) = c₀ := by
            simpa [χ', hj₁'] using (Finset.mem_filter.mp (hJ₀_sub_fib hj₁_J₀)).2
          have hχ₂ : χ (stepHomP k₁ m hk₁ hm3 j₂ hj₂) = c₀ := by
            simpa [χ', hj₂'] using (Finset.mem_filter.mp (hJ₀_sub_fib hj₂_J₀)).2
          rw [hfp₁, hfp₂, hχ₁, hχ₂]
    · refine ⟨CatP.mk2 l hly, fun _ ↦ ⟨𝟙 _, fun f₁ _ _ ↦ ?_⟩⟩
      obtain ⟨a, b, ha1, hab, hbl, -⟩ := threePiece_of_mk1_mk2 f₁; omega
  · refine ⟨y, fun _ ↦ ⟨𝟙 y, fun f₁ f₂ hmap ↦ ?_⟩⟩
    have hinj : f₁ = f₂ := by
      by_cases hx1 : x.tag.val = 1
      · have hy1 : y.tag.val = 1 := by
          rcases f₁.cond with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩
          · omega
          · exact False.elim (hxy ⟨hx1, h⟩)
          · omega
          · exact hx1
        obtain ⟨rfl, hf₁id⟩ := eq_of_hom_tag_one hx1 hy1 f₁
        obtain ⟨-, hf₂id⟩ := eq_of_hom_tag_one hx1 hx1 f₂
        exact CatP.hom_ext fun t ht ↦ (hf₁id t ht).trans (hf₂id t ht).symm
      · exact CatP.hom_ext fun t _ ↦ by
          simpa [partialP, partialPMap, hx1] using congr_arg (fun m ↦ m.val t) hmap
    rw [hinj]

/-- The corestricted functor `partialPToP0 : CatP ⥤ CatP0` fulfills condition (P). -/
theorem fulfillsP_partialPToP0 : FulfillsP partialPToP0 := fulfillsP_partialP

/-! #### Finitely Supported Products of `partialP` and `partialPToP0` -/

/-- Counterexample showing `finSuppProdConstFunctor ℕ partialP` is not frank. -/
theorem not_isFrank_finSuppProd_partialP : ¬ IsFrank (finSuppProdConstFunctor ℕ partialP) := by
  intro hfrank
  let a : FinSuppProdConst ℕ CatP :=
    { supp := ∅, obj := fun _ h ↦ False.elim (Finset.notMem_empty _ h) }
  let b' : FinSuppProdConst ℕ CatP := { supp := {0}, obj := fun _ _ ↦ CatP.mk1 2 (by decide) }
  obtain ⟨b, hb, -⟩ := hfrank a b'
  have h0 : 0 ∈ b.supp := by rw [show b.supp = {0} from congr_arg FinSuppProdCat.supp hb]; simp
  have h1 := congr_arg (fun x : FinSuppProdConst ℕ CatP ↦
    if h : 0 ∈ x.supp then some (x.obj 0 h) else none) hb
  have h0' : 0 ∈ b'.supp := Finset.mem_singleton_self 0
  simp only [finSuppProdFunctor_obj_supp, h0, ↓reduceDIte, h0', Option.some.injEq] at h1
  change partialP.obj (b.obj 0 h0) = CatP.mk1 2 (by decide) at h1
  exact partialP_obj_tag_ne_one (b.obj 0 h0) (by rw [h1]; rfl)

/-- Sharp repair for frankness of `⊗_ℕ ∂_P`: `finSuppProdConstFunctor ℕ partialPToP0` is frank. -/
theorem isFrank_finSuppProd_partialPToP0 : IsFrank (finSuppProdConstFunctor ℕ partialPToP0) :=
  IsFrank.finSuppProdConst ℕ isFrank_partialPToP0

/-- `finSuppProdConstFunctor ℕ partialPToP0` fulfills condition (P). -/
theorem fulfillsP_finSuppProd_partialPToP0 : FulfillsP (finSuppProdConstFunctor ℕ partialPToP0) :=
  FulfillsP.finSuppProdConst ℕ isFrank_partialPToP0 fulfillsP_partialPToP0

/-- `finSuppProdConstFunctor ℕ partialP` fulfills condition (P), deduced directly from
`fulfillsP_finSuppProd_partialPToP0` via faithfulness of `catP0Inclusion`. -/
theorem fulfillsP_finSuppProd_partialP : FulfillsP (finSuppProdConstFunctor ℕ partialP) := by
  intro a b r
  obtain ⟨c, hc⟩ := fulfillsP_finSuppProd_partialPToP0 a b r
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc χ
  exact ⟨g, fun f₁ f₂ hmap ↦ hg f₁ f₂ <|
    FinSuppProdCat.hom_ext fun i ha hb ↦ congr_arg (fun m ↦ m.mor i ha hb) hmap⟩

end CategoryP

end Papers.arxiv_2205_10446
