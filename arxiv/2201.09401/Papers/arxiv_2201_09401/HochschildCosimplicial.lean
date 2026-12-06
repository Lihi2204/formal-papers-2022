module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Hellstrøm-Finnsen, "Hochschild
   Cohomology, Monoid Objects and Monoidal Categories", arXiv:2201.09401v1,
   https://arxiv.org/abs/2201.09401, DOI: https://doi.org/10.1007/s41980-020-00443-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Papers.arxiv_2201_09401.CosimplicialPresentations
public import Papers.arxiv_2201_09401.LeftTensorPowers

/-!
# The Hochschild Cosimplicial Object

For a monoid object `M` in a preadditive monoidal category `C` with additive whiskering
(`MonoidalPreadditive C`) and an `M`-`M`-bimodule object `X : Bimod M M`, this module constructs
the Hochschild cosimplicial object `hochschildCosimplicialObject M X` in `AddCommGrpCat.{v}`,
proves all six cosimplicial identities, and establishes functoriality in `X : Bimod M M`.

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

* `Papers.arxiv_2201_09401.hochschildCosimplicialTerm`: degree-`n` abelian group
  `AddCommGrpCat.of (leftTensorPow M.X n ⟶ X.X)`.
* `Papers.arxiv_2201_09401.hochschildCosimplicialCoface`: coface homomorphisms `δ^i` in
  `AddCommGrpCat`.
* `Papers.arxiv_2201_09401.hochschildCosimplicialCodegeneracy`: codegeneracy homomorphisms `σ^j`
  in `AddCommGrpCat`.
* `Papers.arxiv_2201_09401.hochschildCosimplicial_deg0_delta0_comp_delta1`,
  `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_comp_coface`,
  `Papers.arxiv_2201_09401.hochschildCosimplicialCodegeneracy_comp_codegeneracy`,
  `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_comp_codegeneracy_of_le`,
  `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_comp_codegeneracy_self`,
  `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_comp_codegeneracy_succ`,
  `Papers.arxiv_2201_09401.hochschildCosimplicialCoface_comp_codegeneracy_of_gt`: the six
  cosimplicial identities.
* `Papers.arxiv_2201_09401.hochschildCosimplicialObject`: the resulting
  `CosimplicialObject AddCommGrpCat.{v}` built via `Cosimplicial.ofIdentities`.
* `Papers.arxiv_2201_09401.hochschildCosimplicialMap` and
  `Papers.arxiv_2201_09401.hochschildCosimplicialFunctor`: functoriality in `X : Bimod M M`.

## Source correspondence

Source: `hochschild_bims_jul_rev_submission.tex`
(`arXiv:2201.09401v1`), Section 3 (`lines 1552–1705`):

* Definition 3.6 (`lines 1552–1641`): `hochschildCosimplicialTerm`,
  `hochschildCosimplicialCoface`, and `hochschildCosimplicialCodegeneracy`.
* Theorem 3.7 (`lines 1645–1705`): `hochschildCosimplicial_deg0_delta0_comp_delta1`,
  the six cosimplicial identities, `hochschildCosimplicialObject`, `hochschildCosimplicialMap`, and
  `hochschildCosimplicialFunctor`.
-/

public section

universe v u

namespace Papers.arxiv_2201_09401

open CategoryTheory CategoryTheory.MonoidalCategory MonObj
open Papers.arxiv_2201_09401.Simplex Papers.arxiv_2201_09401.Cosimplicial
open scoped MonObj Simplicial

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-! ### Degreewise terms and codegeneracy maps (Definition 3.6) -/

/-- The degree-`n` abelian group `Hom_C(M^{\otimes n}, X)` of the Hochschild cosimplicial
object of a monoid object `M` with coefficients in an `M`-`M`-bimodule `X`. -/
@[expose, nolint defsWithUnderscore]
def hochschildCosimplicialTerm (M : Mon C) (X : Bimod M M) (n : ℕ) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (leftTensorPow M.X n ⟶ X.X)

/-- Explicit definitional characterization of `hochschildCosimplicialTerm`. -/
theorem hochschildCosimplicialTerm_def (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildCosimplicialTerm M X n = AddCommGrpCat.of (leftTensorPow M.X n ⟶ X.X) :=
  rfl

/-- The `j`-th codegeneracy homomorphism
`σ^j : Hom_C(M^{\otimes (n + 1)}, X) ⟶ Hom_C(M^{\otimes n}, X)` of the Hochschild cosimplicial
object (Definition 3.6). -/
@[expose, nolint defsWithUnderscore]
def hochschildCosimplicialCodegeneracy (M : Mon C) (X : Bimod M M) :
    (n : ℕ) → Fin (n + 1) →
      (hochschildCosimplicialTerm M X (n + 1) ⟶ hochschildCosimplicialTerm M X n)
  | 0, _ => AddCommGrpCat.ofHom (Preadditive.leftComp X.X η[M.X])
  | k + 1, j => AddCommGrpCat.ofHom (Preadditive.leftComp X.X (insertUnitFin M.X k j))

@[simp]
theorem hochschildCosimplicialCodegeneracy_zero (M : Mon C) (X : Bimod M M) (j : Fin 1)
    (f : hochschildCosimplicialTerm M X 1) :
    hochschildCosimplicialCodegeneracy M X 0 j f = η[M.X] ≫ f :=
  rfl

@[simp]
theorem hochschildCosimplicialCodegeneracy_succ (M : Mon C) (X : Bimod M M) (k : ℕ)
    (j : Fin (k + 2)) (f : hochschildCosimplicialTerm M X (k + 2)) :
    hochschildCosimplicialCodegeneracy M X (k + 1) j f = insertUnitFin M.X k j ≫ f :=
  rfl

/-- Second cosimplicial identity (`σ^i ≫ σ^j = σ^{j+1} ≫ σ^i` for `i ≤ j`) for the Hochschild
cosimplicial object (Theorem 3.7). -/
theorem hochschildCosimplicialCodegeneracy_comp_codegeneracy (M : Mon C) (X : Bimod M M)
    {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    hochschildCosimplicialCodegeneracy M X (n + 1) i.castSucc ≫
        hochschildCosimplicialCodegeneracy M X n j =
      hochschildCosimplicialCodegeneracy M X (n + 1) j.succ ≫
        hochschildCosimplicialCodegeneracy M X n i := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  cases n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    have h1 : (0 : Fin 1).succ = 1 := rfl
    rw [Fin.castSucc_zero, h1, hochschildCosimplicialCodegeneracy_zero,
      hochschildCosimplicialCodegeneracy_zero, hochschildCosimplicialCodegeneracy_succ,
      hochschildCosimplicialCodegeneracy_succ, insertUnitFin_zero_zero, insertUnitFin_zero_one]
    let f' : M.X ⊗ M.X ⟶ X.X := f
    change η[M.X] ≫ ((λ_ M.X).inv ≫ (η[M.X] ▷ M.X)) ≫ f' =
      η[M.X] ≫ ((ρ_ M.X).inv ≫ (M.X ◁ η[M.X])) ≫ f'
    rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc,
      rightUnitor_inv_naturality_assoc, unitors_inv_equal, whisker_exchange_assoc]
  | succ k =>
    rw [hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCodegeneracy_succ,
      hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCodegeneracy_succ]
    let f' : leftTensorPow M.X (k + 3) ⟶ X.X := f
    change insertUnitFin M.X k j ≫ insertUnitFin M.X (k + 1) i.castSucc ≫ f' =
      insertUnitFin M.X k i ≫ insertUnitFin M.X (k + 1) j.succ ≫ f'
    rw [insertUnitFin_comp_insertUnitFin_assoc M.X hij]

end Preadditive

section MonoidalPreadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-! ### Coface maps (Definition 3.6) -/

/-- The `i`-th coface homomorphism `δ^i : Hom_C(M^{\otimes n}, X) ⟶ Hom_C(M^{\otimes (n + 1)}, X)`
of the Hochschild cosimplicial object (Definition 3.6). -/
@[expose, nolint defsWithUnderscore]
def hochschildCosimplicialCoface (M : Mon C) (X : Bimod M M) :
    (n : ℕ) → Fin (n + 2) →
      (hochschildCosimplicialTerm M X n ⟶ hochschildCosimplicialTerm M X (n + 1))
  | 0, i =>
      AddCommGrpCat.ofHom (X := 𝟙_ C ⟶ X.X) (Y := M.X ⟶ X.X) <|
        Fin.cases
          (AddMonoidHom.mk'
            (fun f : 𝟙_ C ⟶ X.X ↦ (ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft)
            (fun f g ↦ by
              rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
                Preadditive.comp_add]))
          (fun _ ↦ AddMonoidHom.mk'
            (fun f : 𝟙_ C ⟶ X.X ↦ (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight)
            (fun f g ↦ by
              rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
                Preadditive.comp_add]))
          i
  | k + 1, i =>
      AddCommGrpCat.ofHom
          (X := leftTensorPow M.X (k + 1) ⟶ X.X)
          (Y := leftTensorPow M.X (k + 2) ⟶ X.X) <|
        Fin.cases
          (AddMonoidHom.mk'
            (fun f : leftTensorPow M.X (k + 1) ⟶ X.X ↦
              splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft)
            (fun f g ↦ by
              rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
                Preadditive.comp_add]))
          (Fin.lastCases
            (AddMonoidHom.mk'
              (fun f : leftTensorPow M.X (k + 1) ⟶ X.X ↦ (f ▷ M.X) ≫ X.actRight)
              (fun f g ↦ by
                rw [MonoidalPreadditive.add_whiskerRight]
                exact Preadditive.add_comp _ _ _ (f ▷ M.X) (g ▷ M.X) X.actRight))
            (fun r ↦ Preadditive.leftComp X.X (leftMulFin M.X k r)))
          i

@[simp]
theorem hochschildCosimplicialCoface_zero_zero (M : Mon C) (X : Bimod M M)
    (f : hochschildCosimplicialTerm M X 0) :
    hochschildCosimplicialCoface M X 0 0 f = (ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft :=
  rfl

@[simp]
theorem hochschildCosimplicialCoface_zero_one (M : Mon C) (X : Bimod M M)
    (f : hochschildCosimplicialTerm M X 0) :
    hochschildCosimplicialCoface M X 0 1 f = (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight :=
  rfl

@[simp]
theorem hochschildCosimplicialCoface_succ_zero (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : hochschildCosimplicialTerm M X (k + 1)) :
    hochschildCosimplicialCoface M X (k + 1) 0 f =
      splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft :=
  rfl

@[simp]
theorem hochschildCosimplicialCoface_succ_inner (M : Mon C) (X : Bimod M M) (k : ℕ)
    (r : Fin (k + 1)) (f : hochschildCosimplicialTerm M X (k + 1)) :
    hochschildCosimplicialCoface M X (k + 1) r.castSucc.succ f = leftMulFin M.X k r ≫ f := by
  dsimp [hochschildCosimplicialCoface]
  erw [ConcreteCategory.hom_ofHom, Fin.cases_succ, Fin.lastCases_castSucc]
  rfl

@[simp]
theorem hochschildCosimplicialCoface_succ_last (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : hochschildCosimplicialTerm M X (k + 1)) :
    hochschildCosimplicialCoface M X (k + 1) (Fin.last (k + 2)) f =
      (f ▷ M.X) ≫ X.actRight := by
  have hlast : Fin.last (k + 2) = (Fin.last (k + 1)).succ := rfl
  dsimp [hochschildCosimplicialCoface]
  erw [ConcreteCategory.hom_ofHom, hlast, Fin.cases_succ, Fin.lastCases_last]
  rfl

end MonoidalPreadditive

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma leftAct_leftAct_assoc (M : Mon C) (X : Bimod M M) {A : C} (f : A ⟶ X.X) :
    (M.X ◁ (M.X ◁ f)) ≫ (M.X ◁ X.actLeft) ≫ X.actLeft =
      (α_ M.X M.X A).inv ≫ (μ[M.X] ▷ A) ≫ (M.X ◁ f) ≫ X.actLeft := by
  have hL : M.X ◁ X.actLeft ≫ X.actLeft =
      (α_ M.X M.X X.X).inv ≫ (μ[M.X] ▷ X.X) ≫ X.actLeft := by simp
  rw [hL, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

private lemma rightAct_rightAct_assoc (M : Mon C) (X : Bimod M M) {A : C} (f : A ⟶ X.X) :
    ((f ▷ M.X) ▷ M.X) ≫ (X.actRight ▷ M.X) ≫ X.actRight =
      (α_ A M.X M.X).hom ≫ (A ◁ μ[M.X]) ≫ (f ▷ M.X) ≫ X.actRight := by
  have hR : X.actRight ▷ M.X ≫ X.actRight =
      (α_ X.X M.X M.X).hom ≫ (X.X ◁ μ[M.X]) ≫ X.actRight := by simp
  rw [hR, associator_naturality_left_assoc, whisker_exchange_assoc]

private lemma leftAct_rightAct_middle (M : Mon C) (X : Bimod M M) {A : C} (f : A ⟶ X.X) :
    (((M.X ◁ f) ≫ X.actLeft) ▷ M.X) ≫ X.actRight =
      (α_ M.X A M.X).hom ≫ (M.X ◁ ((f ▷ M.X) ≫ X.actRight)) ≫ X.actLeft := by
  rw [comp_whiskerRight_assoc, X.middle_assoc, associator_naturality_middle_assoc,
    whiskerLeft_comp, Category.assoc]

private lemma one_leftAct_natural (M : Mon C) (X : Bimod M M) {A : C} (f : A ⟶ X.X) :
    (λ_ A).inv ≫ (η[M.X] ▷ A) ≫ (M.X ◁ f) ≫ X.actLeft = f := by
  rw [← whisker_exchange_assoc, X.one_actLeft, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

private lemma rightAct_one_natural (M : Mon C) (X : Bimod M M) (f : 𝟙_ C ⟶ X.X) :
    η[M.X] ≫ (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight = f := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, X.actRight_one,
    unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end Helpers

section CosimplicialIdentities

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-! ### Cosimplicial identities (Theorem 3.7) -/

private lemma coface_deg0_zero_zero (M : Mon C) (X : Bimod M M)
    (f : hochschildCosimplicialTerm M X 0) :
    hochschildCosimplicialCoface M X 1 1 (hochschildCosimplicialCoface M X 0 0 f) =
      hochschildCosimplicialCoface M X 1 0 (hochschildCosimplicialCoface M X 0 0 f) := by
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  rw [h1, hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_zero,
    hochschildCosimplicialCoface_zero_zero, leftMulFin_zero, splitLeftAssoc_zero]
  let f' : 𝟙_ C ⟶ X.X := f
  change μ[M.X] ≫ (ρ_ M.X).inv ≫ (M.X ◁ f') ≫ X.actLeft =
    𝟙 (M.X ⊗ M.X) ≫ (M.X ◁ ((ρ_ M.X).inv ≫ (M.X ◁ f') ≫ X.actLeft)) ≫ X.actLeft
  rw [Category.id_comp, whiskerLeft_comp, Category.assoc, whiskerLeft_comp, Category.assoc,
    leftAct_leftAct_assoc, ← rightUnitor_tensor_inv_assoc, rightUnitor_inv_naturality_assoc]

private lemma coface_deg0_zero_one (M : Mon C) (X : Bimod M M)
    (f : hochschildCosimplicialTerm M X 0) :
    hochschildCosimplicialCoface M X 1 2 (hochschildCosimplicialCoface M X 0 0 f) =
      hochschildCosimplicialCoface M X 1 0 (hochschildCosimplicialCoface M X 0 1 f) := by
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [h2, hochschildCosimplicialCoface_succ_last, hochschildCosimplicialCoface_succ_zero,
    hochschildCosimplicialCoface_zero_zero, hochschildCosimplicialCoface_zero_one,
    splitLeftAssoc_zero]
  let f' : 𝟙_ C ⟶ X.X := f
  change (((ρ_ M.X).inv ≫ (M.X ◁ f') ≫ X.actLeft) ▷ M.X) ≫ X.actRight =
    𝟙 (M.X ⊗ M.X) ≫ (M.X ◁ ((λ_ M.X).inv ≫ (f' ▷ M.X) ≫ X.actRight)) ≫ X.actLeft
  have htri : (ρ_ M.X).inv ▷ M.X ≫ (α_ M.X (𝟙_ C) M.X).hom = M.X ◁ (λ_ M.X).inv := by
    monoidal
  rw [Category.id_comp, comp_whiskerRight_assoc, leftAct_rightAct_middle, whiskerLeft_comp,
    Category.assoc, ← Category.assoc ((ρ_ M.X).inv ▷ M.X), htri]
  simp only [whiskerLeft_comp, Category.assoc]

private lemma coface_deg0_one_one (M : Mon C) (X : Bimod M M)
    (f : hochschildCosimplicialTerm M X 0) :
    hochschildCosimplicialCoface M X 1 2 (hochschildCosimplicialCoface M X 0 1 f) =
      hochschildCosimplicialCoface M X 1 1 (hochschildCosimplicialCoface M X 0 1 f) := by
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [h2, hochschildCosimplicialCoface_succ_last, h1, hochschildCosimplicialCoface_succ_inner,
    hochschildCosimplicialCoface_zero_one, leftMulFin_zero]
  let f' : 𝟙_ C ⟶ X.X := f
  change (((λ_ M.X).inv ≫ (f' ▷ M.X) ≫ X.actRight) ▷ M.X) ≫ X.actRight =
    μ[M.X] ≫ (λ_ M.X).inv ≫ (f' ▷ M.X) ≫ X.actRight
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, rightAct_rightAct_assoc,
    ← leftUnitor_tensor_inv_assoc, leftUnitor_inv_naturality_assoc]

/-- The highlighted degree-`0` coface identity `δ^0 ≫ δ^1 = δ^0 ≫ δ^0` from Theorem 3.7
(`lines 1650–1702`), corrected for the degree-`0` coface indexing. -/
theorem hochschildCosimplicial_deg0_delta0_comp_delta1 (M : Mon C) (X : Bimod M M) :
    hochschildCosimplicialCoface M X 0 0 ≫ hochschildCosimplicialCoface M X 1 1 =
      hochschildCosimplicialCoface M X 0 0 ≫ hochschildCosimplicialCoface M X 1 0 := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  exact coface_deg0_zero_zero M X f

/-- First cosimplicial identity (`δ^i ≫ δ^{j+1} = δ^j ≫ δ^i` for `i ≤ j`) for the Hochschild
cosimplicial object (Theorem 3.7). -/
theorem hochschildCosimplicialCoface_comp_coface (M : Mon C) (X : Bimod M M)
    {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    hochschildCosimplicialCoface M X n i ≫ hochschildCosimplicialCoface M X (n + 1) j.succ =
      hochschildCosimplicialCoface M X n j ≫
        hochschildCosimplicialCoface M X (n + 1) i.castSucc := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  cases n with
  | zero =>
    refine Fin.cases ?_ (fun i' ↦ ?_) i hij <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro _; exact coface_deg0_zero_zero M X f
    · intro _
      obtain rfl : j' = 0 := Fin.eq_zero j'
      exact coface_deg0_zero_one M X f
    · intro hle
      obtain rfl : i' = 0 := Fin.eq_zero i'
      exact absurd hle (by decide)
    · intro _
      obtain rfl : i' = 0 := Fin.eq_zero i'
      obtain rfl : j' = 0 := Fin.eq_zero j'
      exact coface_deg0_one_one M X f
  | succ k =>
    refine Fin.cases ?_ (fun i' ↦ ?_) i hij
    · intro _
      rw [Fin.castSucc_zero]
      erw [hochschildCosimplicialCoface_succ_zero]
      refine Fin.cases ?_ (Fin.lastCases ?_ fun r ↦ ?_) j
      · have h1 : (0 : Fin (k + 3)).succ = (0 : Fin (k + 2)).castSucc.succ := rfl
        erw [h1, hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_zero,
          hochschildCosimplicialCoface_succ_zero]
        let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
        change leftMulFin M.X (k + 1) 0 ≫ splitLeftAssoc M.X k ≫ (M.X ◁ f') ≫ X.actLeft =
          splitLeftAssoc M.X (k + 1) ≫
            (M.X ◁ (splitLeftAssoc M.X k ≫ (M.X ◁ f') ≫ X.actLeft)) ≫ X.actLeft
        rw [leftMulFin_zero_comp_splitLeftAssoc_assoc, whiskerLeft_comp, Category.assoc,
          whiskerLeft_comp, Category.assoc, leftAct_leftAct_assoc]
      · have hs : ((Fin.last (k + 1)).succ : Fin (k + 3)).succ = Fin.last (k + 3) := rfl
        have hl : (Fin.last (k + 1) : Fin (k + 2)).succ = Fin.last (k + 2) := rfl
        erw [hs, hl, hochschildCosimplicialCoface_succ_last,
          hochschildCosimplicialCoface_succ_zero, hochschildCosimplicialCoface_succ_last,
          splitLeftAssoc_succ]
        let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
        change ((splitLeftAssoc M.X k ≫ (M.X ◁ f') ≫ X.actLeft) ▷ M.X) ≫ X.actRight =
          ((splitLeftAssoc M.X k ▷ M.X) ≫ (α_ M.X (leftTensorPow M.X (k + 1)) M.X).hom) ≫
            (M.X ◁ ((f' ▷ M.X) ≫ X.actRight)) ≫ X.actLeft
        rw [Category.assoc, comp_whiskerRight_assoc, leftAct_rightAct_middle]
      · have hs : r.castSucc.succ.succ = r.succ.castSucc.succ := rfl
        erw [hs, hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_zero,
          hochschildCosimplicialCoface_succ_inner]
        let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
        change leftMulFin M.X (k + 1) r.succ ≫ splitLeftAssoc M.X k ≫ (M.X ◁ f') ≫ X.actLeft =
          splitLeftAssoc M.X (k + 1) ≫ (M.X ◁ (leftMulFin M.X k r ≫ f')) ≫ X.actLeft
        rw [leftMulFin_succ_comp_splitLeftAssoc_assoc, whiskerLeft_comp, Category.assoc]
    · refine Fin.lastCases (fun hle ↦ ?_) (fun r hle ↦ ?_) i'
      · have hlast : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
        have hj : j = Fin.last (k + 2) := le_antisymm (Fin.le_last j) (hlast ▸ hle)
        subst hj
        have hs : (Fin.last (k + 2)).succ = Fin.last (k + 3) := rfl
        have hcs : (Fin.last (k + 2)).castSucc = (Fin.last (k + 1)).castSucc.succ := rfl
        erw [hlast, hs, hcs, hochschildCosimplicialCoface_succ_last,
          hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_last,
          leftMulFin_succ_last]
        let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
        change (((f' ▷ M.X) ≫ X.actRight) ▷ M.X) ≫ X.actRight =
          ((α_ (leftTensorPow M.X (k + 1)) M.X M.X).hom ≫
            (leftTensorPow M.X (k + 1) ◁ μ[M.X])) ≫ (f' ▷ M.X) ≫ X.actRight
        rw [Category.assoc, comp_whiskerRight_assoc, rightAct_rightAct_assoc]
      · have hr : r.castSucc.succ.castSucc = r.castSucc.castSucc.succ := rfl
        erw [hr, hochschildCosimplicialCoface_succ_inner]
        refine Fin.cases (fun hle' ↦ ?_) (Fin.lastCases (fun _ ↦ ?_) (fun s hle' ↦ ?_)) j hle
        · exact absurd hle' (Fin.not_le.mpr (Fin.succ_pos _))
        · have hs : ((Fin.last (k + 1)).succ : Fin (k + 3)).succ = Fin.last (k + 3) := rfl
          have hl : (Fin.last (k + 1) : Fin (k + 2)).succ = Fin.last (k + 2) := rfl
          erw [hs, hl, hochschildCosimplicialCoface_succ_last,
            hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_last,
            leftMulFin_succ_castSucc]
          let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
          change ((leftMulFin M.X k r ≫ f') ▷ M.X) ≫ X.actRight =
            (leftMulFin M.X k r ▷ M.X) ≫ (f' ▷ M.X) ≫ X.actRight
          rw [comp_whiskerRight_assoc]
        · have hs : s.castSucc.succ.succ = s.succ.castSucc.succ := rfl
          have hle_nat : r.val + 1 ≤ s.val + 1 := by
            rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc] at hle'
            exact hle'
          have hrs : r ≤ s := Fin.le_def.mpr (Nat.le_of_succ_le_succ hle_nat)
          erw [hs, hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_inner,
            hochschildCosimplicialCoface_succ_inner]
          let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
          change leftMulFin M.X (k + 1) s.succ ≫ leftMulFin M.X k r ≫ f' =
            leftMulFin M.X (k + 1) r.castSucc ≫ leftMulFin M.X k s ≫ f'
          rw [leftMulFin_comp_leftMulFin_assoc M.X hrs]

/-- Third cosimplicial identity, case `i ≤ j.castSucc` (`δ^i ≫ σ^{j+1} = σ^j ≫ δ^i`), for the
Hochschild cosimplicial object (Theorem 3.7). -/
theorem hochschildCosimplicialCoface_comp_codegeneracy_of_le (M : Mon C) (X : Bimod M M)
    {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (hij : i ≤ j.castSucc) :
    hochschildCosimplicialCoface M X (n + 1) i.castSucc ≫
        hochschildCosimplicialCodegeneracy M X (n + 1) j.succ =
      hochschildCosimplicialCodegeneracy M X n j ≫ hochschildCosimplicialCoface M X n i := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  cases n with
  | zero =>
    obtain rfl : j = 0 := Fin.eq_zero j
    obtain rfl : i = 0 := Fin.le_zero_iff.mp hij
    have h1 : (0 : Fin 1).succ = 1 := rfl
    rw [Fin.castSucc_zero, h1, hochschildCosimplicialCodegeneracy_succ,
      hochschildCosimplicialCoface_succ_zero, hochschildCosimplicialCoface_zero_zero,
      hochschildCosimplicialCodegeneracy_zero, insertUnitFin_zero_one, splitLeftAssoc_zero]
    let f' : M.X ⟶ X.X := f
    change ((ρ_ M.X).inv ≫ (M.X ◁ η[M.X])) ≫ (𝟙 (M.X ⊗ M.X) ≫ (M.X ◁ f') ≫ X.actLeft) =
      (ρ_ M.X).inv ≫ (M.X ◁ (η[M.X] ≫ f')) ≫ X.actLeft
    rw [Category.id_comp, Category.assoc, ← whiskerLeft_comp_assoc]
  | succ k =>
    refine Fin.cases ?_ (fun i' hle ↦ ?_) i hij
    · intro _
      rw [Fin.castSucc_zero, hochschildCosimplicialCodegeneracy_succ,
        hochschildCosimplicialCoface_succ_zero, hochschildCosimplicialCoface_succ_zero,
        hochschildCosimplicialCodegeneracy_succ]
      let f' : leftTensorPow M.X (k + 2) ⟶ X.X := f
      change insertUnitFin M.X (k + 1) j.succ ≫ splitLeftAssoc M.X (k + 1) ≫ (M.X ◁ f') ≫
          X.actLeft =
        splitLeftAssoc M.X k ≫ (M.X ◁ (insertUnitFin M.X k j ≫ f')) ≫ X.actLeft
      rw [insertUnitFin_succ_comp_splitLeftAssoc_assoc, ← whiskerLeft_comp_assoc]
    · have hlt_nat : i'.val + 1 ≤ j.val := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hle
        exact hle
      obtain ⟨r, rfl⟩ : ∃ r : Fin (k + 1), i' = r.castSucc :=
        ⟨⟨i'.val, by have := j.isLt; omega⟩, rfl⟩
      have hlt : r.castSucc < j := Fin.lt_def.mpr (by
        rw [Fin.val_castSucc]
        exact Nat.lt_of_succ_le hlt_nat)
      have hcs : r.castSucc.succ.castSucc = r.castSucc.castSucc.succ := rfl
      rw [hcs, hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCoface_succ_inner,
        hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCodegeneracy_succ]
      let f' : leftTensorPow M.X (k + 2) ⟶ X.X := f
      change insertUnitFin M.X (k + 1) j.succ ≫ leftMulFin M.X (k + 1) r.castSucc ≫ f' =
        leftMulFin M.X k r ≫ insertUnitFin M.X k j ≫ f'
      rw [insertUnitFin_comp_leftMulFin_of_gt_assoc M.X hlt]

/-- Third cosimplicial identity, first diagonal case (`δ^i ≫ σ^i = 𝟙`), for the Hochschild
cosimplicial object (Theorem 3.7). -/
theorem hochschildCosimplicialCoface_comp_codegeneracy_self (M : Mon C) (X : Bimod M M)
    {n : ℕ} (i : Fin (n + 1)) :
    hochschildCosimplicialCoface M X n i.castSucc ≫ hochschildCosimplicialCodegeneracy M X n i =
      𝟙 (hochschildCosimplicialTerm M X n) := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_id,
    AddMonoidHom.id_apply]
  cases n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [Fin.castSucc_zero, hochschildCosimplicialCodegeneracy_zero,
      hochschildCosimplicialCoface_zero_zero]
    let f' : 𝟙_ C ⟶ X.X := f
    change η[M.X] ≫ (ρ_ M.X).inv ≫ (M.X ◁ f') ≫ X.actLeft = f'
    rw [rightUnitor_inv_naturality_assoc, ← unitors_inv_equal]
    exact one_leftAct_natural M X f'
  | succ k =>
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · rw [Fin.castSucc_zero, hochschildCosimplicialCodegeneracy_succ,
        hochschildCosimplicialCoface_succ_zero, insertUnitFin_zero_comp_splitLeftAssoc_assoc]
      let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
      change (λ_ (leftTensorPow M.X (k + 1))).inv ≫
          (η[M.X] ▷ leftTensorPow M.X (k + 1)) ≫ (M.X ◁ f') ≫ X.actLeft = f'
      exact one_leftAct_natural M X f'
    · have hcs : r.succ.castSucc = r.castSucc.succ := rfl
      rw [hcs, hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCoface_succ_inner]
      let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
      change insertUnitFin M.X k r.succ ≫ leftMulFin M.X k r ≫ f' = f'
      rw [insertUnitFin_comp_leftMulFin_succ_assoc]

/-- Third cosimplicial identity, second diagonal case (`δ^{i+1} ≫ σ^i = 𝟙`), for the Hochschild
cosimplicial object (Theorem 3.7). -/
theorem hochschildCosimplicialCoface_comp_codegeneracy_succ (M : Mon C) (X : Bimod M M)
    {n : ℕ} (i : Fin (n + 1)) :
    hochschildCosimplicialCoface M X n i.succ ≫ hochschildCosimplicialCodegeneracy M X n i =
      𝟙 (hochschildCosimplicialTerm M X n) := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_id,
    AddMonoidHom.id_apply]
  cases n with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    have h1 : (0 : Fin 1).succ = 1 := rfl
    rw [h1, hochschildCosimplicialCodegeneracy_zero, hochschildCosimplicialCoface_zero_one]
    exact rightAct_one_natural M X f
  | succ k =>
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · have hlast : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
      rw [hlast, hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCoface_succ_last]
      exact insertUnitFin_last_comp_whiskerRight_assoc M.X f X.actRight X.actRight_one
    · rw [hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCoface_succ_inner]
      let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
      change insertUnitFin M.X k r.castSucc ≫ leftMulFin M.X k r ≫ f' = f'
      rw [insertUnitFin_comp_leftMulFin_self_assoc]

/-- Third cosimplicial identity, case `j.castSucc < i` (`δ^{i+1} ≫ σ^j = σ^j ≫ δ^i`), for the
Hochschild cosimplicial object (Theorem 3.7). -/
theorem hochschildCosimplicialCoface_comp_codegeneracy_of_gt (M : Mon C) (X : Bimod M M)
    {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (hij : j.castSucc < i) :
    hochschildCosimplicialCoface M X (n + 1) i.succ ≫
        hochschildCosimplicialCodegeneracy M X (n + 1) j.castSucc =
      hochschildCosimplicialCodegeneracy M X n j ≫ hochschildCosimplicialCoface M X n i := by
  ext f
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  cases n with
  | zero =>
    obtain rfl : j = 0 := Fin.eq_zero j
    obtain rfl : i = 1 := by
      rcases i with ⟨_ | _ | _, hi⟩
      · exact absurd hij (Fin.not_lt.mpr (Fin.zero_le _))
      · rfl
      · omega
    have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [Fin.castSucc_zero, h2, hochschildCosimplicialCodegeneracy_succ,
      hochschildCosimplicialCoface_succ_last, hochschildCosimplicialCoface_zero_one,
      hochschildCosimplicialCodegeneracy_zero, insertUnitFin_zero_zero]
    let f' : M.X ⟶ X.X := f
    change ((λ_ M.X).inv ≫ (η[M.X] ▷ M.X)) ≫ (f' ▷ M.X) ≫ X.actRight =
      (λ_ M.X).inv ≫ ((η[M.X] ≫ f') ▷ M.X) ≫ X.actRight
    rw [Category.assoc, ← comp_whiskerRight_assoc]
  | succ k =>
    refine Fin.lastCases (fun _ ↦ ?_) (fun i' hlt ↦ ?_) i hij
    · have hs : (Fin.last (k + 2)).succ = Fin.last (k + 3) := rfl
      rw [hs, hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCoface_succ_last,
        hochschildCosimplicialCoface_succ_last, hochschildCosimplicialCodegeneracy_succ,
        insertUnitFin_succ_castSucc]
      let f' : leftTensorPow M.X (k + 2) ⟶ X.X := f
      change (insertUnitFin M.X k j ▷ M.X) ≫ (f' ▷ M.X) ≫ X.actRight =
        ((insertUnitFin M.X k j ≫ f') ▷ M.X) ≫ X.actRight
      rw [comp_whiskerRight_assoc]
    · obtain ⟨s, hs⟩ : ∃ s : Fin (k + 1), i' = s.succ := by
        have hpos : 0 < i'.val := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hlt)
        exact ⟨⟨i'.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hs
      have hcs : s.succ.castSucc = s.castSucc.succ := rfl
      have hle : j ≤ s.castSucc := by
        simpa [Fin.lt_def, Fin.le_def] using Nat.lt_succ_iff.mp (Fin.lt_def.mp hlt)
      have hs' : s.castSucc.succ.succ = s.succ.castSucc.succ := rfl
      rw [hcs, hs', hochschildCosimplicialCodegeneracy_succ,
        hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_inner,
        hochschildCosimplicialCodegeneracy_succ]
      let f' : leftTensorPow M.X (k + 2) ⟶ X.X := f
      change insertUnitFin M.X (k + 1) j.castSucc ≫ leftMulFin M.X (k + 1) s.succ ≫ f' =
        leftMulFin M.X k s ≫ insertUnitFin M.X k j ≫ f'
      rw [insertUnitFin_comp_leftMulFin_of_le_assoc M.X hle]

/-! ### The Hochschild cosimplicial object and functoriality (Theorem 3.7) -/

/-- The Hochschild cosimplicial object of a monoid object `M` with values in an `M`-`M`-bimodule
`X`, as an object of `CosimplicialObject AddCommGrpCat.{v}` (Definition 3.6,
Theorem 3.7). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialObject (M : Mon C) (X : Bimod M M) :
    CosimplicialObject AddCommGrpCat.{v} :=
  Cosimplicial.ofIdentities
    (hochschildCosimplicialTerm M X)
    (hochschildCosimplicialCoface M X)
    (hochschildCosimplicialCodegeneracy M X)
    (fun h ↦ hochschildCosimplicialCoface_comp_coface M X h)
    (fun h ↦ hochschildCosimplicialCoface_comp_codegeneracy_of_le M X h)
    (fun i ↦ hochschildCosimplicialCoface_comp_codegeneracy_self M X i)
    (fun i ↦ hochschildCosimplicialCoface_comp_codegeneracy_succ M X i)
    (fun h ↦ hochschildCosimplicialCoface_comp_codegeneracy_of_gt M X h)
    (fun h ↦ hochschildCosimplicialCodegeneracy_comp_codegeneracy M X h)

@[simp]
theorem hochschildCosimplicialObject_obj_mk (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCosimplicialObject M X).obj ⦋n⦌ = hochschildCosimplicialTerm M X n :=
  rfl

@[simp]
theorem hochschildCosimplicialObject_δ (M : Mon C) (X : Bimod M M) {n : ℕ} (i : Fin (n + 2)) :
    (hochschildCosimplicialObject M X).δ i = hochschildCosimplicialCoface M X n i :=
  Cosimplicial.ofIdentities_δ _ _ _ _ _ _ _ _ _ n i

@[simp]
theorem hochschildCosimplicialObject_σ (M : Mon C) (X : Bimod M M) {n : ℕ} (j : Fin (n + 1)) :
    (hochschildCosimplicialObject M X).σ j = hochschildCosimplicialCodegeneracy M X n j :=
  Cosimplicial.ofIdentities_σ _ _ _ _ _ _ _ _ _ n j

private lemma hochschildCosimplicialCoface_naturality (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y)
    {n : ℕ} (i : Fin (n + 2)) (f : hochschildCosimplicialTerm M X n) :
    hochschildCosimplicialCoface M X n i f ≫ φ.hom =
      hochschildCosimplicialCoface M Y n i (f ≫ φ.hom) := by
  cases n with
  | zero =>
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · erw [hochschildCosimplicialCoface_zero_zero, hochschildCosimplicialCoface_zero_zero]
      let f' : 𝟙_ C ⟶ X.X := f
      change ((ρ_ M.X).inv ≫ (M.X ◁ f') ≫ X.actLeft) ≫ φ.hom =
        (ρ_ M.X).inv ≫ (M.X ◁ (f' ≫ φ.hom)) ≫ Y.actLeft
      rw [whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc, φ.left_act_hom]
    · obtain rfl : i' = 0 := Fin.eq_zero i'
      have h1 : (0 : Fin 1).succ = 1 := rfl
      erw [h1, hochschildCosimplicialCoface_zero_one, hochschildCosimplicialCoface_zero_one]
      let f' : 𝟙_ C ⟶ X.X := f
      change ((λ_ M.X).inv ≫ (f' ▷ M.X) ≫ X.actRight) ≫ φ.hom =
        (λ_ M.X).inv ≫ ((f' ≫ φ.hom) ▷ M.X) ≫ Y.actRight
      rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, φ.right_act_hom]
  | succ k =>
    refine Fin.cases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i
    · erw [hochschildCosimplicialCoface_succ_zero, hochschildCosimplicialCoface_succ_zero]
      let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
      change (splitLeftAssoc M.X k ≫ (M.X ◁ f') ≫ X.actLeft) ≫ φ.hom =
        splitLeftAssoc M.X k ≫ (M.X ◁ (f' ≫ φ.hom)) ≫ Y.actLeft
      rw [whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc, φ.left_act_hom]
    · have hl : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
      erw [hl, hochschildCosimplicialCoface_succ_last, hochschildCosimplicialCoface_succ_last]
      let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
      change ((f' ▷ M.X) ≫ X.actRight) ≫ φ.hom = ((f' ≫ φ.hom) ▷ M.X) ≫ Y.actRight
      rw [comp_whiskerRight, Category.assoc, Category.assoc, φ.right_act_hom]
    · erw [hochschildCosimplicialCoface_succ_inner, hochschildCosimplicialCoface_succ_inner]
      let f' : leftTensorPow M.X (k + 1) ⟶ X.X := f
      change (leftMulFin M.X k r ≫ f') ≫ φ.hom = leftMulFin M.X k r ≫ f' ≫ φ.hom
      rw [Category.assoc]

end CosimplicialIdentities

section Functoriality

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

private lemma hochschildCosimplicialCodegeneracy_naturality (M : Mon C) {X Y : Bimod M M}
    (φ : X ⟶ Y) {n : ℕ} (j : Fin (n + 1)) (f : hochschildCosimplicialTerm M X (n + 1)) :
    hochschildCosimplicialCodegeneracy M X n j f ≫ φ.hom =
      hochschildCosimplicialCodegeneracy M Y n j (f ≫ φ.hom) := by
  cases n with
  | zero =>
    erw [hochschildCosimplicialCodegeneracy_zero, hochschildCosimplicialCodegeneracy_zero]
    let f' : M.X ⟶ X.X := f
    change (η[M.X] ≫ f') ≫ φ.hom = η[M.X] ≫ (f' ≫ φ.hom)
    rw [Category.assoc]
  | succ k =>
    erw [hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCodegeneracy_succ]
    let f' : leftTensorPow M.X (k + 2) ⟶ X.X := f
    change (insertUnitFin M.X k j ≫ f') ≫ φ.hom = insertUnitFin M.X k j ≫ (f' ≫ φ.hom)
    rw [Category.assoc]

end Functoriality

section MapAndFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The morphism of Hochschild cosimplicial objects induced by a morphism `φ : X ⟶ Y` in
`Bimod M M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialMap (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) :
    hochschildCosimplicialObject M X ⟶ hochschildCosimplicialObject M Y :=
  Cosimplicial.natTransOfDeltaSigma
    (fun n ↦ AddCommGrpCat.ofHom (Preadditive.rightComp (leftTensorPow M.X n) φ.hom))
    (fun {n} i ↦ by
      ext f
      simp only [hochschildCosimplicialObject_δ]
      exact hochschildCosimplicialCoface_naturality M φ i f)
    (fun {n} j ↦ by
      ext f
      simp only [hochschildCosimplicialObject_σ]
      exact hochschildCosimplicialCodegeneracy_naturality M φ j f)

/-- Component formula for `hochschildCosimplicialMap` on `⦋n⦌` as a morphism in
`AddCommGrpCat`. -/
@[simp]
theorem hochschildCosimplicialMap_app_mk_eq (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) (n : ℕ) :
    (hochschildCosimplicialMap M φ).app ⦋n⦌ =
      AddCommGrpCat.ofHom (Preadditive.rightComp (leftTensorPow M.X n) φ.hom) :=
  rfl

/-- Pointwise evaluation formula for `hochschildCosimplicialMap` on `⦋n⦌`. -/
theorem hochschildCosimplicialMap_app_mk (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) (n : ℕ)
    (f : hochschildCosimplicialTerm M X n) :
    (hochschildCosimplicialMap M φ).app ⦋n⦌ f = f ≫ φ.hom :=
  rfl

@[simp]
theorem hochschildCosimplicialMap_id (M : Mon C) (X : Bimod M M) :
    hochschildCosimplicialMap M (𝟙 X) = 𝟙 (hochschildCosimplicialObject M X) := by
  refine Cosimplicial.hom_ext_of_δ_σ _ _ fun n ↦ ?_
  rw [hochschildCosimplicialMap_app_mk_eq]
  refine AddCommGrpCat.ext fun f ↦ ?_
  change (f : leftTensorPow M.X n ⟶ X.X) ≫ 𝟙 X.X = f
  simp

@[simp]
theorem hochschildCosimplicialMap_comp (M : Mon C) {X Y Z : Bimod M M}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    hochschildCosimplicialMap M (φ ≫ ψ) =
      hochschildCosimplicialMap M φ ≫ hochschildCosimplicialMap M ψ := by
  refine Cosimplicial.hom_ext_of_δ_σ _ _ fun n ↦ ?_
  rw [NatTrans.comp_app, hochschildCosimplicialMap_app_mk_eq,
    hochschildCosimplicialMap_app_mk_eq, hochschildCosimplicialMap_app_mk_eq]
  refine AddCommGrpCat.ext fun f ↦ ?_
  change (f : leftTensorPow M.X n ⟶ X.X) ≫ (φ.hom ≫ ψ.hom) =
    ((f : leftTensorPow M.X n ⟶ X.X) ≫ φ.hom) ≫ ψ.hom
  rw [Category.assoc]

/-- The Hochschild cosimplicial object as a functor
`Bimod M M ⥤ CosimplicialObject AddCommGrpCat.{v}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCosimplicialFunctor (M : Mon C) :
    Bimod M M ⥤ CosimplicialObject AddCommGrpCat.{v} where
  obj X := hochschildCosimplicialObject M X
  map φ := hochschildCosimplicialMap M φ
  map_id X := hochschildCosimplicialMap_id M X
  map_comp φ ψ := hochschildCosimplicialMap_comp M φ ψ

@[simp]
theorem hochschildCosimplicialFunctor_obj (M : Mon C) (X : Bimod M M) :
    (hochschildCosimplicialFunctor M).obj X = hochschildCosimplicialObject M X :=
  rfl

@[simp]
theorem hochschildCosimplicialFunctor_map (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) :
    (hochschildCosimplicialFunctor M).map φ = hochschildCosimplicialMap M φ :=
  rfl

end MapAndFunctor

end Papers.arxiv_2201_09401
