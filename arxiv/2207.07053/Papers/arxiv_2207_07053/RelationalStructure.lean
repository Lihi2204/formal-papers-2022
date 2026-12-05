module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.CompleteLattice
public import Papers.arxiv_2207_07053.CpoCategory

/-!
# Relational Structures, Admissibility, and Pitts' Knaster–Tarski Proof

This module formalizes the relational-structure framework and Pitts' theorem from Section 1
(`sec:original`, `main.tex:136-145`, `233-352`, and `463-482`) of Arthur Azevedo de Amorim,
*"On Pitts' Relational Properties of Domains"* (`arXiv:2207.07053`):

- `CLatInf`: the category `\mathsf{CLat}_\land` of complete lattices and arbitrary-infimum
  preserving maps (`sInfHom`).
- `RelationalStructure`: a contravariant functor `Cᵒᵖ ⥤ CLatInf`, with inverse image
  `pullbackHom`, left adjoint direct image `directImage`, and total category `RelCat ℛ` with
  faithful projection `relProj ℛ : RelCat ℛ ⥤ C`.
- Lemma `lem:relational-structure-properties` (`main.tex:268-280`): `isRelHom_id_iff`,
  `isRelHom_pullback`, `isRelHom_comp_iff`, and `isRelHom_iInf_iff`.
- Example `ex:relational-structure` (`main.tex:242-251`): `binaryRelStructure` on `ωCPO`.
- Admissibility (`IsAdmissibleRel`, `IsAdmissible`), the `PointedCpoCategory` structure on
  `RelCat ℛ` (`main.tex:463-470`), and the equivalence between a `RelationalAction` and a
  lifted `CpoFunctor` on `RelCat ℛ` (`main.tex:301-308`, `470-482`).
- Example `ex:admissible-relational-structure` (`main.tex:292-299`): a counterexample
  (`not_admissibleBinaryRel_preimage_of_nonStrict`) showing that inverse image along non-strict
  continuous maps in `PointedCPO` need not preserve pointedness, together with the repaired
  admissible relational structure `admissibleBinaryRelStructure` on `StrictPointedCPO`.
- Theorem `thm:minimal-invariant-relations` (`main.tex:136-145`, `317-338`) and Remark
  `rem:uniformity` (`main.tex:340-352`): Pitts' Knaster–Tarski construction of a uniform
  recursive relation `R_D = (i⁻¹)* F(R_D, R_D)`.
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits OmegaCompletePartialOrder

namespace Papers.arxiv_2207_07053

/-! ### The Category `CLatInf` of Complete Lattices and Inf-Preserving Maps -/

/-- The category `CLatInf` (`\mathsf{CLat}_\land`, `main.tex:234-235`) of complete lattices and
functions preserving arbitrary greatest lower bounds (`sInfHom`). -/
structure CLatInf : Type (w + 1) where
  /-- Construct a bundled object of `CLatInf`. -/
  of ::
  /-- The underlying complete lattice. -/
  carrier : Type w
  /-- The complete lattice structure on `carrier`. -/
  [str : CompleteLattice carrier]

namespace CLatInf

instance instCompleteLattice (X : CLatInf.{w}) : CompleteLattice X.carrier :=
  X.str

instance : CoeSort CLatInf.{w} (Type w) :=
  ⟨CLatInf.carrier⟩

instance : Inhabited CLatInf.{w} :=
  ⟨of PUnit⟩

instance : LargeCategory.{w} CLatInf.{w} where
  Hom X Y := sInfHom X Y
  id X := sInfHom.id X
  comp f g := g.comp f

instance : ConcreteCategory CLatInf.{w} (sInfHom · ·) where
  hom f := f
  ofHom f := f

/-- Extensionality for morphisms in `CLatInf`. -/
@[ext]
theorem hom_ext {X Y : CLatInf.{w}} {f g : X ⟶ Y} (h : ∀ a : X, (f : sInfHom X Y) a = g a) :
    f = g :=
  sInfHom.ext h

/-- Identity morphisms in `CLatInf` act as the identity function. -/
@[simp]
theorem id_apply (X : CLatInf.{w}) (a : X) : ((𝟙 X : X ⟶ X) : sInfHom X X) a = a :=
  rfl

/-- Composition in `CLatInf` is reverse function composition (`(f ≫ g) a = g (f a)`). -/
@[simp]
theorem comp_apply {X Y Z : CLatInf.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : X) :
    ((f ≫ g : X ⟶ Z) : sInfHom X Z) a = (g : sInfHom Y Z) ((f : sInfHom X Y) a) :=
  rfl

end CLatInf

/-! ### Relational Structures and the Total Category `RelCat` -/

/-- A *relational structure* on a category `C` (`main.tex:233-240`) is a contravariant functor
`ℛ : Cᵒᵖ ⥤ CLatInf`. -/
abbrev RelationalStructure (C : Type u) [Category.{v} C] :=
  Cᵒᵖ ⥤ CLatInf.{w}

section RelationalStructureAPI

variable {C : Type u} [Category.{v} C] (ℛ : RelationalStructure.{u, v, w} C)

/-- The inverse image homomorphism `f* : ℛ_Y → ℛ_X` induced by `f : X ⟶ Y` (`main.tex:238-240`). -/
def pullbackHom {X Y : C} (f : X ⟶ Y) :
    sInfHom (ℛ.obj (Opposite.op Y)) (ℛ.obj (Opposite.op X)) :=
  ℛ.map f.op

/-- Action of `pullbackHom ℛ f` as the underlying functor map `ℛ.map f.op`. -/
theorem pullbackHom_apply {X Y : C} (f : X ⟶ Y) (S : ℛ.obj (Opposite.op Y)) :
    pullbackHom ℛ f S = (ℛ.map f.op) S := by
  unfold pullbackHom
  rfl

/-- The inverse image along an identity morphism is the identity. -/
@[simp]
theorem pullbackHom_id {X : C} (R : ℛ.obj (Opposite.op X)) :
    pullbackHom ℛ (𝟙 X) R = R := by
  unfold pullbackHom
  rw [op_id, ℛ.map_id]
  rfl

/-- Contravariant functoriality of inverse image: `(f ≫ g)* T = f* (g* T)`. -/
@[simp]
theorem pullbackHom_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (T : ℛ.obj (Opposite.op Z)) :
    pullbackHom ℛ (f ≫ g) T = pullbackHom ℛ f (pullbackHom ℛ g T) := by
  unfold pullbackHom
  rw [op_comp, ℛ.map_comp]
  rfl

/-- Inverse image is monotone. -/
@[gcongr]
theorem pullbackHom_mono {X Y : C} (f : X ⟶ Y) {R S : ℛ.obj (Opposite.op Y)}
    (h : R ≤ S) : pullbackHom ℛ f R ≤ pullbackHom ℛ f S :=
  OrderHomClass.mono (pullbackHom ℛ f) h

/-- Inverse image preserves `⊤` (the empty intersection). -/
theorem pullbackHom_top {X Y : C} (f : X ⟶ Y) :
    pullbackHom ℛ f ⊤ = ⊤ :=
  map_top (pullbackHom ℛ f)

/-- Inverse image preserves arbitrary indexed infima. -/
theorem pullbackHom_iInf {X Y : C} (f : X ⟶ Y) {ι : Sort*}
    (S : ι → ℛ.obj (Opposite.op Y)) :
    pullbackHom ℛ f (⨅ i, S i) = ⨅ i, pullbackHom ℛ f (S i) :=
  map_iInf (pullbackHom ℛ f) S

/-- Inverse image preserves `sInf`. -/
theorem pullbackHom_sInf {X Y : C} (f : X ⟶ Y) (s : Set (ℛ.obj (Opposite.op Y))) :
    pullbackHom ℛ f (sInf s) = sInf (pullbackHom ℛ f '' s) :=
  map_sInf (pullbackHom ℛ f) s

/-- Direct image `f_! : ℛ_X → ℛ_Y`, the left adjoint to `f*` (`main.tex:516-520`). -/
def directImage {X Y : C} (f : X ⟶ Y) (R : ℛ.obj (Opposite.op X)) :
    ℛ.obj (Opposite.op Y) :=
  sInf { S : ℛ.obj (Opposite.op Y) | R ≤ pullbackHom ℛ f S }

/-- `directImage ℛ f` is left adjoint to `pullbackHom ℛ f` (`main.tex:517-520`). -/
theorem galoisConnection_directImage_pullback {X Y : C} (f : X ⟶ Y) :
    GaloisConnection (directImage ℛ f) (pullbackHom ℛ f) := by
  intro R S
  constructor
  · intro h
    have hR : R ≤ pullbackHom ℛ f (directImage ℛ f R) := by
      unfold directImage
      rw [pullbackHom_sInf, le_sInf_iff]
      rintro _ ⟨T, hT, rfl⟩
      exact hT
    exact le_trans hR (pullbackHom_mono ℛ f h)
  · intro h
    exact sInf_le h

/-- A morphism `f : X ⟶ Y` in `C` lifts to a morphism `R → S` in `ℛ` when `R ≤ f* S`
(`main.tex:258-259`). -/
def IsRelHom {X Y : C} (f : X ⟶ Y) (R : ℛ.obj (Opposite.op X))
    (S : ℛ.obj (Opposite.op Y)) : Prop :=
  R ≤ pullbackHom ℛ f S

/-- Characterization of `IsRelHom` as `R ≤ f* S`. -/
theorem isRelHom_iff {X Y : C} {f : X ⟶ Y} {R : ℛ.obj (Opposite.op X)}
    {S : ℛ.obj (Opposite.op Y)} : IsRelHom ℛ f R S ↔ R ≤ pullbackHom ℛ f S :=
  Iff.rfl

/-- Lemma `lem:relational-structure-properties` (1) (`main.tex:272`):
`𝟙 X : R → S ↔ R ≤ S`. -/
theorem isRelHom_id_iff {X : C} {R S : ℛ.obj (Opposite.op X)} :
    IsRelHom ℛ (𝟙 X) R S ↔ R ≤ S := by
  simp [IsRelHom]

/-- Lemma `lem:relational-structure-properties` (2) (`main.tex:273`):
`f : f* S → S`. -/
theorem isRelHom_pullback {X Y : C} (f : X ⟶ Y) (S : ℛ.obj (Opposite.op Y)) :
    IsRelHom ℛ f (pullbackHom ℛ f S) S :=
  le_rfl

/-- Lemma `lem:relational-structure-properties` (3) (`main.tex:274-275`):
`(f ≫ g) : R → S ↔ f : R → g* S`. -/
theorem isRelHom_comp_iff {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    {R : ℛ.obj (Opposite.op X)} {S : ℛ.obj (Opposite.op Z)} :
    IsRelHom ℛ (f ≫ g) R S ↔ IsRelHom ℛ f R (pullbackHom ℛ g S) := by
  simp [IsRelHom]

/-- Lemma `lem:relational-structure-properties` (4) (`main.tex:276-278`):
`f : R → ⋂_{i ∈ I} S_i ↔ ∀ i ∈ I, f : R → S_i`. -/
theorem isRelHom_iInf_iff {X Y : C} {ι : Sort*} (f : X ⟶ Y)
    {R : ℛ.obj (Opposite.op X)} (S : ι → ℛ.obj (Opposite.op Y)) :
    IsRelHom ℛ f R (⨅ i, S i) ↔ ∀ i, IsRelHom ℛ f R (S i) := by
  simp [IsRelHom]

/-- Composition of morphisms in `ℛ`. -/
theorem isRelHom_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {R : ℛ.obj (Opposite.op X)} {S : ℛ.obj (Opposite.op Y)} {T : ℛ.obj (Opposite.op Z)}
    (hf : IsRelHom ℛ f R S) (hg : IsRelHom ℛ g S T) :
    IsRelHom ℛ (f ≫ g) R T := by
  rw [isRelHom_comp_iff]
  exact le_trans hf (pullbackHom_mono ℛ f hg)

/-- Every morphism maps into the top relation `⊤`. -/
theorem isRelHom_top {X Y : C} (f : X ⟶ Y) (R : ℛ.obj (Opposite.op X)) :
    IsRelHom ℛ f R ⊤ := by
  simp [IsRelHom]

/-- Strengthening the domain relation preserves `IsRelHom`. -/
theorem isRelHom_of_le_left {X Y : C} {f : X ⟶ Y} {R R' : ℛ.obj (Opposite.op X)}
    {S : ℛ.obj (Opposite.op Y)} (hR : R' ≤ R) (hf : IsRelHom ℛ f R S) :
    IsRelHom ℛ f R' S :=
  le_trans hR hf

/-- Weakening the codomain relation preserves `IsRelHom`. -/
theorem isRelHom_of_le_right {X Y : C} {f : X ⟶ Y} {R : ℛ.obj (Opposite.op X)}
    {S S' : ℛ.obj (Opposite.op Y)} (hf : IsRelHom ℛ f R S) (hS : S ≤ S') :
    IsRelHom ℛ f R S' :=
  le_trans hf (pullbackHom_mono ℛ f hS)

/-- Adjunction characterization of `IsRelHom` via `directImage`. -/
theorem isRelHom_iff_directImage_le {X Y : C} (f : X ⟶ Y)
    {R : ℛ.obj (Opposite.op X)} {S : ℛ.obj (Opposite.op Y)} :
    IsRelHom ℛ f R S ↔ directImage ℛ f R ≤ S :=
  (galoisConnection_directImage_pullback ℛ f R S).symm

/-- Objects of the total category `RelCat ℛ` associated to a relational structure `ℛ`
(`main.tex:254-264`): pairs `(X, R)` with `X : C` and `R ∈ ℛ_X`. -/
structure RelCat where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The relation over `obj`. -/
  rel : ℛ.obj (Opposite.op obj)

/-- Morphisms in `RelCat ℛ`: morphisms `f : X.obj ⟶ Y.obj` in `C` satisfying `X.rel ≤ f* Y.rel`. -/
@[ext]
structure RelHom (X Y : RelCat ℛ) where
  /-- The underlying morphism in `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- The relational preservation condition `X.rel ≤ hom* Y.rel`. -/
  isRel : IsRelHom ℛ hom X.rel Y.rel

instance instCategoryRelCat : Category.{v} (RelCat ℛ) where
  Hom X Y := RelHom ℛ X Y
  id X := ⟨𝟙 X.obj, (isRelHom_id_iff ℛ).2 le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, isRelHom_comp ℛ f.isRel g.isRel⟩

/-- Underlying morphism of an identity in `RelCat ℛ`. -/
@[simp]
theorem RelCat.id_hom (X : RelCat ℛ) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj :=
  rfl

/-- Underlying morphism of a composition in `RelCat ℛ`. -/
@[simp]
theorem RelCat.comp_hom {X Y Z : RelCat ℛ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The canonical projection functor `p : RelCat ℛ ⥤ C` (`main.tex:263-264`). -/
@[expose]
def relProj : RelCat ℛ ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- `relProj` acts on objects by taking `.obj`. -/
@[simp]
theorem relProj_obj (X : RelCat ℛ) : (relProj ℛ).obj X = X.obj :=
  rfl

/-- `relProj` acts on morphisms by taking `.hom`. -/
@[simp]
theorem relProj_map {X Y : RelCat ℛ} (f : X ⟶ Y) : (relProj ℛ).map f = f.hom :=
  rfl

instance instFaithfulRelProj : (relProj ℛ).Faithful where
  map_injective h := RelHom.ext h

end RelationalStructureAPI

/-! ### Admissibility and Pointed CPO-Category Structure on `RelCat ℛ` -/

section Admissibility

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (ℛ : RelationalStructure.{u, v, w} C)

/-- A relation `S ∈ ℛ_Y` is *admissible* (`main.tex:282-287`) if for every `R ∈ ℛ_X`,
`⊥ : R → S`, and `ωSup c : R → S` whenever `c` is an increasing chain with `c n : R → S`. -/
def IsAdmissibleRel {Y : C} (S : ℛ.obj (Opposite.op Y)) : Prop :=
  (∀ {X : C} (R : ℛ.obj (Opposite.op X)), IsRelHom ℛ (⊥ : X ⟶ Y) R S) ∧
  (∀ {X : C} (R : ℛ.obj (Opposite.op X)) (c : Chain (X ⟶ Y)),
    (∀ n, IsRelHom ℛ (c n) R S) → IsRelHom ℛ (ωSup c) R S)

/-- Characterization of `IsAdmissibleRel`. -/
theorem isAdmissibleRel_iff {Y : C} {S : ℛ.obj (Opposite.op Y)} :
    IsAdmissibleRel ℛ S ↔
      (∀ {X : C} (R : ℛ.obj (Opposite.op X)), IsRelHom ℛ (⊥ : X ⟶ Y) R S) ∧
      (∀ {X : C} (R : ℛ.obj (Opposite.op X)) (c : Chain (X ⟶ Y)),
        (∀ n, IsRelHom ℛ (c n) R S) → IsRelHom ℛ (ωSup c) R S) :=
  Iff.rfl

/-- A relational structure `ℛ` over a pointed `CPO`-category is *admissible* (`main.tex:287`)
if every relation `S ∈ ℛ_Y` is admissible. -/
class IsAdmissible : Prop where
  /-- Every relation in `ℛ` is admissible. -/
  admissible : ∀ {Y : C} (S : ℛ.obj (Opposite.op Y)), IsAdmissibleRel ℛ S

/-- In an admissible relational structure, `⊥ : R → S` for all `R` and `S`. -/
theorem isRelHom_bot [IsAdmissible ℛ] {X Y : C} (R : ℛ.obj (Opposite.op X))
    (S : ℛ.obj (Opposite.op Y)) : IsRelHom ℛ (⊥ : X ⟶ Y) R S :=
  (IsAdmissible.admissible (ℛ := ℛ) S).1 R

/-- In an admissible relational structure, `⊥* S = ⊤`. -/
@[simp]
theorem pullbackHom_bot [IsAdmissible ℛ] {X Y : C} (S : ℛ.obj (Opposite.op Y)) :
    pullbackHom ℛ (⊥ : X ⟶ Y) S = ⊤ :=
  top_unique (isRelHom_bot ℛ ⊤ S)

/-- In an admissible relational structure, morphisms `R → S` are closed under `ωSup` of chains. -/
theorem isRelHom_ωSup [IsAdmissible ℛ] {X Y : C} {R : ℛ.obj (Opposite.op X)}
    {S : ℛ.obj (Opposite.op Y)} (c : Chain (X ⟶ Y)) (hc : ∀ n, IsRelHom ℛ (c n) R S) :
    IsRelHom ℛ (ωSup c) R S :=
  (IsAdmissible.admissible (ℛ := ℛ) S).2 R c hc

/-- Auxiliary `OmegaCompletePartialOrder` on morphisms of `RelCat ℛ` inherited from `C`. -/
@[expose, instance_reducible]
def relHomCpo [IsAdmissible ℛ] (X Y : RelCat ℛ) : OmegaCompletePartialOrder (X ⟶ Y) :=
  let _ : PartialOrder (X ⟶ Y) :=
    PartialOrder.lift (fun f : X ⟶ Y ↦ f.hom) (fun _ _ h ↦ RelHom.ext h)
  OmegaCompletePartialOrder.lift
    ⟨fun f : X ⟶ Y ↦ f.hom, fun _ _ h ↦ h⟩
    (fun c ↦
      ⟨ωSup (c.map ⟨fun f : X ⟶ Y ↦ f.hom, fun _ _ h ↦ h⟩),
        isRelHom_ωSup ℛ _ fun n ↦ (c n).isRel⟩)
    (fun _ _ h ↦ h)
    (fun _ ↦ rfl)

/-- When `ℛ` is admissible, `RelCat ℛ` is a `CPO`-category with order and `ωSup` inherited from
`C` (`main.tex:463-467`). -/
instance instCpoCategoryRelCat [IsAdmissible ℛ] : CpoCategory (RelCat ℛ) where
  homCpo X Y := relHomCpo ℛ X Y
  comp_continuous := fun {X Y Z} ↦ by
    let _ := relHomCpo ℛ X Y
    let _ := relHomCpo ℛ Y Z
    let _ := relHomCpo ℛ X Z
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro p q hpq
      exact comp_le_comp hpq.1 hpq.2
    · intro c
      apply RelHom.ext
      change ωSup _ ≫ ωSup _ = ωSup _
      rw [ωSup_comp_ωSup]
      rfl

/-- In `RelCat ℛ`, `f ≤ g` iff `f.hom ≤ g.hom`. -/
theorem relHom_le_iff [IsAdmissible ℛ] {X Y : RelCat ℛ} {f g : X ⟶ Y} :
    f ≤ g ↔ f.hom ≤ g.hom :=
  Iff.rfl

/-- In `RelCat ℛ`, `(ωSup c).hom` equals the `ωSup` of the projected chain in `C`. -/
theorem relHom_ωSup_hom [IsAdmissible ℛ] {X Y : RelCat ℛ} (c : Chain (X ⟶ Y)) :
    (ωSup c).hom = ωSup (c.map ⟨fun f : X ⟶ Y ↦ f.hom, fun _ _ h ↦ h⟩) :=
  rfl

/-- The projection functor `relProj ℛ : RelCat ℛ ⥤ C` is a `CPO`-functor (`main.tex:464-465`). -/
instance instCpoFunctorRelProj [IsAdmissible ℛ] : CpoFunctor (relProj ℛ) where
  map_continuous := fun {_ _} ↦
    ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h ↦ h, fun _ ↦ rfl⟩

/-- The terminal object `(1, ⊤)` of `RelCat ℛ` (`main.tex:467-470`). -/
noncomputable def isTerminalRelTop : IsTerminal (⟨⊤_ C, ⊤⟩ : RelCat ℛ) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨terminal.from X.obj, isRelHom_top ℛ _ _⟩)
    (fun _ _ ↦ RelHom.ext (terminal.hom_ext _ _))

instance instHasTerminalRelCat : HasTerminal (RelCat ℛ) :=
  let _ : ∀ X : RelCat ℛ, Nonempty (X ⟶ ⟨⊤_ C, ⊤⟩) :=
    fun X ↦ ⟨⟨terminal.from X.obj, isRelHom_top ℛ _ _⟩⟩
  let _ : ∀ X : RelCat ℛ, Subsingleton (X ⟶ ⟨⊤_ C, ⊤⟩) :=
    fun _ ↦ ⟨fun f g ↦ RelHom.ext (terminal.hom_ext f.hom g.hom)⟩
  hasTerminal_of_unique (⟨⊤_ C, ⊤⟩ : RelCat ℛ)

/-- When `ℛ` is admissible over a pointed `CPO`-category `C`, `RelCat ℛ` is a pointed
`CPO`-category (`main.tex:463-470`). -/
instance instPointedCpoCategoryRelCat [IsAdmissible ℛ] : PointedCpoCategory (RelCat ℛ) where
  pointedObj Y :=
    { homBot := fun X ↦
        { bot := ⟨⊥, isRelHom_bot ℛ X.rel Y.rel⟩
          bot_le := fun _ ↦ bot_le }
      comp_bot := fun f ↦ RelHom.ext (comp_bot_eq f.hom) }

/-- The underlying morphism of `⊥` in `RelCat ℛ` is `⊥` in `C`. -/
@[simp]
theorem relHom_bot_hom [IsAdmissible ℛ] {X Y : RelCat ℛ} :
    (⊥ : X ⟶ Y).hom = (⊥ : X.obj ⟶ Y.obj) :=
  rfl

end Admissibility

/-! ### Action of a Mixed-Variance Functor on a Relational Structure (`main.tex:301-308`) -/

section RelationalAction

variable {C : Type u} [Category.{v} C]

/-- An action of a mixed-variance functor `F : Cᵒᵖ × C ⥤ C` on a relational structure `ℛ`
(`main.tex:301-308`): for `R ∈ ℛ_X` and `S ∈ ℛ_Y`, a relation `act R S ∈ ℛ_{F(X, Y)}` such that
`f : R' → R` and `g : S → S'` imply `F(f, g) : F(R, S) → F(R', S')`. -/
structure RelationalAction (F : Cᵒᵖ × C ⥤ C) (ℛ : RelationalStructure.{u, v, w} C) where
  /-- The action on pairs of relations `(R, S) ↦ F(R, S)`. -/
  act : ∀ {X Y : C}, ℛ.obj (Opposite.op X) → ℛ.obj (Opposite.op Y) →
    ℛ.obj (Opposite.op (F.obj (Opposite.op X, Y)))
  /-- Contravariant-covariant functoriality on relational morphisms. -/
  map_rel : ∀ {X X' Y Y' : C}
    {R : ℛ.obj (Opposite.op X)} {R' : ℛ.obj (Opposite.op X')}
    {S : ℛ.obj (Opposite.op Y)} {S' : ℛ.obj (Opposite.op Y')}
    {f : X' ⟶ X} {g : Y ⟶ Y'},
    IsRelHom ℛ f R' R → IsRelHom ℛ g S S' →
    IsRelHom ℛ (F.map (f.op, g)) (act R S) (act R' S')

/-- `RelationalAction.act` is antitone in the first argument and monotone in the second. -/
theorem RelationalAction.act_mono {F : Cᵒᵖ × C ⥤ C} {ℛ : RelationalStructure.{u, v, w} C}
    (actF : RelationalAction F ℛ) {X Y : C}
    {R₁ R₂ : ℛ.obj (Opposite.op X)} {S₁ S₂ : ℛ.obj (Opposite.op Y)}
    (hR : R₂ ≤ R₁) (hS : S₁ ≤ S₂) :
    actF.act R₁ S₁ ≤ actF.act R₂ S₂ := by
  have h := actF.map_rel ((isRelHom_id_iff ℛ).2 hR) ((isRelHom_id_iff ℛ).2 hS)
  have hid : F.map (((𝟙 X).op, 𝟙 Y) : (Opposite.op X, Y) ⟶ (Opposite.op X, Y)) =
      𝟙 (F.obj (Opposite.op X, Y)) := by
    rw [op_id]
    exact F.map_id (Opposite.op X, Y)
  rw [hid, isRelHom_id_iff] at h
  exact h

/-- A `RelationalAction` lifts `F : Cᵒᵖ × C ⥤ C` to a functor
`liftedFunctor : (RelCat ℛ)ᵒᵖ × RelCat ℛ ⥤ RelCat ℛ` over `F` (`main.tex:470-482`). -/
@[expose]
def RelationalAction.liftedFunctor {F : Cᵒᵖ × C ⥤ C} {ℛ : RelationalStructure.{u, v, w} C}
    (actF : RelationalAction F ℛ) : (RelCat ℛ)ᵒᵖ × RelCat ℛ ⥤ RelCat ℛ where
  obj P := ⟨F.obj (Opposite.op P.1.unop.obj, P.2.obj), actF.act P.1.unop.rel P.2.rel⟩
  map f := ⟨F.map (f.1.unop.hom.op, f.2.hom), actF.map_rel f.1.unop.isRel f.2.isRel⟩
  map_id P := by
    apply RelHom.ext
    change F.map (((𝟙 P.1.unop.obj).op, 𝟙 P.2.obj) :
      (Opposite.op P.1.unop.obj, P.2.obj) ⟶ (Opposite.op P.1.unop.obj, P.2.obj)) = 𝟙 _
    rw [op_id]
    exact F.map_id (Opposite.op P.1.unop.obj, P.2.obj)
  map_comp {P Q R} f g := by
    apply RelHom.ext
    change F.map (((g.1.unop.hom ≫ f.1.unop.hom).op, f.2.hom ≫ g.2.hom) :
        (Opposite.op P.1.unop.obj, P.2.obj) ⟶ (Opposite.op R.1.unop.obj, R.2.obj)) =
      F.map ((f.1.unop.hom.op, f.2.hom) :
        (Opposite.op P.1.unop.obj, P.2.obj) ⟶ (Opposite.op Q.1.unop.obj, Q.2.obj)) ≫
      F.map ((g.1.unop.hom.op, g.2.hom) :
        (Opposite.op Q.1.unop.obj, Q.2.obj) ⟶ (Opposite.op R.1.unop.obj, R.2.obj))
    rw [op_comp, ← F.map_comp]
    rfl

/-- The lifted functor strictly commutes with the projection `relProj ℛ` (`main.tex:475-482`). -/
theorem RelationalAction.liftedFunctor_comp_relProj {F : Cᵒᵖ × C ⥤ C}
    {ℛ : RelationalStructure.{u, v, w} C} (actF : RelationalAction F ℛ) :
    actF.liftedFunctor ⋙ relProj ℛ = (relProj ℛ).op.prod (relProj ℛ) ⋙ F :=
  rfl

/-- The lifted functor of a `CPO`-functor action on an admissible relational structure is itself
a `CPO`-functor (`main.tex:472`). -/
instance instCpoFunctorLiftedFunctor [PointedCpoCategory C] {F : Cᵒᵖ × C ⥤ C} [CpoFunctor F]
    {ℛ : RelationalStructure.{u, v, w} C} [IsAdmissible ℛ] (actF : RelationalAction F ℛ) :
    CpoFunctor actF.liftedFunctor where
  map_continuous := fun {P Q} ↦ by
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro f g hfg
      exact CpoFunctor.map_le_map F
        (f := ((f.1.unop.hom.op, f.2.hom) :
          (Opposite.op P.1.unop.obj, P.2.obj) ⟶ (Opposite.op Q.1.unop.obj, Q.2.obj)))
        (g := ((g.1.unop.hom.op, g.2.hom) :
          (Opposite.op P.1.unop.obj, P.2.obj) ⟶ (Opposite.op Q.1.unop.obj, Q.2.obj)))
        ⟨hfg.1, hfg.2⟩
    · intro c
      apply RelHom.ext
      let c1 : Chain (Opposite.op P.1.unop.obj ⟶ Opposite.op Q.1.unop.obj) :=
        c.map ⟨fun f ↦ f.1.unop.hom.op, fun _ _ h ↦ h.1⟩
      let c2 : Chain (P.2.obj ⟶ Q.2.obj) :=
        c.map ⟨fun f ↦ f.2.hom, fun _ _ h ↦ h.2⟩
      have h1 : (ωSup c).1.unop.hom.op = ωSup c1 := by
        apply Quiver.Hom.unop_inj
        rfl
      have h2 : (ωSup c).2.hom = ωSup c2 := rfl
      change F.map (((ωSup c).1.unop.hom.op, (ωSup c).2.hom) :
        (Opposite.op P.1.unop.obj, P.2.obj) ⟶ (Opposite.op Q.1.unop.obj, Q.2.obj)) = _
      rw [h1, h2, ωSup_apply₂_eq (CpoFunctor.map_ωScottContinuous F
        (X := (Opposite.op P.1.unop.obj, P.2.obj)) (Y := (Opposite.op Q.1.unop.obj, Q.2.obj)))]
      rfl

/-- Conversely, any functor `G : (RelCat ℛ)ᵒᵖ × RelCat ℛ ⥤ RelCat ℛ` whose projection onto `C`
equals `F` on objects and morphisms defines a `RelationalAction F ℛ` (`main.tex:470-482`). -/
def RelationalAction.ofLiftedFunctor {F : Cᵒᵖ × C ⥤ C} {ℛ : RelationalStructure.{u, v, w} C}
    (G : (RelCat ℛ)ᵒᵖ × RelCat ℛ ⥤ RelCat ℛ)
    (hobj : ∀ (X Y : RelCat ℛ), (G.obj (Opposite.op X, Y)).obj = F.obj (Opposite.op X.obj, Y.obj))
    (hmap : ∀ {X X' Y Y' : RelCat ℛ} (f : X' ⟶ X) (g : Y ⟶ Y'),
      (G.map (f.op, g)).hom ≫ eqToHom (hobj X' Y') =
        eqToHom (hobj X Y) ≫ F.map (f.hom.op, g.hom)) :
    RelationalAction F ℛ where
  act {X Y} R S := pullbackHom ℛ (eqToHom (hobj ⟨X, R⟩ ⟨Y, S⟩).symm)
    (G.obj (Opposite.op ⟨X, R⟩, ⟨Y, S⟩)).rel
  map_rel {X X' Y Y' R R' S S' f g} hf hg := by
    let fR : (⟨X', R'⟩ : RelCat ℛ) ⟶ ⟨X, R⟩ := ⟨f, hf⟩
    let gR : (⟨Y, S⟩ : RelCat ℛ) ⟶ ⟨Y', S'⟩ := ⟨g, hg⟩
    let fg : (Opposite.op (⟨X, R⟩ : RelCat ℛ), (⟨Y, S⟩ : RelCat ℛ)) ⟶
        (Opposite.op (⟨X', R'⟩ : RelCat ℛ), (⟨Y', S'⟩ : RelCat ℛ)) := (fR.op, gR)
    have hrel := (G.map fg).isRel
    have hcomm := hmap fR gR
    have hcomm' : eqToHom (hobj ⟨X, R⟩ ⟨Y, S⟩).symm ≫ (G.map fg).hom =
        F.map (f.op, g) ≫ eqToHom (hobj ⟨X', R'⟩ ⟨Y', S'⟩).symm := by
      have h := congrArg (fun k ↦ eqToHom (hobj ⟨X, R⟩ ⟨Y, S⟩).symm ≫ k ≫
        eqToHom (hobj ⟨X', R'⟩ ⟨Y', S'⟩).symm) hcomm
      simpa [fg, Category.assoc] using h
    unfold IsRelHom at hrel ⊢
    rw [← pullbackHom_comp, ← hcomm', pullbackHom_comp]
    exact pullbackHom_mono ℛ _ hrel

end RelationalAction

/-! ### Examples 1.2 and 1.4 (`ex:relational-structure`, `ex:admissible-relational-structure`) -/

/-- Example `ex:relational-structure` (`main.tex:242-251`): binary relations on `ωCPO` ordered by
inclusion, with inverse image along continuous functions. -/
@[expose]
def binaryRelStructure : RelationalStructure.{u + 1, u, u} ωCPO.{u} where
  obj X := CLatInf.of (Set (X.unop × X.unop))
  map f :=
    { toFun := fun S ↦ (fun p ↦ (f.unop p.1, f.unop p.2)) ⁻¹' S
      map_sInf' := fun s ↦ by
        ext p
        simp only [Set.mem_preimage, Set.sInf_eq_sInter, Set.mem_sInter, Set.mem_image]
        constructor
        · rintro h _ ⟨S, hS, rfl⟩
          exact h S hS
        · intro h S hS
          exact h _ ⟨S, hS, rfl⟩ }
  map_id _ := by
    apply CLatInf.hom_ext
    intro S
    rfl
  map_comp _ _ := by
    apply CLatInf.hom_ext
    intro S
    rfl

/-- An *admissible binary relation* on a pointed `ω`-CPO `X` (`main.tex:297-299`): a subset of
`X × X` containing `(⊥, ⊥)` and closed under `ωSup` of increasing chains. -/
@[ext]
structure AdmissibleBinaryRel (X : Type u) [OmegaCompletePartialOrder X] [OrderBot X] where
  /-- The underlying set of related pairs. -/
  carrier : Set (X × X)
  /-- The pair `(⊥, ⊥)` belongs to the relation. -/
  bot_mem : (⊥, ⊥) ∈ carrier
  /-- The relation is closed under `ωSup` of chains in `X × X`. -/
  ωSup_mem : ∀ c : Chain (X × X), (∀ n, c n ∈ carrier) → ωSup c ∈ carrier

namespace AdmissibleBinaryRel

variable {X : Type u} [OmegaCompletePartialOrder X] [OrderBot X]

instance : PartialOrder (AdmissibleBinaryRel X) :=
  PartialOrder.lift AdmissibleBinaryRel.carrier (fun _ _ h ↦ AdmissibleBinaryRel.ext h)

instance : InfSet (AdmissibleBinaryRel X) where
  sInf s :=
    { carrier := ⋂ R ∈ s, R.carrier
      bot_mem := Set.mem_iInter₂.2 fun R _ ↦ R.bot_mem
      ωSup_mem := fun c hc ↦ Set.mem_iInter₂.2 fun R hR ↦
        R.ωSup_mem c fun n ↦ Set.mem_iInter₂.1 (hc n) R hR }

instance : CompleteLattice (AdmissibleBinaryRel X) :=
  completeLatticeOfInf (AdmissibleBinaryRel X) fun s ↦ by
    constructor
    · intro R hR p hp
      exact Set.mem_iInter₂.1 hp R hR
    · intro R hR p hp
      exact Set.mem_iInter₂.2 fun S hS ↦ hR hS hp

/-- The carrier of `sInf s` is the intersection of the carriers. -/
@[simp]
theorem carrier_sInf (s : Set (AdmissibleBinaryRel X)) :
    (sInf s).carrier = ⋂ R ∈ s, R.carrier :=
  rfl

/-- The least admissible binary relation has carrier `{(⊥, ⊥)}`. -/
theorem carrier_bot : (⊥ : AdmissibleBinaryRel X).carrier = {(⊥, ⊥)} := by
  apply Set.Subset.antisymm
  · let botRel : AdmissibleBinaryRel X :=
      { carrier := {(⊥, ⊥)}
        bot_mem := rfl
        ωSup_mem := fun c hc ↦ by
          have h1 : ∀ n, (c n).1 = ⊥ := fun n ↦ congrArg Prod.fst (hc n)
          have h2 : ∀ n, (c n).2 = ⊥ := fun n ↦ congrArg Prod.snd (hc n)
          apply Prod.ext
          · exact ωSup_eq_of_eventually_const (c.map OrderHom.fst) ⊥ (N := 0) fun n _ ↦ h1 n
          · exact ωSup_eq_of_eventually_const (c.map OrderHom.snd) ⊥ (N := 0) fun n _ ↦ h2 n }
    exact (bot_le : (⊥ : AdmissibleBinaryRel X) ≤ botRel)
  · intro p hp
    rw [Set.mem_singleton_iff.1 hp]
    exact (⊥ : AdmissibleBinaryRel X).bot_mem

/-- The greatest admissible binary relation has carrier `Set.univ`. -/
theorem carrier_top : (⊤ : AdmissibleBinaryRel X).carrier = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  let topRel : AdmissibleBinaryRel X :=
    { carrier := Set.univ
      bot_mem := Set.mem_univ _
      ωSup_mem := fun _ _ ↦ Set.mem_univ _ }
  exact (le_top : topRel ≤ (⊤ : AdmissibleBinaryRel X))

end AdmissibleBinaryRel

/-- Formalization Note (counterexample to literal `ex:admissible-relational-structure`,
`main.tex:292-299`): in the full subcategory `PointedCPO` of pointed `ω`-CPOs with *all*
continuous functions (as defined on `main.tex:213-216`), the inverse image of an admissible
binary relation along a non-strict continuous function need not contain `(⊥, ⊥)`.
Concretely, on `X = Set PUnit` (`∅ < Set.univ`), `f = const Set.univ` is continuous and
`S = {(∅, ∅)}` is admissible, yet `(⊥, ⊥) ∉ (f × f)⁻¹(S)`. -/
theorem not_admissibleBinaryRel_preimage_of_nonStrict :
    ∃ (X : PointedCPO.{0}) (f : X ⟶ X) (S : AdmissibleBinaryRel X),
      (⊥, ⊥) ∉ (fun p : X × X ↦ ((f : X →𝒄 X) p.1, (f : X →𝒄 X) p.2)) ⁻¹' S.carrier := by
  let X : PointedCPO.{0} := PointedCPO.of (Set PUnit.{1})
  let f : X ⟶ X := ContinuousHom.const (Set.univ : Set PUnit.{1})
  let S : AdmissibleBinaryRel X :=
    { carrier := {(∅, ∅)}
      bot_mem := rfl
      ωSup_mem := fun c hc ↦ by
        have h1 : ∀ n, (c n).1 = ∅ := fun n ↦ congrArg Prod.fst (hc n)
        have h2 : ∀ n, (c n).2 = ∅ := fun n ↦ congrArg Prod.snd (hc n)
        apply Prod.ext
        · exact ωSup_eq_of_eventually_const (c.map OrderHom.fst) ∅ (N := 0) fun n _ ↦ h1 n
        · exact ωSup_eq_of_eventually_const (c.map OrderHom.snd) ∅ (N := 0) fun n _ ↦ h2 n }
  refine ⟨X, f, S, ?_⟩
  intro hmem
  have h1 : (Set.univ : Set PUnit.{1}) = ∅ := congrArg Prod.fst hmem
  have : PUnit.unit.{1} ∈ (∅ : Set PUnit.{1}) := h1 ▸ Set.mem_univ PUnit.unit.{1}
  exact this

/-- Repaired Example `ex:admissible-relational-structure` (`main.tex:292-299`): on the pointed
`CPO`-category `StrictPointedCPO` of pointed `ω`-CPOs and *strict* continuous functions,
admissible binary relations form a relational structure under inverse image. -/
@[expose]
def admissibleBinaryRelStructure :
    RelationalStructure.{u + 1, u, u} StrictPointedCPO.{u} where
  obj X := CLatInf.of (AdmissibleBinaryRel X.unop)
  map {X Y} f :=
    let g : StrictContinuousHom Y.unop X.unop := f.unop
    { toFun := fun S ↦
        { carrier := (fun p : Y.unop × Y.unop ↦ (g p.1, g p.2)) ⁻¹' S.carrier
          bot_mem := by
            change (g ⊥, g ⊥) ∈ S.carrier
            rw [g.map_bot]
            exact S.bot_mem
          ωSup_mem := fun c hc ↦ by
            have h1 : g (ωSup (c.map OrderHom.fst)) =
                ωSup ((c.map OrderHom.fst).map g.toContinuousHom.toOrderHom) :=
              g.map_ωSup _
            have h2 : g (ωSup (c.map OrderHom.snd)) =
                ωSup ((c.map OrderHom.snd).map g.toContinuousHom.toOrderHom) :=
              g.map_ωSup _
            change (g (ωSup (c.map OrderHom.fst)), g (ωSup (c.map OrderHom.snd))) ∈ S.carrier
            rw [h1, h2]
            exact S.ωSup_mem
              ⟨fun n ↦ (g (c n).1, g (c n).2),
                fun _ _ h ↦ ⟨g.monotone (c.monotone h).1, g.monotone (c.monotone h).2⟩⟩
              hc }
      map_sInf' := fun s ↦ by
        ext p
        simp only [AdmissibleBinaryRel.carrier_sInf, Set.mem_preimage, Set.mem_iInter,
          Set.mem_image]
        constructor
        · rintro h _ ⟨S, hS, rfl⟩
          exact h S hS
        · intro h S hS
          exact h _ ⟨S, hS, rfl⟩ }
  map_id _ := by
    apply CLatInf.hom_ext
    intro S
    rfl
  map_comp _ _ := by
    apply CLatInf.hom_ext
    intro S
    rfl

/-- Membership in `pullbackHom admissibleBinaryRelStructure f S`. -/
theorem admissibleBinaryRelStructure_pullback_mem {X Y : StrictPointedCPO.{u}} (f : X ⟶ Y)
    (S : admissibleBinaryRelStructure.{u}.obj (Opposite.op Y)) (x y : X) :
    (x, y) ∈ (pullbackHom admissibleBinaryRelStructure.{u} f S).carrier ↔
      (f x, f y) ∈ S.carrier := by
  rw [pullbackHom_apply]
  rfl

/-- Characterization of `IsRelHom` for `admissibleBinaryRelStructure`. -/
theorem isRelHom_admissibleBinaryRel_iff {X Y : StrictPointedCPO.{u}} (f : X ⟶ Y)
    (R : admissibleBinaryRelStructure.{u}.obj (Opposite.op X))
    (S : admissibleBinaryRelStructure.{u}.obj (Opposite.op Y)) :
    IsRelHom admissibleBinaryRelStructure.{u} f R S ↔
      ∀ x y : X, (x, y) ∈ R.carrier → (f x, f y) ∈ S.carrier := by
  rw [isRelHom_iff]
  constructor
  · intro h x y hxy
    exact (admissibleBinaryRelStructure_pullback_mem f S x y).1 (h hxy)
  · intro h ⟨x, y⟩ hxy
    exact (admissibleBinaryRelStructure_pullback_mem f S x y).2 (h x y hxy)

/-- Repaired Example `ex:admissible-relational-structure`: `admissibleBinaryRelStructure` on
`StrictPointedCPO` is an admissible relational structure (`main.tex:292-299`). -/
instance instIsAdmissibleBinaryRelStructure :
    IsAdmissible admissibleBinaryRelStructure.{u} where
  admissible {Y} S := by
    constructor
    · intro X R p _
      change ((⊥ : StrictContinuousHom X Y) p.1, (⊥ : StrictContinuousHom X Y) p.2) ∈ S.carrier
      exact S.bot_mem
    · intro X R c hc p hp
      change ((ωSup c : StrictContinuousHom X Y) p.1,
        (ωSup c : StrictContinuousHom X Y) p.2) ∈ S.carrier
      exact S.ωSup_mem
        ⟨fun n ↦ ((c n : StrictContinuousHom X Y) p.1, (c n : StrictContinuousHom X Y) p.2),
          fun _ _ h ↦ ⟨c.monotone h p.1, c.monotone h p.2⟩⟩
        fun n ↦ hc n hp

/-! ### Pitts' Theorem via Knaster–Tarski (`thm:minimal-invariant-relations`) -/

section KnasterTarskiDef

variable {C : Type u} [Category.{v} C]
variable (F : Cᵒᵖ × C ⥤ C)
variable (ℛ : RelationalStructure.{u, v, w} C)
variable (actF : RelationalAction F ℛ)
variable (D : C) (i : F.obj (Opposite.op D, D) ≅ D)

/-- The monotone operator `Ψ : ℛ_Dᵒᵈ × ℛ_D →o ℛ_Dᵒᵈ × ℛ_D` separating contravariant and
covariant arguments (`main.tex:322-328`):
`Ψ(R⁻, R⁺) = ((i⁻¹)* F(R⁺, R⁻), (i⁻¹)* F(R⁻, R⁺))`. -/
def knasterTarskiOp :
    ((ℛ.obj (Opposite.op D))ᵒᵈ × ℛ.obj (Opposite.op D)) →o
      ((ℛ.obj (Opposite.op D))ᵒᵈ × ℛ.obj (Opposite.op D)) where
  toFun p :=
    (OrderDual.toDual (pullbackHom ℛ i.inv (actF.act p.2 (OrderDual.ofDual p.1))),
      pullbackHom ℛ i.inv (actF.act (OrderDual.ofDual p.1) p.2))
  monotone' p q hpq := by
    have h1 : OrderDual.ofDual q.1 ≤ OrderDual.ofDual p.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    exact ⟨pullbackHom_mono ℛ i.inv (actF.act_mono h2 h1),
      pullbackHom_mono ℛ i.inv (actF.act_mono h1 h2)⟩

/-- First component of `knasterTarskiOp`. -/
theorem knasterTarskiOp_fst (p : (ℛ.obj (Opposite.op D))ᵒᵈ × ℛ.obj (Opposite.op D)) :
    OrderDual.ofDual (knasterTarskiOp F ℛ actF D i p).1 =
      pullbackHom ℛ i.inv (actF.act p.2 (OrderDual.ofDual p.1)) := by
  unfold knasterTarskiOp
  rfl

/-- Second component of `knasterTarskiOp`. -/
theorem knasterTarskiOp_snd (p : (ℛ.obj (Opposite.op D))ᵒᵈ × ℛ.obj (Opposite.op D)) :
    (knasterTarskiOp F ℛ actF D i p).2 =
      pullbackHom ℛ i.inv (actF.act (OrderDual.ofDual p.1) p.2) := by
  unfold knasterTarskiOp
  rfl

/-- The recursive relation constructed via Knaster–Tarski's least fixed point
(`main.tex:328-337`). -/
def knasterTarskiRel : ℛ.obj (Opposite.op D) :=
  (knasterTarskiOp F ℛ actF D i).lfp.2

end KnasterTarskiDef

section KnasterTarskiProof

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]
variable (ℛ : RelationalStructure.{u, v, w} C) [IsAdmissible ℛ]
variable (actF : RelationalAction F ℛ)
variable (D : C) (i : F.obj (Opposite.op D, D) ≅ D)

/-- Key lemma in Proof 1 (`main.tex:333-335`): `π_n : R_D⁻ → R_D⁺` for every `n ∈ ℕ`. -/
private theorem projChain_isRelHom_lfp (n : ℕ) :
    IsRelHom ℛ (projChain F D i n)
      (OrderDual.ofDual (knasterTarskiOp F ℛ actF D i).lfp.1)
      (knasterTarskiOp F ℛ actF D i).lfp.2 := by
  let fp := (knasterTarskiOp F ℛ actF D i).lfp
  have hfp : knasterTarskiOp F ℛ actF D i fp = fp := OrderHom.map_lfp _
  have hminus : pullbackHom ℛ i.inv (actF.act fp.2 (OrderDual.ofDual fp.1)) =
      OrderDual.ofDual fp.1 := by
    rw [← knasterTarskiOp_fst F ℛ actF D i fp, hfp]
  have hplus : pullbackHom ℛ i.inv (actF.act (OrderDual.ofDual fp.1) fp.2) = fp.2 := by
    rw [← knasterTarskiOp_snd F ℛ actF D i fp, hfp]
  induction n with
  | zero =>
    rw [projChain_zero]
    exact isRelHom_bot ℛ _ _
  | succ n ih =>
    rw [projChain_succ, projStep_eq]
    have h1 : IsRelHom ℛ i.inv (OrderDual.ofDual fp.1) (actF.act fp.2 (OrderDual.ofDual fp.1)) :=
      isRelHom_of_le_left ℛ (le_of_eq hminus.symm) (isRelHom_pullback ℛ i.inv _)
    have h2 : IsRelHom ℛ (F.map ((projChain F D i n).op, projChain F D i n))
        (actF.act fp.2 (OrderDual.ofDual fp.1))
        (actF.act (OrderDual.ofDual fp.1) fp.2) :=
      actF.map_rel ih ih
    have h3 : IsRelHom ℛ i.hom (actF.act (OrderDual.ofDual fp.1) fp.2) fp.2 := by
      refine isRelHom_of_le_right ℛ ?_ (le_of_eq hplus)
      rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
    exact isRelHom_comp ℛ h1 (isRelHom_comp ℛ h2 h3)

/-- Under the minimal invariant property, the two components of the Knaster–Tarski fixed point
coincide: `R_D⁻ = R_D⁺` (`main.tex:329-337`). -/
private theorem knasterTarski_fst_eq_snd (hmin : IsMinimalInvariant F D i) :
    OrderDual.ofDual (knasterTarskiOp F ℛ actF D i).lfp.1 =
      (knasterTarskiOp F ℛ actF D i).lfp.2 := by
  let Ψ := knasterTarskiOp F ℛ actF D i
  have hfp : Ψ Ψ.lfp = Ψ.lfp := OrderHom.map_lfp Ψ
  have h1 : pullbackHom ℛ i.inv (actF.act Ψ.lfp.2 (OrderDual.ofDual Ψ.lfp.1)) =
      OrderDual.ofDual Ψ.lfp.1 := by
    rw [← knasterTarskiOp_fst F ℛ actF D i Ψ.lfp, hfp]
  have h2 : pullbackHom ℛ i.inv (actF.act (OrderDual.ofDual Ψ.lfp.1) Ψ.lfp.2) = Ψ.lfp.2 := by
    rw [← knasterTarskiOp_snd F ℛ actF D i Ψ.lfp, hfp]
  let swapped : (ℛ.obj (Opposite.op D))ᵒᵈ × ℛ.obj (Opposite.op D) :=
    (OrderDual.toDual Ψ.lfp.2, OrderDual.ofDual Ψ.lfp.1)
  have hswapped : Ψ swapped = swapped := by
    apply Prod.ext
    · exact congrArg OrderDual.toDual h2
    · exact h1
  have hle : Ψ.lfp ≤ swapped := Ψ.lfp_le_fixed hswapped
  have hplus_le_minus : Ψ.lfp.2 ≤ OrderDual.ofDual Ψ.lfp.1 := hle.2
  have hminus_le_plus : OrderDual.ofDual Ψ.lfp.1 ≤ Ψ.lfp.2 := by
    have hlim : IsRelHom ℛ (ωSup (projChain F D i))
        (OrderDual.ofDual Ψ.lfp.1) Ψ.lfp.2 :=
      isRelHom_ωSup ℛ (projChain F D i) (projChain_isRelHom_lfp F ℛ actF D i)
    rw [hmin.ωSup_projChain_eq_id, isRelHom_id_iff] at hlim
    exact hlim
  exact le_antisymm hminus_le_plus hplus_le_minus

/-- The Knaster–Tarski relation satisfies `R_D = (i⁻¹)* F(R_D, R_D)`. -/
theorem knasterTarskiRel_eq (hmin : IsMinimalInvariant F D i) :
    knasterTarskiRel F ℛ actF D i =
      pullbackHom ℛ i.inv
        (actF.act (knasterTarskiRel F ℛ actF D i) (knasterTarskiRel F ℛ actF D i)) := by
  have heq := knasterTarski_fst_eq_snd F ℛ actF D i hmin
  have hfp : knasterTarskiOp F ℛ actF D i (knasterTarskiOp F ℛ actF D i).lfp =
      (knasterTarskiOp F ℛ actF D i).lfp := OrderHom.map_lfp _
  have h2 : pullbackHom ℛ i.inv
      (actF.act (OrderDual.ofDual (knasterTarskiOp F ℛ actF D i).lfp.1)
        (knasterTarskiOp F ℛ actF D i).lfp.2) =
      (knasterTarskiOp F ℛ actF D i).lfp.2 := by
    rw [← knasterTarskiOp_snd F ℛ actF D i _, hfp]
  rw [heq] at h2
  exact h2.symm

/-- Remark `rem:uniformity` (`main.tex:340-352`): the constructed relation `R_D` is uniform, i.e.
`π_n : R_D → R_D` for every `n ∈ ℕ`. -/
theorem knasterTarskiRel_uniform (hmin : IsMinimalInvariant F D i) (n : ℕ) :
    IsRelHom ℛ (projChain F D i n)
      (knasterTarskiRel F ℛ actF D i) (knasterTarskiRel F ℛ actF D i) := by
  have h := projChain_isRelHom_lfp F ℛ actF D i n
  rw [knasterTarski_fst_eq_snd F ℛ actF D i hmin] at h
  exact h

/-- Theorem `thm:minimal-invariant-relations` (`main.tex:136-145`, Pitts 1996, Knaster–Tarski
proof `main.tex:317-338`) together with Remark `rem:uniformity` (`main.tex:340-352`):
there exists a uniform relation `R_D ∈ ℛ_D` satisfying `R_D = (i⁻¹)* F(R_D, R_D)`. -/
theorem minimal_invariant_relations_uniform (hmin : IsMinimalInvariant F D i) :
    ∃ R_D : ℛ.obj (Opposite.op D),
      R_D = pullbackHom ℛ i.inv (actF.act R_D R_D) ∧
      ∀ n : ℕ, IsRelHom ℛ (projChain F D i n) R_D R_D :=
  ⟨knasterTarskiRel F ℛ actF D i,
    knasterTarskiRel_eq F ℛ actF D i hmin,
    knasterTarskiRel_uniform F ℛ actF D i hmin⟩

/-- Theorem `thm:minimal-invariant-relations` (`main.tex:136-145`, Pitts 1996):
given a pointed `CPO`-category `C` with an admissible relational structure `ℛ`, a `CPO`-functor
`F : Cᵒᵖ × C ⥤ C` acting on `ℛ`, and a minimal invariant `i : F(D, D) ≅ D`, there exists
`R_D ∈ ℛ_D` such that `R_D = (i⁻¹)* F(R_D, R_D)`. -/
theorem minimal_invariant_relations (hmin : IsMinimalInvariant F D i) :
    ∃ R_D : ℛ.obj (Opposite.op D),
      R_D = pullbackHom ℛ i.inv (actF.act R_D R_D) :=
  ⟨knasterTarskiRel F ℛ actF D i, knasterTarskiRel_eq F ℛ actF D i hmin⟩

end KnasterTarskiProof

end Papers.arxiv_2207_07053
