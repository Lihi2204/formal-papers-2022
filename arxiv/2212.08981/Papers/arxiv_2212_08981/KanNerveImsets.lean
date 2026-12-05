module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Retract
public import Papers.arxiv_2212_08981.Defs

/-!
# Kan Fibrations, Higher-Order Categories, Imsets, and the Nerve Embedding

This module formalizes the homotopy-theoretic, higher-categorical, imset, and categorical nerve
sections of Sridhar Mahadevan, *A Layered Architecture for Universal Causality*
(`arXiv:2212.08981v1`), on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_08981.IsObjectRetract`, `IsMorphismRetract`, `arrowToFin2Functor`,
  `IsClosedUnderRetracts`, `CylinderHomotopy`, `cylinderHomotopyEquivSSetHomotopy`: Object retracts,
  morphism retracts in `Arrow C` and `Fin 2 ⥤ C`, retract closure of morphism classes bridged to
  `MorphismProperty.IsStableUnderRetracts`, and simplicial cylinder homotopies $\Delta^1 \times X
  \to Y$ bridged to `SSet.Homotopy`.
* `Papers.arxiv_2212_08981.IsKanFibration`, `isKanFibration_iff_fibration`,
  `kanComplex_iff_isKanFibration_terminalFrom`, `kanComplex_iff_isKanFibration_toStdSimplexZero`,
  `isKanFibration_of_isIso`, `isStableUnderRetracts_kanFibrationProperty`: Kan fibrations, Quillen
  fibration equivalence, Kan complex terminal projection characterization, isomorphism fibration
  property, and stability under morphism retracts.
* `Papers.arxiv_2212_08981.quasicategory_iff_innerHornFilling`, `HasPropertyK`,
  `hasPropertyK_iff_kanComplex`, `HasPropertyC`, `HasPropertyC.quasicategory`,
  `hasPropertyC_of_isStrictSegal`, `hasPropertyC_nerve`: Inner-horn characterization of
  `SSet.Quasicategory`, all-horn filling (`HasPropertyK` $\leftrightarrow$ `SSet.KanComplex`), and
  unique inner-horn filling (`HasPropertyC`) satisfied by `CategoryTheory.nerve C` for every
  category `C`.
* `Papers.arxiv_2212_08981.Imset`, `StructuralImset`, `imsetDelta`, `elementaryImset`,
  `standardImset`, `serialDigraph3`, `reverseSerialDigraph3`, `divergerDigraph3`,
  `colliderDigraph3`, `completeDigraph3`: Combinatorial, structural, elementary, and standard DAG
  imsets following Studený, unique Dirac basis expansion, three-variable Markov-equivalence
  coincidence ($A \to B \to C$, $A \leftarrow B \leftarrow C$, $A \leftarrow B \to C$), separation
  from the collider $A \to C \leftarrow B$, vanishing on the complete three-variable DAG, and exact
  formula on edgeless DAGs.
* `Papers.arxiv_2212_08981.functor_faithful_iff_forall_map_injective`,
  `functor_full_iff_forall_map_surjective`, `functor_fullyFaithful_iff_forall_map_bijective`,
  `nerve_simplex_eq_composableArrows`, `nerveHomEquiv`, `nerveFunctorFullyFaithful`,
  `cduFunctor_toFunctor_injective`, `cduFunctor_nerveMap_injective`, `cduFunctorNerveEmbedding`:
  Full/faithful/fully-faithful characterizations and full faithfulness of the categorical nerve on
  arbitrary categories, `Cat`, and CDU symmetric monoidal categories, plus injectivity of the
  induced nerve action on `CDUFunctor`.

## Source correspondence

* `uci.tex`, lines 662–678 (Definitions 15–17: object retracts,
  morphism retracts in $\mathbf{Hom}([1], \mathcal{C})$ and retract-closed classes, and cylinder
  homotopies $\Delta^1 \times X \to Y$).
* `uci.tex`, lines 680–708 (Definition 18 and Examples 9–11: Kan
  fibrations, Kan complexes via $X \to \Delta^0$, isomorphisms, and retract stability).
* `uci.tex`, lines 710–732 (Definition 19 `\label{ic}`:
  $\infty$-categories / quasicategories, Property K, and Property C for categorical nerves).
* `uci.tex`, lines 734–765 and Figures 7–8 (Subsection 3.6:
  combinatorial, elementary, structural, and standard DAG imsets and 3-variable essential graphs).
* `uci.tex`, lines 800–848 (Definitions 21–22
  `\label{fully-faithful}` and Theorems 2–3: faithful, full, and fully faithful functors, nerve of
  a category, Kerodon Tag 002Y full faithfulness, and CDU category nerve embedding).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory MonoidalCategory CopyDiscardCategory ComonObj Opposite
open scoped BigOperators Simplicial

universe v v₁ v₂ u u₁ u₂

section RetractsAndHomotopy

/-- An object $X$ is a *retract* of $X'$ in a category $\mathcal{C}$ if there exist morphisms
$i : X \to X'$ and $r : X' \to X$ with $i \gg r = \mathrm{id}_X$ (`CategoryTheory.Retract X X'`). -/
def IsObjectRetract {C : Type u} [Category.{v} C] (X X' : C) : Prop :=
  Nonempty (Retract X X')

lemma isObjectRetract_def {C : Type u} [Category.{v} C] (X X' : C) :
    IsObjectRetract X X' = Nonempty (Retract X X') := by rfl

@[simp]
lemma isObjectRetract_iff {C : Type u} [Category.{v} C] {X X' : C} :
    IsObjectRetract X X' ↔ Nonempty (Retract X X') := by rfl

/-- Explicit section-retraction characterization of `IsObjectRetract`. -/
theorem isObjectRetract_iff_exists {C : Type u} [Category.{v} C] (X X' : C) :
    IsObjectRetract X X' ↔ ∃ (i : X ⟶ X') (r : X' ⟶ X), i ≫ r = 𝟙 X :=
  ⟨fun ⟨h⟩ ↦ ⟨h.i, h.r, h.retract⟩, fun ⟨i, r, hir⟩ ↦ ⟨⟨i, r, hir⟩⟩⟩

/-- Every object is a retract of itself. -/
theorem isObjectRetract_refl {C : Type u} [Category.{v} C] (X : C) : IsObjectRetract X X :=
  ⟨Retract.refl X⟩

/-- Transitivity of object retracts. -/
theorem IsObjectRetract.trans {C : Type u} [Category.{v} C] {X Y Z : C}
    (h₁ : IsObjectRetract X Y) (h₂ : IsObjectRetract Y Z) : IsObjectRetract X Z := by
  obtain ⟨r₁⟩ := h₁; obtain ⟨r₂⟩ := h₂; exact ⟨r₁.trans r₂⟩

/-- A morphism $f : X \to Y$ is a *retract* of a morphism $f' : X' \to Y'$ if `Arrow.mk f` is a
retract of `Arrow.mk f'` in `Arrow C` (`CategoryTheory.RetractArrow f f'`). -/
def IsMorphismRetract {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (f : X ⟶ Y) (f' : X' ⟶ Y') : Prop :=
  Nonempty (RetractArrow f f')

lemma isMorphismRetract_def {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (f : X ⟶ Y) (f' : X' ⟶ Y') :
    IsMorphismRetract f f' = Nonempty (RetractArrow f f') := by rfl

@[simp]
lemma isMorphismRetract_iff {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} :
    IsMorphismRetract f f' ↔ Nonempty (RetractArrow f f') := by rfl

/-- Representation of a morphism $f : X \to Y$ as an object of the functor category
$\mathbf{Hom}([1], \mathcal{C})$ (`Fin 2 ⥤ C`). -/
@[expose]
def arrowToFin2Functor {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Fin 2 ⥤ C where
  obj | 0 => X | 1 => Y
  map {i j} g :=
    match i, j, g with
    | 0, 0, _ => 𝟙 X
    | 0, 1, _ => f
    | 1, 0, g => absurd (leOfHom g) (by decide)
    | 1, 1, _ => 𝟙 Y
  map_id i := by fin_cases i <;> rfl
  map_comp {i j k} g h := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd (leOfHom g) (by decide) | exact absurd (leOfHom h) (by decide) | simp

@[simp]
lemma arrowToFin2Functor_obj_zero {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (arrowToFin2Functor f).obj 0 = X := by rfl

@[simp]
lemma arrowToFin2Functor_obj_one {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (arrowToFin2Functor f).obj 1 = Y := by rfl

@[simp]
lemma arrowToFin2Functor_map_zero_one {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (arrowToFin2Functor f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f := by rfl

/-- Morphisms in `Arrow C` between `Arrow.mk f` and `Arrow.mk f'` correspond bijectively to natural
transformations in `Fin 2 ⥤ C` between `arrowToFin2Functor f` and `arrowToFin2Functor f'`. -/
def arrowHomEquivFin2NatTrans {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (f : X ⟶ Y) (f' : X' ⟶ Y') :
    (Arrow.mk f ⟶ Arrow.mk f') ≃ (arrowToFin2Functor f ⟶ arrowToFin2Functor f') where
  toFun sq :=
    { app | 0 => sq.left | 1 => sq.right
      naturality i j g := by
        fin_cases i <;> fin_cases j
        · simp [arrowToFin2Functor]
        · simp [arrowToFin2Functor]
        · exact absurd (leOfHom g) (by decide)
        · simp [arrowToFin2Functor] }
  invFun η := Arrow.homMk (η.app 0) (η.app 1) (by
    simpa [arrowToFin2Functor] using (η.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))).symm)
  left_inv sq := by ext <;> rfl
  right_inv η := by apply NatTrans.ext; funext i; fin_cases i <;> rfl

/-- Morphism retracts in `Arrow C` correspond bijectively to object retracts in `Fin 2 ⥤ C`. -/
def retractArrowEquivRetractFin2Functor {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (f : X ⟶ Y) (f' : X' ⟶ Y') :
    RetractArrow f f' ≃ Retract (arrowToFin2Functor f) (arrowToFin2Functor f') where
  toFun h :=
    { i := arrowHomEquivFin2NatTrans f f' h.i
      r := arrowHomEquivFin2NatTrans f' f h.r
      retract := by
        apply NatTrans.ext; funext k; fin_cases k
        · exact congr_arg Arrow.Hom.left h.retract
        · exact congr_arg Arrow.Hom.right h.retract }
  invFun h :=
    { i := (arrowHomEquivFin2NatTrans f f').symm h.i
      r := (arrowHomEquivFin2NatTrans f' f).symm h.r
      retract := by
        ext
        · exact NatTrans.congr_app h.retract 0
        · exact NatTrans.congr_app h.retract 1 }
  left_inv h := by cases h; simp
  right_inv h := by cases h; simp

/-- A morphism $f$ is a retract of $f'$ if and only if $f$ is a retract of $f'$ as an object of the
functor category `Fin 2 ⥤ C`. -/
theorem isMorphismRetract_iff_retract_fin2Functor {C : Type u} [Category.{v} C] {X Y X' Y' : C}
    (f : X ⟶ Y) (f' : X' ⟶ Y') :
    IsMorphismRetract f f' ↔
      Nonempty (Retract (arrowToFin2Functor f) (arrowToFin2Functor f')) :=
  (retractArrowEquivRetractFin2Functor f f').nonempty_congr

/-- A collection of morphisms $T$ (`MorphismProperty C`) is *closed under retracts* if every
morphism retract of a member of $T$ belongs to $T$. -/
def IsClosedUnderRetracts {C : Type u} [Category.{v} C] (T : MorphismProperty C) : Prop :=
  ∀ ⦃X Y X' Y' : C⦄ (f : X ⟶ Y) (f' : X' ⟶ Y'), IsMorphismRetract f f' → T f' → T f

lemma isClosedUnderRetracts_def {C : Type u} [Category.{v} C] (T : MorphismProperty C) :
    IsClosedUnderRetracts T =
      ∀ ⦃X Y X' Y' : C⦄ (f : X ⟶ Y) (f' : X' ⟶ Y'), IsMorphismRetract f f' → T f' → T f := by rfl

@[simp]
lemma isClosedUnderRetracts_iff {C : Type u} [Category.{v} C] {T : MorphismProperty C} :
    IsClosedUnderRetracts T ↔
      ∀ ⦃X Y X' Y' : C⦄ (f : X ⟶ Y) (f' : X' ⟶ Y'), IsMorphismRetract f f' → T f' → T f := by rfl

/-- `IsClosedUnderRetracts T` is equivalent to `MorphismProperty.IsStableUnderRetracts T`. -/
theorem isClosedUnderRetracts_iff_isStableUnderRetracts {C : Type u} [Category.{v} C]
    (T : MorphismProperty C) :
    IsClosedUnderRetracts T ↔ T.IsStableUnderRetracts :=
  ⟨fun h ↦ ⟨fun hr hg ↦ h _ _ ⟨hr⟩ hg⟩, fun h _ _ _ _ _ _ ⟨hr⟩ hg ↦ h.of_retract hr hg⟩

/-- Endpoint inclusion $\{0\} \times X \hookrightarrow \Delta^1 \times X$ of simplicial sets. -/
noncomputable def cylinderInl₀ (X : SSet.{u}) : X ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
  SSet.ι₀ ≫ (β_ X Δ[1]).hom

/-- Endpoint inclusion $\{1\} \times X \hookrightarrow \Delta^1 \times X$ of simplicial sets. -/
noncomputable def cylinderInl₁ (X : SSet.{u}) : X ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
  SSet.ι₁ ≫ (β_ X Δ[1]).hom

private lemma cylinderInl₀_def (X : SSet.{u}) : cylinderInl₀ X = SSet.ι₀ ≫ (β_ X Δ[1]).hom := rfl

private lemma cylinderInl₁_def (X : SSet.{u}) : cylinderInl₁ X = SSet.ι₁ ≫ (β_ X Δ[1]).hom := rfl

@[simp]
lemma cylinderInl₀_snd (X : SSet.{u}) :
    cylinderInl₀ X ≫ CartesianMonoidalCategory.snd Δ[1] X = 𝟙 X := by simp [cylinderInl₀_def]

@[simp]
lemma cylinderInl₁_snd (X : SSet.{u}) :
    cylinderInl₁ X ≫ CartesianMonoidalCategory.snd Δ[1] X = 𝟙 X := by simp [cylinderInl₁_def]

/-- A *cylinder homotopy* from $f_0 : X \to Y$ to $f_1 : X \to Y$ is a morphism of simplicial sets
$h : \Delta^1 \times X \to Y$ restricting to $f_0$ on $\{0\} \times X$ and $f_1$ on
$\{1\} \times X$. -/
@[ext]
structure CylinderHomotopy {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) : Type u where
  /-- Underlying cylinder morphism $\Delta^1 \times X \to Y$. -/
  hom : (Δ[1] : SSet.{u}) ⊗ X ⟶ Y
  /-- Restriction along $\{0\} \times X$ recovers $f_0$. -/
  inl₀_comp : cylinderInl₀ X ≫ hom = f₀
  /-- Restriction along $\{1\} \times X$ recovers $f_1$. -/
  inl₁_comp : cylinderInl₁ X ≫ hom = f₁

attribute [reassoc (attr := simp)] CylinderHomotopy.inl₀_comp CylinderHomotopy.inl₁_comp

/-- Reflexive cylinder homotopy from $f : X \to Y$ to itself via projection $\Delta^1 \times X \to
X$. -/
noncomputable def CylinderHomotopy.refl {X Y : SSet.{u}} (f : X ⟶ Y) : CylinderHomotopy f f where
  hom := CartesianMonoidalCategory.snd Δ[1] X ≫ f
  inl₀_comp := by simp [← Category.assoc]
  inl₁_comp := by simp [← Category.assoc]

@[simp]
lemma CylinderHomotopy.refl_hom {X Y : SSet.{u}} (f : X ⟶ Y) :
    (CylinderHomotopy.refl f).hom = CartesianMonoidalCategory.snd Δ[1] X ≫ f := by rfl

/-- Equivalence between `CylinderHomotopy f₀ f₁` ($\Delta^1 \times X \to Y$) and Mathlib's
`SSet.Homotopy f₀ f₁` ($X \times \Delta^1 \to Y$) induced by the symmetric monoidal braiding. -/
noncomputable def cylinderHomotopyEquivSSetHomotopy {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) :
    CylinderHomotopy f₀ f₁ ≃ SSet.Homotopy f₀ f₁ where
  toFun H :=
    { h := (β_ X Δ[1]).hom ≫ H.hom
      h₀ := by simpa [cylinderInl₀_def, Category.assoc] using H.inl₀_comp
      h₁ := by simpa [cylinderInl₁_def, Category.assoc] using H.inl₁_comp
      rel := by ext n ⟨⟨_, hx⟩, _⟩; exact False.elim hx }
  invFun H :=
    { hom := (β_ Δ[1] X).hom ≫ H.h
      inl₀_comp := by
        rw [cylinderInl₀_def, Category.assoc, SymmetricCategory.symmetry_assoc, H.h₀]
      inl₁_comp := by
        rw [cylinderInl₁_def, Category.assoc, SymmetricCategory.symmetry_assoc, H.h₁] }
  left_inv _ := by ext1; simp [SymmetricCategory.symmetry_assoc]
  right_inv _ := by
    apply SSet.RelativeMorphism.Homotopy.ext; simp [SymmetricCategory.symmetry_assoc]

end RetractsAndHomotopy

section KanFibrationsAndHigherCategories

/-- A morphism of simplicial sets $f : X \to S$ is a *Kan fibration* if every horn inclusion
$\Lambda^n_i \hookrightarrow \Delta^n$ ($n > 0$, $0 \le i \le n$) has the left lifting property
with respect to $f$. -/
def IsKanFibration {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty (SSet.horn.{u} (n + 1) i).ι f

lemma isKanFibration_def {X S : SSet.{u}} (f : X ⟶ S) :
    IsKanFibration f =
      ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty (SSet.horn.{u} (n + 1) i).ι f := by rfl

@[simp]
lemma isKanFibration_iff {X S : SSet.{u}} {f : X ⟶ S} :
    IsKanFibration f ↔
      ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty (SSet.horn.{u} (n + 1) i).ι f := by rfl

/-- Characterization of `IsKanFibration f` quantified over positive $n > 0$ and $0 \le i \le n$,
with explicit simplex extension solutions. -/
theorem isKanFibration_iff_forall_pos {X S : SSet.{u}} (f : X ⟶ S) :
    IsKanFibration f ↔
      ∀ (n : ℕ), 0 < n → ∀ (i : Fin (n + 1)) (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ X)
        (σBar : Δ[n] ⟶ S), σ₀ ≫ f = (SSet.horn.{u} n i).ι ≫ σBar →
          ∃ σ : Δ[n] ⟶ X, (SSet.horn.{u} n i).ι ≫ σ = σ₀ ∧ σ ≫ f = σBar := by
  constructor
  · intro hf n hn i σ₀ σBar hcomm
    obtain _ | m := n
    · omega
    · have : HasLiftingProperty (SSet.horn.{u} (m + 1) i).ι f := hf m i
      have sq : CommSq σ₀ (SSet.horn.{u} (m + 1) i).ι f σBar := ⟨hcomm⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro hf m i
    refine ⟨fun {σ₀ σBar} sq ↦ ?_⟩
    obtain ⟨σ, h₁, h₂⟩ := hf (m + 1) (Nat.succ_pos m) i σ₀ σBar sq.w
    exact ⟨⟨σ, h₁, h₂⟩⟩

open scoped SSet.modelCategoryQuillen in
/-- `IsKanFibration f` coincides with `HomotopicalAlgebra.Fibration f` in the Quillen model
category structure on `SSet`. -/
theorem isKanFibration_iff_fibration {X S : SSet.{u}} (f : X ⟶ S) :
    IsKanFibration f ↔ HomotopicalAlgebra.Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  refine ⟨fun hf _ _ _ hg ↦ ?_, fun hf n i ↦
    hf _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)⟩
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg; exact hf n i

/-- A simplicial set $X$ is a `SSet.KanComplex` if and only if its terminal map `terminal.from X`
is a Kan fibration. -/
theorem kanComplex_iff_isKanFibration_terminalFrom (X : SSet.{u}) :
    SSet.KanComplex X ↔ IsKanFibration (Limits.terminal.from X) := by
  open scoped SSet.modelCategoryQuillen in
  rw [isKanFibration_iff_fibration]

/-- Canonical projection $X \to \Delta^0$ of a simplicial set to the terminal standard $0$-simplex.
-/
def toStdSimplexZero (X : SSet.{u}) : X ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from X

lemma toStdSimplexZero_def (X : SSet.{u}) :
    toStdSimplexZero X = SSet.stdSimplex.isTerminalObj₀.from X := by rfl

/-- A simplicial set $X$ is a `SSet.KanComplex` if and only if any projection $p : X \to \Delta^0$
is a Kan fibration. -/
theorem kanComplex_iff_isKanFibration_hom_stdSimplexZero {X : SSet.{u}} (p : X ⟶ Δ[0]) :
    SSet.KanComplex X ↔ IsKanFibration p := by
  rw [kanComplex_iff_isKanFibration_terminalFrom]
  let e : (⊤_ SSet.{u}) ≅ Δ[0] :=
    Limits.terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hp : Limits.terminal.from X ≫ e.hom = p := SSet.stdSimplex.ext₀
  subst hp
  refine forall₂_congr fun n i ↦ ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have hLift : HasLiftingProperty (SSet.horn.{u} (n + 1) i).ι
      ((Limits.terminal.from X ≫ e.hom) ≫ e.inv) := inferInstance
  simpa using hLift

/-- A simplicial set $X$ is a `SSet.KanComplex` if and only if `toStdSimplexZero X : X ⟶ Δ[0]` is
a Kan fibration. -/
theorem kanComplex_iff_isKanFibration_toStdSimplexZero (X : SSet.{u}) :
    SSet.KanComplex X ↔ IsKanFibration (toStdSimplexZero X) :=
  kanComplex_iff_isKanFibration_hom_stdSimplexZero (toStdSimplexZero X)

/-- Every isomorphism of simplicial sets is a Kan fibration. -/
theorem isKanFibration_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsKanFibration f := by
  open scoped SSet.modelCategoryQuillen in
  rw [isKanFibration_iff_fibration]; infer_instance

/-- The `MorphismProperty` of Kan fibrations in `SSet`. -/
def kanFibrationProperty : MorphismProperty SSet.{u} := fun _ _ f ↦ IsKanFibration f

lemma kanFibrationProperty_def : kanFibrationProperty.{u} = fun _ _ f ↦ IsKanFibration f := by rfl

@[simp]
lemma kanFibrationProperty_iff {X Y : SSet.{u}} {f : X ⟶ Y} :
    kanFibrationProperty f ↔ IsKanFibration f := by rfl

/-- The class of Kan fibrations is stable under morphism retracts. -/
theorem isStableUnderRetracts_kanFibrationProperty :
    kanFibrationProperty.{u}.IsStableUnderRetracts := by
  open scoped SSet.modelCategoryQuillen in
  have hEq : kanFibrationProperty.{u} = HomotopicalAlgebra.fibrations SSet.{u} := by
    ext _ _ f
    exact kanFibrationProperty_iff.trans
      ((isKanFibration_iff_fibration f).trans (HomotopicalAlgebra.fibration_iff f))
  rw [hEq]; infer_instance

/-- The class of Kan fibrations satisfies `IsClosedUnderRetracts`. -/
theorem isClosedUnderRetracts_kanFibrationProperty :
    IsClosedUnderRetracts kanFibrationProperty.{u} :=
  (isClosedUnderRetracts_iff_isStableUnderRetracts _).mpr isStableUnderRetracts_kanFibrationProperty

/-- Any morphism retract of a Kan fibration is a Kan fibration. -/
theorem IsKanFibration.of_retract {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : IsMorphismRetract f f') (hf' : IsKanFibration f') : IsKanFibration f :=
  isClosedUnderRetracts_kanFibrationProperty f f' h hf'

/-- `SSet.Quasicategory S` holds if and only if every inner horn $\sigma_0 : \Lambda^n_i \to S$
($0 < i < n$) extends to an $n$-simplex $\sigma : \Delta^n \to S$. -/
theorem quasicategory_iff_innerHornFilling (S : SSet.{u}) :
    SSet.Quasicategory S ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        ∀ (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
          ∃ σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀ := by
  refine ⟨fun _ n i h0 hn σ₀ ↦ ?_, fun h ↦ ⟨fun n i σ₀ h0 hn ↦ ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn σ₀; exact ⟨σ, hσ.symm⟩
  · obtain ⟨σ, hσ⟩ := h (n + 2) i h0 hn σ₀; exact ⟨σ, hσ.symm⟩

/-- *Property K*: for every $n > 0$ and $0 \le i \le n$, every horn $\sigma_0 : \Lambda^n_i \to S$
extends to an $n$-simplex $\sigma : \Delta^n \to S$. -/
def HasPropertyK (S : SSet.{u}) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (i : Fin (n + 1)) (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
    ∃ σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀

lemma hasPropertyK_def (S : SSet.{u}) :
    HasPropertyK S =
      ∀ (n : ℕ), 0 < n → ∀ (i : Fin (n + 1)) (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
        ∃ σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀ := by rfl

@[simp]
lemma hasPropertyK_iff {S : SSet.{u}} :
    HasPropertyK S ↔
      ∀ (n : ℕ), 0 < n → ∀ (i : Fin (n + 1)) (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
        ∃ σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀ := by rfl

/-- `HasPropertyK S` holds if and only if `S` is a Kan complex (`SSet.KanComplex S`). -/
theorem hasPropertyK_iff_kanComplex (S : SSet.{u}) : HasPropertyK S ↔ SSet.KanComplex S := by
  rw [kanComplex_iff_isKanFibration_toStdSimplexZero, isKanFibration_iff_forall_pos]
  refine ⟨fun h n hn i σ₀ _ _ ↦ ?_, fun h n hn i σ₀ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := h n hn i σ₀; exact ⟨σ, hσ, SSet.stdSimplex.ext₀⟩
  · obtain ⟨σ, hσ, _⟩ := h n hn i σ₀ (toStdSimplexZero Δ[n]) SSet.stdSimplex.ext₀; exact ⟨σ, hσ⟩

/-- Every simplicial set satisfying `HasPropertyK` is a quasicategory. -/
theorem HasPropertyK.quasicategory {S : SSet.{u}} (hS : HasPropertyK S) :
    SSet.Quasicategory S := by
  have : SSet.KanComplex S := (hasPropertyK_iff_kanComplex S).mp hS
  infer_instance

/-- *Property C*: for every $n$ and every inner index $0 < i < n$, every inner horn
$\sigma_0 : \Lambda^n_i \to S$ admits a *unique* extension $\sigma : \Delta^n \to S$. -/
def HasPropertyC (S : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
    ∀ (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
      ∃! σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀

lemma hasPropertyC_def (S : SSet.{u}) :
    HasPropertyC S =
      ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        ∀ (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
          ∃! σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀ := by rfl

@[simp]
lemma hasPropertyC_iff {S : SSet.{u}} :
    HasPropertyC S ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        ∀ (σ₀ : (SSet.horn.{u} n i : SSet.{u}) ⟶ S),
          ∃! σ : Δ[n] ⟶ S, (SSet.horn.{u} n i).ι ≫ σ = σ₀ := by rfl

/-- Every simplicial set satisfying `HasPropertyC` is a quasicategory. -/
theorem HasPropertyC.quasicategory {S : SSet.{u}} (hS : HasPropertyC S) :
    SSet.Quasicategory S :=
  (quasicategory_iff_innerHornFilling S).mpr fun n i h0 hn σ₀ ↦ (hS n i h0 hn σ₀).exists

/-- Every strict Segal simplicial set satisfies `HasPropertyC` (unique inner horn extensions). -/
theorem hasPropertyC_of_isStrictSegal (S : SSet.{u}) [SSet.IsStrictSegal S] :
    HasPropertyC S := by
  let sx : SSet.StrictSegal S := SSet.StrictSegal.ofIsStrictSegal S
  intro n i h0 hn σ₀
  match n with
  | 0 | 1 => lia
  | m + 2 =>
    obtain ⟨σ, hσ⟩ := sx.quasicategory.hornFilling h0 hn σ₀
    refine ⟨σ, hσ.symm, fun τ hτ ↦ SSet.yonedaEquiv.injective (sx.spineInjective ?_)⟩
    ext k
    dsimp only [SSet.StrictSegal.spineEquiv, Equiv.coe_fn_mk, SSet.spine_arrow]
    have hspine (φ : Δ[m + 2] ⟶ S) :
        S.map (SimplexCategory.mkOfSucc k).op (SSet.yonedaEquiv φ) =
          ((SSet.horn.{u} (m + 2) i).ι ≫ φ).app (op ⦋1⦌)
            ((SSet.horn.spineId.{u} i h0 hn).arrow k) := by
      change S.map (SimplexCategory.mkOfSucc k).op
          (φ.app (op ⦋m + 2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))) = _
      rw [← types_comp_apply (φ.app _) (S.map _), ← φ.naturality]; rfl
    rw [hspine τ, hspine σ, hτ, hσ.symm]

/-- For every category $C$, its nerve `CategoryTheory.nerve C` satisfies `HasPropertyC` (unique
inner horn extensions) and is therefore a quasicategory. -/
theorem hasPropertyC_nerve (C : Type u) [Category.{v} C] :
    HasPropertyC (CategoryTheory.nerve C) :=
  hasPropertyC_of_isStrictSegal (CategoryTheory.nerve C)

end KanFibrationsAndHigherCategories

section ImsetsAndMarkovEquivalence

/-- Combinatorial *imset* over a variable type $V$ (`Finset V → ℤ`). -/
abbrev Imset (V : Type*) : Type _ := Finset V → ℤ

/-- Rational-valued *structural imset* over a variable type $V$ (`Finset V → ℚ`). -/
abbrev StructuralImset (V : Type*) : Type _ := Finset V → ℚ

/-- Dirac characteristic imset $\delta_A$ taking value $1$ on $A$ and $0$ on all other subsets. -/
def imsetDelta {V : Type*} [DecidableEq V] (A : Finset V) : Imset V :=
  fun B ↦ if B = A then 1 else 0

lemma imsetDelta_def {V : Type*} [DecidableEq V] (A : Finset V) :
    imsetDelta A = fun B ↦ if B = A then 1 else 0 := by rfl

@[simp]
lemma imsetDelta_apply {V : Type*} [DecidableEq V] (A B : Finset V) :
    imsetDelta A B = if B = A then 1 else 0 := by rfl

lemma imsetDelta_self {V : Type*} [DecidableEq V] (A : Finset V) : imsetDelta A A = 1 := by simp

lemma imsetDelta_of_ne {V : Type*} [DecidableEq V] {A B : Finset V} (h : B ≠ A) :
    imsetDelta A B = 0 := by simp [h]

/-- Canonical embedding of combinatorial imsets (`Finset V → ℤ`) into structural imsets
(`Finset V → ℚ`). -/
def Imset.toStructuralImset {V : Type*} (u : Imset V) : StructuralImset V := fun A ↦ (u A : ℚ)

lemma Imset.toStructuralImset_def {V : Type*} (u : Imset V) :
    u.toStructuralImset = fun A ↦ (u A : ℚ) := by rfl

@[simp]
lemma Imset.toStructuralImset_apply {V : Type*} (u : Imset V) (A : Finset V) :
    u.toStructuralImset A = (u A : ℚ) := by rfl

theorem Imset.toStructuralImset_injective (V : Type*) :
    Function.Injective (Imset.toStructuralImset (V := V)) :=
  fun _ _ huv ↦ funext fun A ↦ Int.cast_injective (congr_fun huv A)

/-- Every combinatorial imset $u$ over a finite variable set $V$ expands as
$u = \sum_{A \subseteq V} u(A)\,\delta_A$. -/
theorem imset_eq_sum_smul_imsetDelta {V : Type*} [Fintype V] [DecidableEq V] (u : Imset V) :
    u = ∑ A : Finset V, u A • imsetDelta A := by ext B; simp [Finset.sum_apply]

/-- Uniqueness of the integer coefficients in $u = \sum_{A \subseteq V} c_A\,\delta_A$. -/
theorem imset_sum_smul_imsetDelta_unique {V : Type*} [Fintype V] [DecidableEq V]
    {u : Imset V} {c : Finset V → ℤ} (hc : u = ∑ A : Finset V, c A • imsetDelta A) (B : Finset V) :
    c B = u B := by simpa [Finset.sum_apply] using (congr_fun hc B).symm

/-- Studený's *elementary imset* $u_{\langle a, b \mid A \rangle} = \delta_{\{a, b\} \cup A} +
\delta_A - \delta_{\{a\} \cup A} - \delta_{\{b\} \cup A}$. -/
def elementaryImset {V : Type*} [DecidableEq V] (a b : V) (A : Finset V) : Imset V :=
  imsetDelta ({a, b} ∪ A) + imsetDelta A - imsetDelta ({a} ∪ A) - imsetDelta ({b} ∪ A)

lemma elementaryImset_def {V : Type*} [DecidableEq V] (a b : V) (A : Finset V) :
    elementaryImset a b A =
      imsetDelta ({a, b} ∪ A) + imsetDelta A -
        imsetDelta ({a} ∪ A) - imsetDelta ({b} ∪ A) := by
  rfl

@[simp]
lemma elementaryImset_apply {V : Type*} [DecidableEq V] (a b : V) (A B : Finset V) :
    elementaryImset a b A B =
      imsetDelta ({a, b} ∪ A) B + imsetDelta A B -
        imsetDelta ({a} ∪ A) B - imsetDelta ({b} ∪ A) B := by rfl

/-- Symmetry of elementary imsets in the two singleton variables $a$ and $b$. -/
theorem elementaryImset_comm {V : Type*} [DecidableEq V] (a b : V) (A : Finset V) :
    elementaryImset a b A = elementaryImset b a A := by
  ext B; simp only [elementaryImset_apply, Finset.pair_comm a b]; ring

/-- Finite parent set $\mathbf{Pa}_i = \{u \in V \mid D.\mathrm{Adj}\ u\ i\}$ of a vertex $i$ in a
finite directed graph `D : Digraph V`. -/
noncomputable def parentFinset {V : Type*} [Fintype V] (D : Digraph V) (i : V) : Finset V :=
  @Finset.filter V (fun u ↦ D.Adj u i) (fun u ↦ Classical.propDecidable (D.Adj u i)) Finset.univ

@[simp]
lemma mem_parentFinset_iff {V : Type*} [Fintype V] {D : Digraph V} {i u : V} :
    u ∈ parentFinset D i ↔ D.Adj u i := by simp [parentFinset]

@[simp]
lemma coe_parentFinset {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    (parentFinset D i : Set V) = D.inNeighborSet i := by ext u; simp [Digraph.inNeighborSet_def]

@[simp]
lemma parentFinset_bot {V : Type*} [Fintype V] (i : V) :
    parentFinset (⊥ : Digraph V) i = ∅ := by
  ext u; simp

/-- Studený's *standard imset* of a directed graph $D$ over a finite variable set $V$:
$u_D = \delta_V - \delta_\emptyset + \sum_{i \in V} (\delta_{\mathbf{Pa}_i} -
\delta_{\{i\} \cup \mathbf{Pa}_i})$. -/
noncomputable def standardImset {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) : Imset V :=
  imsetDelta Finset.univ - imsetDelta ∅ +
    ∑ i : V, (imsetDelta (parentFinset D i) - imsetDelta (insert i (parentFinset D i)))

lemma standardImset_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    standardImset D =
      imsetDelta Finset.univ - imsetDelta ∅ +
        ∑ i : V,
          (imsetDelta (parentFinset D i) - imsetDelta (insert i (parentFinset D i))) := by
  rfl

@[simp]
lemma standardImset_apply {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (B : Finset V) :
    standardImset D B =
      imsetDelta Finset.univ B - imsetDelta ∅ B +
        ∑ i : V,
          (imsetDelta (parentFinset D i) B - imsetDelta (insert i (parentFinset D i)) B) := by
  simp [standardImset_def, Finset.sum_apply]

/-- Forward serial three-variable DAG $0 \to 1 \to 2$ ($A \to B \to C$). -/
def serialDigraph3 : Digraph (Fin 3) where Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Reverse serial three-variable DAG $2 \to 1 \to 0$ ($A \leftarrow B \leftarrow C$). -/
def reverseSerialDigraph3 : Digraph (Fin 3) where Adj u v := (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Diverger (fork) three-variable DAG $0 \leftarrow 1 \to 2$ ($A \leftarrow B \to C$). -/
def divergerDigraph3 : Digraph (Fin 3) where Adj u v := u = 1 ∧ (v = 0 ∨ v = 2)

/-- Collider three-variable DAG $0 \to 2 \leftarrow 1$ ($A \to C \leftarrow B$), coinciding with
`Digraph.colliderDigraph`. -/
abbrev colliderDigraph3 : Digraph (Fin 3) := Digraph.colliderDigraph

/-- Complete transitive three-variable DAG $0 \to 1, 0 \to 2, 1 \to 2$, representing the top
undirected triangle essential graph over three variables. -/
def completeDigraph3 : Digraph (Fin 3) where Adj u v := u < v

private lemma standardImset_fin3_eq {D : Digraph (Fin 3)} {p₀ p₁ p₂ : Finset (Fin 3)}
    (h₀ : ∀ u : Fin 3, D.Adj u 0 ↔ u ∈ p₀) (h₁ : ∀ u : Fin 3, D.Adj u 1 ↔ u ∈ p₁)
    (h₂ : ∀ u : Fin 3, D.Adj u 2 ↔ u ∈ p₂) :
    standardImset D =
      imsetDelta {0, 1, 2} - imsetDelta ∅ + (imsetDelta p₀ - imsetDelta (insert 0 p₀)) +
        (imsetDelta p₁ - imsetDelta (insert 1 p₁)) +
        (imsetDelta p₂ - imsetDelta (insert 2 p₂)) := by
  have hp₀ : parentFinset D 0 = p₀ := by ext u; simpa using h₀ u
  have hp₁ : parentFinset D 1 = p₁ := by ext u; simpa using h₁ u
  have hp₂ : parentFinset D 2 = p₂ := by ext u; simpa using h₂ u
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  ext B; rw [standardImset_apply, Fin.sum_univ_three, hp₀, hp₁, hp₂, huniv]
  simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Standard imset of the serial chain $0 \to 1 \to 2$:
$\delta_{\{0, 1, 2\}} - \delta_{\{0, 1\}} - \delta_{\{1, 2\}} + \delta_{\{1\}}$. -/
theorem standardImset_serialDigraph3 :
    standardImset serialDigraph3 =
      imsetDelta {0, 1, 2} - imsetDelta {0, 1} - imsetDelta {1, 2} + imsetDelta {1} := by
  rw [standardImset_fin3_eq (p₀ := ∅) (p₁ := {0}) (p₂ := {1})
    (fun u ↦ by fin_cases u <;> simp [serialDigraph3])
    (fun u ↦ by fin_cases u <;> simp [serialDigraph3])
    (fun u ↦ by fin_cases u <;> simp [serialDigraph3])]
  have hi₀ : (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} := by decide
  have hi₁ : (insert (1 : Fin 3) {0} : Finset (Fin 3)) = {0, 1} := by decide
  have hi₂ : (insert (2 : Fin 3) {1} : Finset (Fin 3)) = {1, 2} := by decide
  ext B; rw [hi₀, hi₁, hi₂]; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- The standard imset of $0 \to 1 \to 2$ equals the elementary imset $u_{\langle 0, 2 \mid \{1\}
\rangle}$. -/
theorem standardImset_serialDigraph3_eq_elementaryImset :
    standardImset serialDigraph3 = elementaryImset 0 2 {1} := by
  rw [standardImset_serialDigraph3]
  have h012 : ({0, 2} ∪ {1} : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h01 : ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} := by decide
  have h12 : ({2} ∪ {1} : Finset (Fin 3)) = {1, 2} := by decide
  ext B; simp only [elementaryImset_apply, h012, h01, h12, Pi.add_apply, Pi.sub_apply]; ring

/-- Markov-equivalent coincidence: $0 \to 1 \to 2$ and $2 \to 1 \to 0$ have identical standard
imsets. -/
theorem standardImset_serialDigraph3_eq_reverseSerialDigraph3 :
    standardImset serialDigraph3 = standardImset reverseSerialDigraph3 := by
  rw [standardImset_serialDigraph3, standardImset_fin3_eq (p₀ := {1}) (p₁ := {2}) (p₂ := ∅)
    (fun u ↦ by fin_cases u <;> simp [reverseSerialDigraph3])
    (fun u ↦ by fin_cases u <;> simp [reverseSerialDigraph3])
    (fun u ↦ by fin_cases u <;> simp [reverseSerialDigraph3])]
  have hi₀ : (insert (0 : Fin 3) {1} : Finset (Fin 3)) = {0, 1} := by decide
  have hi₁ : (insert (1 : Fin 3) {2} : Finset (Fin 3)) = {1, 2} := by decide
  have hi₂ : (insert (2 : Fin 3) ∅ : Finset (Fin 3)) = {2} := by decide
  ext B; rw [hi₀, hi₁, hi₂]; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Markov-equivalent coincidence: $0 \to 1 \to 2$ and the fork $0 \leftarrow 1 \to 2$ have
identical standard imsets. -/
theorem standardImset_serialDigraph3_eq_divergerDigraph3 :
    standardImset serialDigraph3 = standardImset divergerDigraph3 := by
  rw [standardImset_serialDigraph3, standardImset_fin3_eq (p₀ := {1}) (p₁ := ∅) (p₂ := {1})
    (fun u ↦ by fin_cases u <;> simp [divergerDigraph3])
    (fun u ↦ by fin_cases u <;> simp [divergerDigraph3])
    (fun u ↦ by fin_cases u <;> simp [divergerDigraph3])]
  have hi₀ : (insert (0 : Fin 3) {1} : Finset (Fin 3)) = {0, 1} := by decide
  have hi₁ : (insert (1 : Fin 3) ∅ : Finset (Fin 3)) = {1} := by decide
  have hi₂ : (insert (2 : Fin 3) {1} : Finset (Fin 3)) = {1, 2} := by decide
  ext B; rw [hi₀, hi₁, hi₂]; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Standard imset of the collider $0 \to 2 \leftarrow 1$:
$\delta_\emptyset - \delta_{\{0\}} - \delta_{\{1\}} + \delta_{\{0, 1\}}$. -/
theorem standardImset_colliderDigraph3 :
    standardImset colliderDigraph3 =
      imsetDelta ∅ - imsetDelta {0} - imsetDelta {1} + imsetDelta {0, 1} := by
  rw [standardImset_fin3_eq (p₀ := ∅) (p₁ := ∅) (p₂ := {0, 1})
    (fun u ↦ by rw [Digraph.colliderDigraph_adj]; fin_cases u <;> decide)
    (fun u ↦ by rw [Digraph.colliderDigraph_adj]; fin_cases u <;> decide)
    (fun u ↦ by rw [Digraph.colliderDigraph_adj]; fin_cases u <;> decide)]
  have hi₀ : (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} := by decide
  have hi₁ : (insert (1 : Fin 3) ∅ : Finset (Fin 3)) = {1} := by decide
  have hi₂ : (insert (2 : Fin 3) {0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
  ext B; rw [hi₀, hi₁, hi₂]; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- The standard imset of the collider $0 \to 2 \leftarrow 1$ equals the marginal elementary imset
$u_{\langle 0, 1 \mid \emptyset \rangle}$. -/
theorem standardImset_colliderDigraph3_eq_elementaryImset :
    standardImset colliderDigraph3 = elementaryImset 0 1 ∅ := by
  rw [standardImset_colliderDigraph3]
  ext B; simp only [elementaryImset_apply, Finset.union_empty, Pi.add_apply, Pi.sub_apply]; ring

/-- The collider $0 \to 2 \leftarrow 1$ has a strictly different standard imset from the serial
chain $0 \to 1 \to 2$ (witnessed at $\emptyset$, where the collider gives $1$ vs. $0$). -/
theorem standardImset_colliderDigraph3_ne_serialDigraph3 :
    standardImset colliderDigraph3 ≠ standardImset serialDigraph3 := by
  intro h; have hEval := congr_fun h ∅
  rw [standardImset_colliderDigraph3, standardImset_serialDigraph3] at hEval
  revert hEval; decide

/-- The complete transitive three-variable DAG $0 \to 1, 0 \to 2, 1 \to 2$ (top model of the
three-variable essential-graph poset) has vanishing standard imset $u = 0$. -/
theorem standardImset_completeDigraph3 : standardImset completeDigraph3 = 0 := by
  rw [standardImset_fin3_eq (p₀ := ∅) (p₁ := {0}) (p₂ := {0, 1})
    (fun u ↦ by fin_cases u <;> simp [completeDigraph3])
    (fun u ↦ by fin_cases u <;> simp [completeDigraph3])
    (fun u ↦ by fin_cases u <;> simp [completeDigraph3])]
  have hi₀ : (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} := by decide
  have hi₁ : (insert (1 : Fin 3) {0} : Finset (Fin 3)) = {0, 1} := by decide
  have hi₂ : (insert (2 : Fin 3) {0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
  ext B; rw [hi₀, hi₁, hi₂]; simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply]; ring

/-- Closed-form standard imset of the edgeless directed graph `(⊥ : Digraph V)` over any finite
variable set $V$: $\delta_V + (|V| - 1)\delta_\emptyset - \sum_{i \in V} \delta_{\{i\}}$. -/
theorem standardImset_bot {V : Type*} [Fintype V] [DecidableEq V] :
    standardImset (⊥ : Digraph V) =
      imsetDelta Finset.univ + ((Fintype.card V : ℤ) - 1) • imsetDelta ∅ -
        ∑ i : V, imsetDelta {i} := by
  ext B
  simp only [standardImset_apply, parentFinset_bot, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  have hsing : ∀ x : V, (insert x ∅ : Finset V) = {x} := fun _ ↦ rfl
  simp only [hsing, zsmul_eq_mul, Int.cast_id]; ring

/-- Standard imset of the edgeless three-variable DAG `(⊥ : Digraph (Fin 3))` (bottom model of the
three-variable essential-graph poset): $\delta_{\{0,1,2\}} - \delta_{\{0\}} - \delta_{\{1\}} -
\delta_{\{2\}} + 2\delta_\emptyset$. -/
theorem standardImset_bot_fin3 :
    standardImset (⊥ : Digraph (Fin 3)) =
      imsetDelta {0, 1, 2} - imsetDelta {0} - imsetDelta {1} - imsetDelta {2} +
        (2 : ℤ) • imsetDelta ∅ := by
  rw [standardImset_bot, Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  ext B; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Fin.sum_univ_three]
  rw [huniv]; simp only [zsmul_eq_mul]; ring

end ImsetsAndMarkovEquivalence

section NerveFullFaithfulnessAndCDU

/-- A functor $F : C \to D$ is faithful (`Functor.Faithful F`) if and only if $f \mapsto F(f)$ is
injective on every hom-type $X \to Y$. -/
theorem functor_faithful_iff_forall_map_injective {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.Faithful ↔ ∀ (X Y : C), Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  ⟨fun h _ _ ↦ h.map_injective, fun h ↦ ⟨fun {X Y} ↦ h X Y⟩⟩

/-- A functor $F : C \to D$ is full (`Functor.Full F`) if and only if $f \mapsto F(f)$ is
surjective on every hom-type $X \to Y$. -/
theorem functor_full_iff_forall_map_surjective {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.Full ↔ ∀ (X Y : C), Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  ⟨fun h _ _ ↦ h.map_surjective, fun h ↦ ⟨fun {X Y} ↦ h X Y⟩⟩

/-- A functor $F : C \to D$ is fully faithful (`Nonempty F.FullyFaithful`) if and only if
$f \mapsto F(f)$ is bijective on every hom-type $X \to Y$. -/
theorem functor_fullyFaithful_iff_forall_map_bijective {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    Nonempty F.FullyFaithful ↔
      ∀ (X Y : C), Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  Functor.FullyFaithful.nonempty_iff_map_bijective F

/-- `Nonempty F.FullyFaithful` holds if and only if `F` is both `Full` and `Faithful`. -/
theorem functor_fullyFaithful_iff_full_and_faithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    Nonempty F.FullyFaithful ↔ F.Full ∧ F.Faithful :=
  ⟨fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩, fun ⟨_, _⟩ ↦ ⟨Functor.FullyFaithful.ofFullyFaithful F⟩⟩

/-- Degree-$n$ simplices of `CategoryTheory.nerve C` are sequences of $n$ composable morphisms
(`ComposableArrows C n`). -/
lemma nerve_simplex_eq_composableArrows (C : Type u) [Category.{v} C] (n : ℕ) :
    (CategoryTheory.nerve C) _⦋n⦌ = ComposableArrows C n := by rfl

private lemma isStrictSegal_hom_ext {X Y : SSet.{u}} [SSet.IsStrictSegal Y] {f g : X ⟶ Y}
    (h₁ : ∀ x : X _⦋1⦌, f.app (op ⦋1⦌) x = g.app (op ⦋1⦌) x) : f = g := by
  ext m x
  induction m using Opposite.rec with | op m
  induction m using SimplexCategory.rec with | _ n
  have htr : (SSet.truncation (n + 1)).map f = (SSet.truncation (n + 1)).map g :=
    SSet.Truncated.IsStrictSegal.hom_ext fun y ↦ h₁ y
  exact congr_fun (congr_arg (fun η ↦ η.app (op ⟨⦋n⦌, by simp⟩)) htr) x

/-- Functor $C \to C'$ reconstructed from a simplicial morphism between categorical nerves
`CategoryTheory.nerve C ⟶ CategoryTheory.nerve C'`. -/
def functorOfNerveHom {C C' : Type u} [Category.{v} C] [Category.{v} C']
    (φ : CategoryTheory.nerve C ⟶ CategoryTheory.nerve C') : C ⥤ C' where
  obj x := nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm x))
  map f := nerve.homEquiv ((nerve.edgeMk f).map φ)
  map_id x := by
    have hid : (nerve.edgeMk (𝟙 x)).map φ = SSet.Edge.id _ := by
      rw [nerve.edgeMk_id]; exact SSet.Edge.map_id _ φ
    exact (congr_arg nerve.homEquiv hid).trans (nerve.homEquiv_id _)
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (nerve.homEquiv_comp (h.map φ)).symm

/-- Bijection $\theta : (C \Rightarrow C') \simeq (\mathrm{nerve}(C) \to \mathrm{nerve}(C'))$
exhibiting full faithfulness of the nerve construction across arbitrary object and morphism
universes. -/
def nerveHomEquiv (C C' : Type u) [Category.{v} C] [Category.{v} C'] :
    (C ⥤ C') ≃ (CategoryTheory.nerve C ⟶ CategoryTheory.nerve C') where
  toFun := CategoryTheory.nerveMap
  invFun := functorOfNerveHom
  left_inv F :=
    CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (fun _ _ f ↦
      (nerve.homEquiv_edgeMk_map_nerveMap f F).trans
        ((Category.comp_id (F.map f)).symm.trans (Category.id_comp (F.map f ≫ 𝟙 _)).symm))
  right_inv φ := by
    refine isStrictSegal_hom_ext fun s ↦ ?_
    obtain ⟨_, _, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    dsimp [functorOfNerveHom]
    exact (nerveMap_app_mk₁ (functorOfNerveHom φ) f).trans
      ((nerve.mk₁_homEquiv_apply ((nerve.edgeMk f).map φ)).trans (ComposableArrows.mk₁_hom _))

@[simp]
lemma nerveHomEquiv_apply (C C' : Type u) [Category.{v} C] [Category.{v} C'] (F : C ⥤ C') :
    nerveHomEquiv C C' F = CategoryTheory.nerveMap F := by rfl

lemma nerveHomEquiv_id (C : Type u) [Category.{v} C] :
    nerveHomEquiv C C (𝟭 C) = 𝟙 (CategoryTheory.nerve C) := by
  rw [nerveHomEquiv_apply]; exact CategoryTheory.nerveFunctor.map_id (Cat.of C)

lemma nerveHomEquiv_comp {C C' C'' : Type u} [Category.{v} C] [Category.{v} C'] [Category.{v} C'']
    (F : C ⥤ C') (G : C' ⥤ C'') :
    nerveHomEquiv C C'' (F ⋙ G) = nerveHomEquiv C C' F ≫ nerveHomEquiv C' C'' G := by
  simp only [nerveHomEquiv_apply]; exact CategoryTheory.nerveFunctor.map_comp F.toCatHom G.toCatHom

/-- Universe-polymorphic `Functor.FullyFaithful` witness for `CategoryTheory.nerveFunctor :
Cat.{v, u} ⥤ SSet.{max u v}` (recovering `CategoryTheory.nerveFunctor.fullyfaithful` when `v = u`).
-/
def nerveFunctorFullyFaithful : CategoryTheory.nerveFunctor.{v, u}.FullyFaithful where
  preimage φ := (functorOfNerveHom φ).toCatHom
  map_preimage {C D} φ := (nerveHomEquiv C D).right_inv φ
  preimage_map {C D} F := Cat.ext ((nerveHomEquiv C D).left_inv F.toFunctor)

theorem nerveFunctor_faithful : CategoryTheory.nerveFunctor.{v, u}.Faithful :=
  nerveFunctorFullyFaithful.faithful

theorem nerveFunctor_full : CategoryTheory.nerveFunctor.{v, u}.Full :=
  nerveFunctorFullyFaithful.full

/-- On small categories (`Cat.{u, u}`), `nerveFunctorFullyFaithful` coincides with Mathlib's
`CategoryTheory.nerveFunctor.fullyfaithful`. -/
lemma nerveFunctorFullyFaithful_eq_mathlib :
    nerveFunctorFullyFaithful.{u, u} = CategoryTheory.nerveFunctor.fullyfaithful :=
  Subsingleton.elim _ _

/-- Bijection $\theta : \mathbf{Cat}(C, C') \simeq \mathbf{Set}_\Delta(N_\bullet C, N_\bullet C')$
on `Cat.{v, u}`. -/
def catNerveHomEquiv (C C' : Cat.{v, u}) :
    (C ⟶ C') ≃ (CategoryTheory.nerveFunctor.obj C ⟶ CategoryTheory.nerveFunctor.obj C') :=
  nerveFunctorFullyFaithful.homEquiv

private lemma copy_comp_discardProjections {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory C] (X Y : C) :
    Δ[X ⊗ Y] ≫ (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ ((ε[X] ▷ Y) ≫ (λ_ Y).hom)) = 𝟙 (X ⊗ Y) := by
  have hbraid : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [← cancel_mono (λ_ (𝟙_ C)).hom]
    simp only [braiding_tensorUnit_right, unitors_equal, Category.assoc, Category.id_comp]
    rw [unitors_inv_equal, Iso.hom_inv_id_assoc]
  have hunit : tensorμ X (𝟙_ C) (𝟙_ C) Y = 𝟙 ((X ⊗ 𝟙_ C) ⊗ (𝟙_ C ⊗ Y)) := by simp [tensorμ, hbraid]
  calc
    Δ[X ⊗ Y] ≫ (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ ((ε[X] ▷ Y) ≫ (λ_ Y).hom))
      = (Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y ≫
          (((𝟙 X ⊗ₘ ε[Y]) ⊗ₘ (ε[X] ⊗ₘ 𝟙 Y)) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom)) := by
        rw [Comon.tensorObj_comul X Y, Category.assoc, tensorHom_comp_tensorHom,
          id_tensorHom, tensorHom_id]
    _ = (Δ[X] ⊗ₘ Δ[Y]) ≫ ((𝟙 X ⊗ₘ ε[X]) ⊗ₘ (ε[Y] ⊗ₘ 𝟙 Y)) ≫
          (tensorμ X (𝟙_ C) (𝟙_ C) Y ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom)) := by
        rw [← Category.assoc (tensorμ X X Y Y), ← tensorμ_natural, Category.assoc]
    _ = ((Δ[X] ≫ (X ◁ ε[X])) ⊗ₘ (Δ[Y] ≫ (ε[Y] ▷ Y))) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) := by
        rw [hunit, Category.id_comp, ← Category.assoc, tensorHom_comp_tensorHom,
          id_tensorHom, tensorHom_id]
    _ = 𝟙 (X ⊗ Y) := by simp

private lemma cduFunctor_oplax_η_eq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    (F : C ⥤ D) [F.Braided] [IsCDUFunctor F] :
    Functor.OplaxMonoidal.η F = ε[F.obj (𝟙_ C)] := by
  have h1 : ε[F.obj (𝟙_ C)] ≫ Functor.LaxMonoidal.ε F = 𝟙 (F.obj (𝟙_ C)) := by
    have hd := (IsCDUFunctor.map_discard (F := F) (𝟙_ C)).symm
    erw [CopyDiscardCategory.discard_unit, F.map_id] at hd; exact hd
  calc
    Functor.OplaxMonoidal.η F
      = (ε[F.obj (𝟙_ C)] ≫ Functor.LaxMonoidal.ε F) ≫ Functor.OplaxMonoidal.η F := by
          rw [h1, Category.id_comp]
    _ = ε[F.obj (𝟙_ C)] := by simp

private lemma cduFunctor_oplax_δ_eq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    (F : C ⥤ D) [F.Braided] [IsCDUFunctor F] (X Y : C) :
    Functor.OplaxMonoidal.δ F X Y =
      Δ[F.obj (X ⊗ Y)] ≫
        (F.map ((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ F.map ((ε[X] ▷ Y) ≫ (λ_ Y).hom)) := by
  let p₁ : X ⊗ Y ⟶ X := (X ◁ ε[Y]) ≫ (ρ_ X).hom
  let p₂ : X ⊗ Y ⟶ Y := (ε[X] ▷ Y) ≫ (λ_ Y).hom
  have hcomul : @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) = Δ[X ⊗ Y] :=
    (CopyDiscardCategory.copy_tensor X Y).trans (Comon.tensorObj_comul X Y).symm
  have hcopy : Δ[F.obj (X ⊗ Y)] ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) (X ⊗ Y) = F.map Δ[X ⊗ Y] := by
    rw [← hcomul]; exact (IsCDUFunctor.map_copy (F := F) (X ⊗ Y)).symm
  have hid : (Δ[F.obj (X ⊗ Y)] ≫ (F.map p₁ ⊗ₘ F.map p₂)) ≫ Functor.LaxMonoidal.μ F X Y =
      𝟙 (F.obj (X ⊗ Y)) := by
    calc
      (Δ[F.obj (X ⊗ Y)] ≫ (F.map p₁ ⊗ₘ F.map p₂)) ≫ Functor.LaxMonoidal.μ F X Y
        = Δ[F.obj (X ⊗ Y)] ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) (X ⊗ Y) ≫ F.map (p₁ ⊗ₘ p₂) := by
            rw [Category.assoc, Functor.LaxMonoidal.μ_natural]
      _ = F.map Δ[X ⊗ Y] ≫ F.map (p₁ ⊗ₘ p₂) := by rw [← Category.assoc, hcopy]
      _ = F.map (Δ[X ⊗ Y] ≫ (p₁ ⊗ₘ p₂)) := (F.map_comp _ _).symm
      _ = 𝟙 (F.obj (X ⊗ Y)) := by rw [copy_comp_discardProjections, F.map_id]
  calc
    Functor.OplaxMonoidal.δ F X Y
      = ((Δ[F.obj (X ⊗ Y)] ≫ (F.map p₁ ⊗ₘ F.map p₂)) ≫ Functor.LaxMonoidal.μ F X Y) ≫
          Functor.OplaxMonoidal.δ F X Y := by rw [hid, Category.id_comp]
    _ = Δ[F.obj (X ⊗ Y)] ≫ (F.map p₁ ⊗ₘ F.map p₂) := by
          rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- In any `CDUCategory`, the braided monoidal coherence morphisms of a `CDUFunctor` are uniquely
determined by its underlying functor `toFunctor` (via discard and marginal-projection recovery of
the oplax structure). -/
theorem cduFunctor_toFunctor_injective
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D] :
    Function.Injective (CDUFunctor.toFunctor (C := C) (D := D)) := by
  intro F₁ F₂ hFG
  cases F₁ with | @mk F b₁ c₁ =>
  cases F₂ with | @mk G b₂ c₂ =>
  dsimp at hFG; subst hFG
  have hb : b₁ = b₂ := by
    apply Functor.Braided.toMonoidal_injective
    apply Functor.Monoidal.toOplaxMonoidal_injective
    ext1
    · exact (@cduFunctor_oplax_η_eq _ _ _ _ _ _ _ _ F b₁ c₁).trans
        (@cduFunctor_oplax_η_eq _ _ _ _ _ _ _ _ F b₂ c₂).symm
    · ext X Y
      exact (@cduFunctor_oplax_δ_eq _ _ _ _ _ _ _ _ F b₁ c₁ X Y).trans
        (@cduFunctor_oplax_δ_eq _ _ _ _ _ _ _ _ F b₂ c₂ X Y).symm
  subst hb; cases Subsingleton.elim c₁ c₂; rfl

/-- Mapping a bundled `CDUFunctor C C'` to its induced simplicial map on nerves is injective. -/
theorem cduFunctor_nerveMap_injective (C C' : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CDUCategory C] [Category.{v} C'] [MonoidalCategory.{v} C'] [CDUCategory C'] :
    Function.Injective
      (fun F : CDUFunctor C C' ↦ CategoryTheory.nerveFunctor.map F.toFunctor.toCatHom) := by
  intro F G hFG
  have hCat : F.toFunctor.toCatHom = G.toFunctor.toCatHom :=
    nerveFunctorFullyFaithful.map_injective hFG
  exact cduFunctor_toFunctor_injective (congr_arg Cat.Hom.toFunctor hCat)

/-- Distinct CDU functors `F ≠ G : CDUFunctor C C'` induce distinct simplicial maps on categorical
nerves. -/
theorem cduFunctor_nerveFunctor_map_ne_of_ne {C C' : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [CDUCategory C] [Category.{v} C'] [MonoidalCategory.{v} C']
    [CDUCategory C'] {F G : CDUFunctor C C'} (hFG : F ≠ G) :
    CategoryTheory.nerveFunctor.map F.toFunctor.toCatHom ≠
      CategoryTheory.nerveFunctor.map G.toFunctor.toCatHom :=
  fun h ↦ hFG (cduFunctor_nerveMap_injective C C' h)

/-- Bundled injective embedding of `CDUFunctor C C'` into simplicial nerve morphisms
`CategoryTheory.nerve C ⟶ CategoryTheory.nerve C'` induced by the fully faithful nerve functor
`nerveHomEquiv C C' : (C ⥤ C') ≃ (nerve C ⟶ nerve C')`. -/
def cduFunctorNerveEmbedding (C C' : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CDUCategory C] [Category.{v} C'] [MonoidalCategory.{v} C'] [CDUCategory C'] :
    CDUFunctor C C' ↪ (CategoryTheory.nerve C ⟶ CategoryTheory.nerve C') where
  toFun F := nerveHomEquiv C C' F.toFunctor
  inj' := (nerveHomEquiv C C').injective.comp cduFunctor_toFunctor_injective

@[simp]
lemma cduFunctorNerveEmbedding_apply (C C' : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CDUCategory C] [Category.{v} C'] [MonoidalCategory.{v} C'] [CDUCategory C']
    (F : CDUFunctor C C') :
    cduFunctorNerveEmbedding C C' F = CategoryTheory.nerveMap F.toFunctor := by rfl

end NerveFullFaithfulnessAndCDU

end Papers.arxiv_2212_08981
