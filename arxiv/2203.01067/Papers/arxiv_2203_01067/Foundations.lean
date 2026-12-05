module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Driss Bennis, Juan Ramón García Rozas,
   Hanane Ouberka, Luis Oyonarte, "A new approach to projectivity in the categories of
   complexes, II", arXiv:2203.01067 (v1), https://arxiv.org/abs/2203.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Flat.PureInjective
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Cycles
public import TauCeti.Algebra.Homology.Split
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic

import PaperLib.Algebra.Semimodule.Category
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Presentable.Limits
import TauCeti.Algebra.Homology.Homotopy

/-!
# Foundations for Subprojectivity in Categories of Complexes

Over an associative ring with unit `R` (without commutativity assumptions unless explicitly stated),
we formalize under standard Lean axioms the categorical and homological foundations for
subprojectivity in abelian categories and in `ChainComplex (ModuleCat.{u} R) ℤ`:

1. **Subprojectivity in abelian categories**: `IsSubprojective`, `FactorsThroughProjective`,
   `subprojDomObj`, `subprojDom`, projective/factorization characterizations, isomorphism/retract
   and coproduct laws, and extension closure (`ObjectProperty.IsClosedUnderExtensions`).
2. **Sphere, disk, shift, boundedness, and complex classes**: `sphereComplex` ($\underline{M}$),
   `diskComplex` ($\overline{M}$), `chainShift n` ($X[n]$), cycle isomorphisms, `IsBoundedAbove`,
   `IsBoundedBelow`, `IsBounded`, `termwiseClass` ($\#\mathcal{L}$), `boundedTermwiseClass`
   ($\mathscr{C}^b(\mathcal{L})$), `boundedBelowTermwiseClass` ($\mathscr{C}^-(\mathcal{L})$), and
   `exactCyclesClass` ($\widetilde{\mathcal{L}}$).
3. **Projective complexes and subprojectivity vs. null-homotopy**: `EnoughProjectives` on
   `ChainComplex (ModuleCat.{u} R) ℤ`, projective-complex characterizations, null-homotopy and
   homotopy-factorization criteria (`factorsThroughProjective_chainComplex_iff`,
   `isSubprojective_chainComplex_iff_homotopy`), and sphere/disk subprojectivity laws.

## Main declarations

- `Papers.arxiv_2203_01067.IsSubprojective`, `Papers.arxiv_2203_01067.FactorsThroughProjective`,
  `Papers.arxiv_2203_01067.subprojDomObj`, `Papers.arxiv_2203_01067.subprojDom`.
- `Papers.arxiv_2203_01067.sphereComplex`, `Papers.arxiv_2203_01067.diskComplex`,
  `Papers.arxiv_2203_01067.chainShift`, `Papers.arxiv_2203_01067.IsBoundedAbove`,
  `Papers.arxiv_2203_01067.IsBoundedBelow`, `Papers.arxiv_2203_01067.IsBounded`,
  `Papers.arxiv_2203_01067.termwiseClass`, `Papers.arxiv_2203_01067.boundedTermwiseClass`,
  `Papers.arxiv_2203_01067.boundedBelowTermwiseClass`,
  `Papers.arxiv_2203_01067.exactCyclesClass`.
- `Papers.arxiv_2203_01067.instEnoughProjectivesChainComplex`,
  `Papers.arxiv_2203_01067.projective_chainComplex_iff_acyclic_and_projective_cycles`,
  `Papers.arxiv_2203_01067.factorsThroughProjective_chainComplex_iff`,
  `Papers.arxiv_2203_01067.isSubprojective_chainComplex_iff_homotopy`,
  `Papers.arxiv_2203_01067.isSubprojective_chainShift_sphereComplex_iff`,
  `Papers.arxiv_2203_01067.acyclic_iff_forall_isSubprojective_sphereComplex_self`,
  `Papers.arxiv_2203_01067.isSubprojective_chainShift_diskComplex_right_iff`,
  `Papers.arxiv_2203_01067.isSubprojective_chainShift_diskComplex_left_iff`.

## Source correspondence

- `main.tex` (`arXiv:2203.01067v1`), Section 1 (Introduction, lines
  123–173), Section 2 (Lemma 2.3, lines 228–234), and Section 3 (lines 361–386).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace Papers.arxiv_2203_01067

universe v u

/-! ### 1. Subprojectivity in Abelian Categories -/

section SubprojectivityAbelian

variable {A : Type*} [Category.{v} A]

/-- An object `M` is `N`-subprojective if every `f : M ⟶ N` lifts along every epimorphism
`g : B ⟶ N`. -/
def IsSubprojective (M N : A) : Prop :=
  ∀ ⦃B : A⦄ (g : B ⟶ N) [Epi g] (f : M ⟶ N), ∃ h : M ⟶ B, h ≫ g = f

theorem isSubprojective_def (M N : A) :
    IsSubprojective M N = (∀ ⦃B : A⦄ (g : B ⟶ N) [Epi g] (f : M ⟶ N), ∃ h : M ⟶ B, h ≫ g = f) :=
  rfl

@[grind =]
theorem isSubprojective_iff {M N : A} :
    IsSubprojective M N ↔ ∀ ⦃B : A⦄ (g : B ⟶ N) [Epi g] (f : M ⟶ N), ∃ h : M ⟶ B, h ≫ g = f :=
  Iff.rfl

/-- A morphism `f : M ⟶ N` factors through a projective object if `f = β ≫ α` for some projective
`P : A`. -/
def FactorsThroughProjective {M N : A} (f : M ⟶ N) : Prop :=
  ∃ (P : A) (_ : Projective P) (β : M ⟶ P) (α : P ⟶ N), β ≫ α = f

theorem factorsThroughProjective_def {M N : A} (f : M ⟶ N) :
    FactorsThroughProjective f =
      (∃ (P : A) (_ : Projective P) (β : M ⟶ P) (α : P ⟶ N), β ≫ α = f) := rfl

@[grind =]
theorem factorsThroughProjective_iff {M N : A} {f : M ⟶ N} :
    FactorsThroughProjective f ↔
      ∃ (P : A) (_ : Projective P) (β : M ⟶ P) (α : P ⟶ N), β ≫ α = f := Iff.rfl

/-- The subprojectivity domain of an object `M : A`. -/
def subprojDomObj (M : A) : ObjectProperty A := fun N ↦ IsSubprojective M N

theorem subprojDomObj_def (M : A) : subprojDomObj M = fun N ↦ IsSubprojective M N := rfl

@[simp, grind =]
theorem subprojDomObj_iff {M N : A} : subprojDomObj M N ↔ IsSubprojective M N := Iff.rfl

/-- The subprojectivity domain of an object property `L : ObjectProperty A`. -/
def subprojDom (L : ObjectProperty A) : ObjectProperty A :=
  fun N ↦ ∀ ⦃M : A⦄, L M → IsSubprojective M N

theorem subprojDom_def (L : ObjectProperty A) :
    subprojDom L = fun N ↦ ∀ ⦃M : A⦄, L M → IsSubprojective M N := rfl

@[simp, grind =]
theorem subprojDom_iff {L : ObjectProperty A} {N : A} :
    subprojDom L N ↔ ∀ ⦃M : A⦄, L M → IsSubprojective M N := Iff.rfl

/-- Contravariant monotonicity of `subprojDom`. -/
theorem subprojDom_antitone {L₁ L₂ : ObjectProperty A} (h : L₁ ≤ L₂) :
    subprojDom L₂ ≤ subprojDom L₁ := fun _ hN _ hM ↦ hN (h _ hM)

/-- Every morphism factoring through a projective object lifts along any epimorphism. -/
theorem FactorsThroughProjective.exists_lift {M N B : A} {f : M ⟶ N}
    (hf : FactorsThroughProjective f) (g : B ⟶ N) [Epi g] : ∃ h : M ⟶ B, h ≫ g = f := by
  obtain ⟨P, _, β, α, rfl⟩ := hf; exact ⟨β ≫ Projective.factorThru α g, by simp⟩

/-- If every `f : M ⟶ N` factors through a projective object, then `M` is `N`-subprojective. -/
theorem isSubprojective_of_forall_factorsThroughProjective {M N : A}
    (H : ∀ f : M ⟶ N, FactorsThroughProjective f) : IsSubprojective M N :=
  fun _ g _ f ↦ (H f).exists_lift g

/-- Under `[EnoughProjectives A]`, `IsSubprojective M N` holds iff every `f : M ⟶ N` factors
through a projective object. -/
theorem isSubprojective_iff_forall_factorsThroughProjective [EnoughProjectives A] {M N : A} :
    IsSubprojective M N ↔ ∀ f : M ⟶ N, FactorsThroughProjective f := by
  refine ⟨fun hMN f ↦ ?_, isSubprojective_of_forall_factorsThroughProjective⟩
  obtain ⟨h, hh⟩ := hMN (Projective.π N) f
  exact ⟨Projective.over N, inferInstance, h, Projective.π N, hh⟩

/-- Every projective object is `N`-subprojective for every `N`. -/
theorem Projective.isSubprojective {M : A} [Projective M] (N : A) : IsSubprojective M N :=
  fun _ g _ f ↦ Projective.factors f g

/-- Every object `M` is `N`-subprojective whenever `N` is projective. -/
theorem Projective.isSubprojective_right (M : A) {N : A} [Projective N] : IsSubprojective M N :=
  fun _ g _ f ↦ ⟨f ≫ Projective.factorThru (𝟙 N) g, by simp⟩

/-- `M` is projective iff `M` is `N`-subprojective for all `N : A`. -/
theorem projective_iff_forall_isSubprojective {M : A} :
    Projective M ↔ ∀ N : A, IsSubprojective M N :=
  ⟨fun _ N ↦ Projective.isSubprojective N, fun H ↦ ⟨fun {_ X} f e _ ↦ H X e f⟩⟩

/-- Under `[EnoughProjectives A]`, self-subprojectivity implies projectivity. -/
theorem projective_of_isSubprojective_self [EnoughProjectives A] {M : A}
    (h : IsSubprojective M M) : Projective M := by
  obtain ⟨P, _, β, α, hβα⟩ := isSubprojective_iff_forall_factorsThroughProjective.mp h (𝟙 M)
  exact Retract.projective ⟨β, α, hβα⟩

/-- The subprojectivity domain of `isProjective A` is the whole category (`⊤`). -/
@[simp]
theorem subprojDom_isProjective : subprojDom (isProjective A) = ⊤ := by
  ext N; simp only [subprojDom_iff, Pi.top_apply, Prop.top_eq_true, iff_true]
  exact fun M hM ↦ @Projective.isSubprojective _ _ M hM N

/-- Under `[EnoughProjectives A]`, the subprojectivity domain of `⊤` is `isProjective A`. -/
@[simp]
theorem subprojDom_top [EnoughProjectives A] :
    subprojDom (⊤ : ObjectProperty A) = isProjective A := by
  ext N; simp only [subprojDom_iff, Pi.top_apply, Prop.top_eq_true, forall_true_left]
  exact ⟨fun H ↦ projective_of_isSubprojective_self (H (M := N)),
    fun hN M ↦ @Projective.isSubprojective_right _ _ M N hN⟩

/-- Retract invariance of `IsSubprojective` in the first argument. -/
theorem IsSubprojective.of_retract_left {M' M N : A} (r : Retract M' M)
    (h : IsSubprojective M N) : IsSubprojective M' N := by
  intro B g _ f; obtain ⟨k, hk⟩ := h g (r.r ≫ f)
  exact ⟨r.i ≫ k, by rw [Category.assoc, hk, r.retract_assoc]⟩

/-- Retract invariance of `IsSubprojective` in the second argument. -/
theorem IsSubprojective.of_retract_right [EnoughProjectives A] {M N' N : A}
    (r : Retract N' N) (h : IsSubprojective M N) : IsSubprojective M N' := by
  rw [isSubprojective_iff_forall_factorsThroughProjective] at h ⊢
  intro f; obtain ⟨P, hP, β, α, hβα⟩ := h (f ≫ r.i)
  exact ⟨P, hP, β, α ≫ r.r, by rw [← Category.assoc, hβα, Category.assoc, r.retract,
    Category.comp_id]⟩

/-- Isomorphism invariance of `IsSubprojective` in the first argument. -/
theorem IsSubprojective.of_iso_left {M M' N : A} (e : M ≅ M') (h : IsSubprojective M N) :
    IsSubprojective M' N := h.of_retract_left ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- Isomorphism invariance of `IsSubprojective` in the second argument. -/
theorem IsSubprojective.of_iso_right {M N N' : A} (e : N ≅ N') (h : IsSubprojective M N) :
    IsSubprojective M N' := by
  intro B g _ f; have : Epi (g ≫ e.inv) := epi_comp g e.inv
  obtain ⟨k, hk⟩ := h (g ≫ e.inv) (f ≫ e.inv)
  exact ⟨k, by simpa [Category.assoc] using congrArg (· ≫ e.hom) hk⟩

/-- `subprojDomObj M` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsSubprojDomObj (M : A) :
    (subprojDomObj M).IsClosedUnderIsomorphisms := ⟨fun e h ↦ h.of_iso_right e⟩

/-- `subprojDom L` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsSubprojDom (L : ObjectProperty A) :
    (subprojDom L).IsClosedUnderIsomorphisms := ⟨fun e h _ hM ↦ (h hM).of_iso_right e⟩

/-- Every zero object is `N`-subprojective for all `N`. -/
theorem IsZero.isSubprojective_left {Z : A} (hZ : IsZero Z) (N : A) :
    IsSubprojective Z N :=
  let _ := hZ.projective; Projective.isSubprojective N

/-- Every object `M` is `Z`-subprojective for every zero object `Z`. -/
theorem IsZero.isSubprojective_right [HasZeroMorphisms A] (M : A) {Z : A} (hZ : IsZero Z) :
    IsSubprojective M Z := fun _ _ _ _ ↦ ⟨0, hZ.eq_of_tgt _ _⟩

/-- Coproduct characterization: `∐ M` is `N`-subprojective iff every summand `M i` is
`N`-subprojective. -/
theorem isSubprojective_sigma_iff [Preadditive A] {ι : Type*} (M : ι → A)
    [HasCoproduct M] (N : A) :
    IsSubprojective (∐ M) N ↔ ∀ i : ι, IsSubprojective (M i) N := by
  classical
  refine ⟨fun H i ↦ H.of_retract_left
    { i := Sigma.ι M i
      r := Sigma.desc fun j ↦ if hji : j = i then eqToHom (congrArg M hji) else 0
      retract := by simp }, fun H B g _ f ↦ ?_⟩
  choose h hh using fun i ↦ H i g (Sigma.ι M i ≫ f)
  exact ⟨Sigma.desc h, Sigma.hom_ext _ _ fun i ↦ by simp [hh i]⟩

/-- Extension closure of `IsSubprojective M` in the second argument along short exact sequences. -/
theorem IsSubprojective.of_shortExact [Abelian A] [EnoughProjectives A] {M : A}
    {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : IsSubprojective M S.X₁) (h₃ : IsSubprojective M S.X₃) :
    IsSubprojective M S.X₂ := by
  rw [isSubprojective_iff_forall_factorsThroughProjective] at h₁ h₃ ⊢
  intro φ; have := hS.epi_g; have := hS.mono_f
  obtain ⟨P₃, hP₃, β₃, α₃, h₃eq⟩ := h₃ (φ ≫ S.g)
  let lift₃ : P₃ ⟶ S.X₂ := Projective.factorThru α₃ S.g
  have hker : (φ - β₃ ≫ lift₃) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Projective.factorThru_comp, h₃eq, sub_self]
  obtain ⟨ψ, hψ⟩ := ShortComplex.Exact.lift' hS.exact (φ - β₃ ≫ lift₃) hker
  obtain ⟨P₁, hP₁, β₁, α₁, h₁eq⟩ := h₁ ψ
  refine ⟨P₁ ⊞ P₃, inferInstance, biprod.lift β₁ β₃, biprod.desc (α₁ ≫ S.f) lift₃, ?_⟩
  rw [biprod.lift_desc, ← Category.assoc, h₁eq, hψ, sub_add_cancel]

/-- `subprojDomObj M` is closed under extensions in an abelian category with enough projectives. -/
instance instIsClosedUnderExtensionsSubprojDomObj [Abelian A] [EnoughProjectives A] (M : A) :
    (subprojDomObj M).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ ↦ IsSubprojective.of_shortExact hS h₁ h₃⟩

/-- `subprojDom L` is closed under extensions in an abelian category with enough projectives. -/
instance instIsClosedUnderExtensionsSubprojDom [Abelian A] [EnoughProjectives A]
    (L : ObjectProperty A) : (subprojDom L).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ _ hM ↦ IsSubprojective.of_shortExact hS (h₁ hM) (h₃ hM)⟩

/-- Binary biproduct closure of `IsSubprojective` in the second argument. -/
theorem IsSubprojective.biprod_right [Abelian A] [EnoughProjectives A] {M N₁ N₂ : A}
    (h₁ : IsSubprojective M N₁) (h₂ : IsSubprojective M N₂) :
    IsSubprojective M (N₁ ⊞ N₂) := (subprojDomObj M).prop_biprod h₁ h₂

end SubprojectivityAbelian

/-! ### 2. Sphere, Disk, Shift, Boundedness, and Module-Induced Complex Classes -/

section ChainComplexConstructors

variable {R : Type u} [Ring R]

/-- The sphere complex $\underline{M}$ concentrated in degree `0`. -/
def sphereComplex (M : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj M

theorem sphereComplex_def (M : ModuleCat.{u} R) :
    sphereComplex M =
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj M := rfl

/-- Functorial sphere complex map $\underline{f} : \underline{M} \to \underline{N}$. -/
def sphereComplexMap {M N : ModuleCat.{u} R} (f : M ⟶ N) : sphereComplex M ⟶ sphereComplex N :=
  (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).map f

/-- Degree-`0` isomorphism `(sphereComplex M).X 0 ≅ M`. -/
def sphereComplexXIsoZero (M : ModuleCat.{u} R) : (sphereComplex M).X 0 ≅ M :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 M

/-- Terms of `sphereComplex M` vanish outside degree `0`. -/
theorem isZero_sphereComplex_X (M : ModuleCat.{u} R) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((sphereComplex M).X n) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 M n hn

@[simp]
theorem sphereComplex_d (M : ModuleCat.{u} R) (i j : ℤ) : (sphereComplex M).d i j = 0 :=
  HomologicalComplex.single_obj_d (ComplexShape.down ℤ) 0 M i j

/-- Degree-`0` cycle isomorphism `(sphereComplex M).cycles 0 ≅ M`. -/
def sphereComplexCyclesZeroIso (M : ModuleCat.{u} R) : (sphereComplex M).cycles 0 ≅ M :=
  (sphereComplex M).iCyclesIso 0 (-1) (by simp) (sphereComplex_d M 0 (-1)) ≪≫
    sphereComplexXIsoZero M

/-- Cycles of `sphereComplex M` vanish outside degree `0`. -/
theorem isZero_sphereComplex_cycles_of_ne_zero (M : ModuleCat.{u} R) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((sphereComplex M).cycles n) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((sphereComplex M).iCycles n)]
  exact (isZero_sphereComplex_X M n hn).eq_of_tgt _ _

/-- The disk complex $\overline{M}$ concentrated in degrees `1` and `0` with identity
differential. -/
def diskComplex (M : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℤ :=
  HomologicalComplex.double (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0)

theorem diskComplex_def (M : ModuleCat.{u} R) :
    diskComplex M = HomologicalComplex.double (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0) :=
  rfl

/-- Degree-`1` isomorphism `(diskComplex M).X 1 ≅ M`. -/
def diskComplexXIsoOne (M : ModuleCat.{u} R) : (diskComplex M).X 1 ≅ M :=
  HomologicalComplex.doubleXIso₀ (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0)

/-- Degree-`0` isomorphism `(diskComplex M).X 0 ≅ M`. -/
def diskComplexXIsoZero (M : ModuleCat.{u} R) : (diskComplex M).X 0 ≅ M :=
  HomologicalComplex.doubleXIso₁ (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0) (by decide)

/-- The differential `(diskComplex M).d 1 0` transports `𝟙 M` along the degree `1` and `0`
isomorphisms. -/
theorem diskComplex_d_one_zero (M : ModuleCat.{u} R) :
    (diskComplex M).d 1 0 = (diskComplexXIsoOne M).hom ≫ (diskComplexXIsoZero M).inv :=
  (HomologicalComplex.double_d (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0) (by decide)).trans
    (by rw [Category.id_comp]; rfl)

/-- The differential `(diskComplex M).d 1 0` is an isomorphism. -/
instance instIsIsoDiskComplexDOneZero (M : ModuleCat.{u} R) : IsIso ((diskComplex M).d 1 0) := by
  rw [diskComplex_d_one_zero]; infer_instance

/-- Differentials of `diskComplex M` vanish when the source degree is not `1`. -/
theorem diskComplex_d_eq_zero_of_ne_one (M : ModuleCat.{u} R) (i j : ℤ) (hi : i ≠ 1) :
    (diskComplex M).d i j = 0 :=
  HomologicalComplex.double_d_eq_zero₀ (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0) i j hi

/-- Differentials of `diskComplex M` vanish when the target degree is not `0`. -/
theorem diskComplex_d_eq_zero_of_ne_zero (M : ModuleCat.{u} R) (i j : ℤ) (hj : j ≠ 0) :
    (diskComplex M).d i j = 0 :=
  HomologicalComplex.double_d_eq_zero₁ (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0) i j hj

/-- Terms of `diskComplex M` vanish outside degrees `1` and `0`. -/
theorem isZero_diskComplex_X (M : ModuleCat.{u} R) (n : ℤ) (h₁ : n ≠ 1) (h₀ : n ≠ 0) :
    IsZero ((diskComplex M).X n) :=
  HomologicalComplex.isZero_double_X (𝟙 M) (by simp : (ComplexShape.down ℤ).Rel 1 0) n h₁ h₀

/-- Functorial disk complex map $\overline{f} : \overline{M} \to \overline{N}$. -/
def diskComplexMap {M N : ModuleCat.{u} R} (f : M ⟶ N) : diskComplex M ⟶ diskComplex N :=
  HomologicalComplex.mkHomFromDouble (by simp : (ComplexShape.down ℤ).Rel 1 0) (by decide)
    (f ≫ (diskComplexXIsoOne N).inv) (f ≫ (diskComplexXIsoZero N).inv)
    (by simp [diskComplex_d_one_zero])
    (fun k _ ↦ by simp [diskComplex_d_eq_zero_of_ne_one N 0 k (by decide)])

@[simp]
theorem diskComplexMap_f_one {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (diskComplexMap f).f 1 =
      (diskComplexXIsoOne M).hom ≫ f ≫ (diskComplexXIsoOne N).inv := by
  simp [diskComplexMap, diskComplex, diskComplexXIsoOne]

@[simp]
theorem diskComplexMap_f_zero {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (diskComplexMap f).f 0 =
      (diskComplexXIsoZero M).hom ≫ f ≫ (diskComplexXIsoZero N).inv := by
  simp [diskComplexMap, diskComplex, diskComplexXIsoZero]

/-- Contracting null-homotopy of `diskComplex M`. -/
def diskComplexHomotopyIdZero (M : ModuleCat.{u} R) : Homotopy (𝟙 (diskComplex M)) 0 where
  hom i j :=
    if hij : i = 0 ∧ j = 1 then
      eqToHom (congrArg (diskComplex M).X hij.1) ≫
        (diskComplexXIsoZero M).hom ≫ (diskComplexXIsoOne M).inv ≫
        eqToHom (congrArg (diskComplex M).X hij.2.symm)
    else 0
  zero i j hij := dite_eq_right (by simp only [ComplexShape.down_Rel] at hij; omega)
  comm n := by
    have h10 : (0 : ℤ) = 0 ∧ (1 : ℤ) = 1 := ⟨rfl, rfl⟩
    by_cases hn1 : n = 1
    · subst hn1
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by simp),
        dite_eq_left h10, dite_eq_right (by decide)]
      simp [diskComplex_d_one_zero]
    · by_cases hn0 : n = 0
      · subst hn0
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp), dite_eq_left h10]
        simp [diskComplex_d_one_zero, diskComplex_d_eq_zero_of_ne_one M 0 (-1) (by decide)]
      · exact (isZero_diskComplex_X M n hn1 hn0).eq_of_src _ _

/-- Every disk complex `diskComplex M` is exact (acyclic). -/
theorem acyclic_diskComplex (M : ModuleCat.{u} R) : (diskComplex M).Acyclic :=
  (diskComplexHomotopyIdZero M).acyclic

/-- Degree-`0` cycle isomorphism `(diskComplex M).cycles 0 ≅ M`. -/
def diskComplexCyclesZeroIso (M : ModuleCat.{u} R) : (diskComplex M).cycles 0 ≅ M :=
  (diskComplex M).iCyclesIso 0 (-1) (by simp)
    (diskComplex_d_eq_zero_of_ne_one M 0 (-1) (by decide)) ≪≫ diskComplexXIsoZero M

@[simp, reassoc]
theorem diskComplexCyclesZeroIso_inv_iCycles (M : ModuleCat.{u} R) :
    (diskComplexCyclesZeroIso M).inv ≫ (diskComplex M).iCycles 0 =
      (diskComplexXIsoZero M).inv := by simp [diskComplexCyclesZeroIso]

/-- Cycles of `diskComplex M` vanish outside degree `0`. -/
theorem isZero_diskComplex_cycles_of_ne_zero (M : ModuleCat.{u} R) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((diskComplex M).cycles n) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [IsZero.iff_id_eq_zero, ← cancel_mono ((diskComplex M).iCycles 1),
      ← cancel_mono ((diskComplex M).d 1 0)]; simp
  · rw [IsZero.iff_id_eq_zero, ← cancel_mono ((diskComplex M).iCycles n)]
    exact (isZero_diskComplex_X M n hn1 hn).eq_of_tgt _ _

/-- For projective `P`, every term `(diskComplex P).X n` is projective. -/
theorem projective_diskComplex_X (P : ModuleCat.{u} R) [Projective P] (n : ℤ) :
    Projective ((diskComplex P).X n) := by
  by_cases h₁ : n = 1
  · subst h₁; exact Projective.of_iso (diskComplexXIsoOne P).symm inferInstance
  · by_cases h₀ : n = 0
    · subst h₀; exact Projective.of_iso (diskComplexXIsoZero P).symm inferInstance
    · exact (isZero_diskComplex_X P n h₁ h₀).projective

/-- The homological shift functor `chainShift n` ($X[n]$), with degree-`i` term `X.X (i - n)` and
differential `(-1)^n • X.d (i - n) (j - n)`. -/
@[implicit_reducible, simps]
def chainShift (n : ℤ) :
    ChainComplex (ModuleCat.{u} R) ℤ ⥤ ChainComplex (ModuleCat.{u} R) ℤ where
  obj X :=
    { X i := X.X (i - n)
      d i j := n.negOnePow • X.d (i - n) (j - n)
      d_comp_d' _ _ _ _ _ := by simp
      shape i j hij := by
        rw [X.shape _ _ (by simp only [ComplexShape.down_Rel] at hij ⊢; omega), smul_zero] }
  map f := { f i := f.f (i - n), comm' _ _ _ := by simp }

/-- Additivity of `chainShift n`. -/
instance instAdditiveChainShift (n : ℤ) : (chainShift (R := R) n).Additive where

/-- `chainShift n` preserves limits. -/
instance instPreservesLimitsChainShift (n : ℤ) :
    PreservesLimitsOfSize.{u, u} (chainShift (R := R) n) :=
  ⟨fun {_ _} ↦ ⟨fun {_} ↦ ⟨fun hc ↦ ⟨HomologicalComplex.isLimitOfEval _ _ fun i ↦
    isLimitOfPreserves (HomologicalComplex.eval _ _ (i - n)) hc⟩⟩⟩⟩

/-- `chainShift n` preserves colimits. -/
instance instPreservesColimitsChainShift (n : ℤ) :
    PreservesColimitsOfSize.{u, u} (chainShift (R := R) n) :=
  ⟨fun {_ _} ↦ ⟨fun {_} ↦ ⟨fun hc ↦ ⟨HomologicalComplex.isColimitOfEval _ _ fun i ↦
    isColimitOfPreserves (HomologicalComplex.eval _ _ (i - n)) hc⟩⟩⟩⟩

/-- Shifting by `0` is naturally isomorphic to the identity functor. -/
def chainShiftZeroIso : chainShift (R := R) 0 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X ↦ HomologicalComplex.Hom.isoOfComponents (fun i ↦ X.XIsoOfEq (sub_zero i))
      (fun _ _ _ ↦ by simp))
    (fun f ↦ HomologicalComplex.hom_ext _ _ fun i ↦ eqToHom_naturality f.f (sub_zero i))

/-- Shifting by `m` then `n` is naturally isomorphic to shifting by `m + n`. -/
def chainShiftAddIso (m n : ℤ) :
    chainShift (R := R) m ⋙ chainShift (R := R) n ≅ chainShift (R := R) (m + n) :=
  NatIso.ofComponents
    (fun X ↦ HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ X.XIsoOfEq (by omega : i - n - m = i - (m + n)))
      (fun i j _ ↦ by
        have hnat : ∀ {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂),
            (X.XIsoOfEq h₁).hom ≫ X.d b₁ b₂ = X.d a₁ a₂ ≫ (X.XIsoOfEq h₂).hom := by
          rintro _ _ _ _ rfl rfl; simp
        simp [Units.smul_def, smul_smul, Int.negOnePow_add, mul_comm,
          hnat (by omega : i - n - m = i - (m + n)) (by omega : j - n - m = j - (m + n))]))
    (fun f ↦ HomologicalComplex.hom_ext _ _ fun i ↦
      eqToHom_naturality f.f (by omega : i - n - m = i - (m + n)))

/-- Pushforward of chain homotopies along `chainShift n`. -/
def chainShiftHomotopy {X Y : ChainComplex (ModuleCat.{u} R) ℤ} {f g : X ⟶ Y}
    (h : Homotopy f g) (n : ℤ) :
    Homotopy ((chainShift n).map f) ((chainShift n).map g) where
  hom i j := n.negOnePow • h.hom (i - n) (j - n)
  zero i j hij := by
    rw [h.zero _ _ (by simp only [ComplexShape.down_Rel] at hij ⊢; omega), smul_zero]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    have hc := h.comm (i - n)
    rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel (i - n) (i - 1 - n) by simp; omega),
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (i + 1 - n) (i - n) by simp; omega)] at hc
    dsimp only [chainShift_obj_d, chainShift_map_f]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact hc

/-- Canonical isomorphism `((chainShift n).obj X).cycles i ≅ X.cycles (i - n)`. -/
def chainShiftCyclesIso (X : ChainComplex (ModuleCat.{u} R) ℤ) (n i : ℤ) :
    ((chainShift n).obj X).cycles i ≅ X.cycles (i - n) := by
  have hw : (X.iCycles (i - n) : X.cycles (i - n) ⟶ ((chainShift n).obj X).X i) ≫
      ((chainShift n).obj X).d i (i - 1) = 0 := by
    change X.iCycles (i - n) ≫ (n.negOnePow • X.d (i - n) (i - 1 - n)) = 0
    have hd : i - 1 - n = i - n - 1 := by omega
    rw [Units.smul_def, Preadditive.comp_zsmul, hd, X.iCycles_d, smul_zero]
  refine IsLimit.conePointUniqueUpToIso
    (((chainShift n).obj X).cyclesIsKernel i (i - 1) (by simp))
    (KernelFork.IsLimit.ofι _ hw
      (fun {W} k hk ↦ X.liftCycles k (i - 1 - n) (by simp; omega) ?_)
      (fun {W} k hk ↦ X.liftCycles_i k (i - 1 - n) (by simp; omega) _)
      (fun {W} k hk m hm ↦ ?_))
  · have hk' : n.negOnePow • (k ≫ X.d (i - n) (i - 1 - n)) = 0 := by simpa [Units.smul_def] using hk
    simpa [smul_smul] using congrArg (n.negOnePow • ·) hk'
  · rw [← cancel_mono (X.iCycles (i - n)), X.liftCycles_i]; exact hm

@[simp, reassoc]
theorem chainShiftCyclesIso_hom_iCycles (X : ChainComplex (ModuleCat.{u} R) ℤ) (n i : ℤ) :
    (chainShiftCyclesIso X n i).hom ≫ X.iCycles (i - n) = ((chainShift n).obj X).iCycles i :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

@[simp, reassoc]
theorem chainShiftCyclesIso_inv_iCycles (X : ChainComplex (ModuleCat.{u} R) ℤ) (n i : ℤ) :
    (chainShiftCyclesIso X n i).inv ≫ ((chainShift n).obj X).iCycles i = X.iCycles (i - n) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- Canonical isomorphism `((chainShift n).obj X).cycles i ≅ X.cycles m` when `i - n = m`. -/
def chainShiftCyclesIso' (X : ChainComplex (ModuleCat.{u} R) ℤ) (n i m : ℤ) (hm : i - n = m) :
    ((chainShift n).obj X).cycles i ≅ X.cycles m := by subst hm; exact chainShiftCyclesIso X n i

@[simp, grind =]
theorem exactAt_chainShift_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) (n i : ℤ) :
    ((chainShift n).obj X).ExactAt i ↔ X.ExactAt (i - n) := by
  rw [((chainShift n).obj X).exactAt_iff' (i + 1) i (i - 1) (by simp) (by simp),
    X.exactAt_iff' (i + 1 - n) (i - n) (i - 1 - n) (by simp; omega) (by simp; omega),
    ShortComplex.moduleCat_exact_iff_ker_sub_range,
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, chainShift_obj_X, chainShift_obj_d]
  have hker :
      LinearMap.ker ((n.negOnePow • X.d (i - n) (i - 1 - n)).hom) =
        LinearMap.ker (X.d (i - n) (i - 1 - n)).hom := by
    ext x; simp only [ModuleCat.hom_smul, LinearMap.mem_ker, LinearMap.smul_apply]
    exact ⟨fun h ↦ by simpa [smul_smul] using congrArg (n.negOnePow • ·) h,
      fun h ↦ by rw [h, smul_zero]⟩
  have hran :
      LinearMap.range ((n.negOnePow • X.d (i + 1 - n) (i - n)).hom) =
        LinearMap.range (X.d (i + 1 - n) (i - n)).hom := by
    ext x; simp only [ModuleCat.hom_smul, LinearMap.mem_range, LinearMap.smul_apply]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨(n.negOnePow : ℤ) • y, ?_⟩,
      fun ⟨y, hy⟩ ↦ ⟨(n.negOnePow : ℤ) • y, ?_⟩⟩
    · rw [map_zsmul, ← Units.smul_def, hy]
    · rw [map_zsmul, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul, hy]
  rw [hker, hran]

@[simp, grind =]
theorem acyclic_chainShift_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    ((chainShift n).obj X).Acyclic ↔ X.Acyclic :=
  ⟨fun H j ↦ by simpa using (exactAt_chainShift_iff X n (j + n)).mp (H (j + n)),
    fun H i ↦ (exactAt_chainShift_iff X n i).mpr (H (i - n))⟩

/-- Shifting `sphereComplex M` by `n` gives `(HomologicalComplex.single _ _ n).obj M`. -/
def chainShiftSphereComplexIso (M : ModuleCat.{u} R) (n : ℤ) :
    (chainShift n).obj (sphereComplex M) ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).obj M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      if hi : i = n then
        (sphereComplex M).XIsoOfEq (by omega : i - n = 0) ≪≫ sphereComplexXIsoZero M ≪≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n M).symm ≪≫
          eqToIso (congrArg _ hi.symm)
      else
        (isZero_sphereComplex_X M (i - n) (sub_ne_zero.mpr hi)).iso
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) n M i hi))
    (fun _ _ _ ↦ by simp)

/-- Degree-`n + 1` isomorphism `((chainShift n).obj (diskComplex M)).X (n + 1) ≅ M`. -/
def chainShiftDiskComplexXIsoSucc (M : ModuleCat.{u} R) (n : ℤ) :
    ((chainShift n).obj (diskComplex M)).X (n + 1) ≅ M :=
  (diskComplex M).XIsoOfEq (by omega : n + 1 - n = 1) ≪≫ diskComplexXIsoOne M

/-- Degree-`n` isomorphism `((chainShift n).obj (diskComplex M)).X n ≅ M`. -/
def chainShiftDiskComplexXIsoSelf (M : ModuleCat.{u} R) (n : ℤ) :
    ((chainShift n).obj (diskComplex M)).X n ≅ M :=
  (diskComplex M).XIsoOfEq (sub_self n) ≪≫ diskComplexXIsoZero M

/-- Differential of `(chainShift n).obj (diskComplex M)` from degree `n + 1` to degree `n`. -/
theorem chainShift_diskComplex_d_succ_self (M : ModuleCat.{u} R) (n : ℤ) :
    ((chainShift n).obj (diskComplex M)).d (n + 1) n =
      n.negOnePow •
        ((chainShiftDiskComplexXIsoSucc M n).hom ≫ (chainShiftDiskComplexXIsoSelf M n).inv) := by
  dsimp [chainShift, chainShiftDiskComplexXIsoSucc, chainShiftDiskComplexXIsoSelf,
    HomologicalComplex.XIsoOfEq]
  have haux : ∀ {a b : ℤ} (ha : a = 1) (hb : b = 0),
      (diskComplex M).d a b =
        eqToHom (congrArg _ ha) ≫ (diskComplex M).d 1 0 ≫ eqToHom (congrArg _ hb.symm) := by
    rintro _ _ rfl rfl; simp
  rw [haux (by omega) (sub_self n), diskComplex_d_one_zero]
  simp [Units.smul_def]

/-- Naturality of `chainShiftDiskComplexXIsoSucc` with respect to `diskComplexMap`. -/
@[reassoc]
theorem chainShift_map_diskComplexMap_f_succ {M N : ModuleCat.{u} R} (φ : M ⟶ N) (n : ℤ) :
    ((chainShift n).map (diskComplexMap φ)).f (n + 1) ≫
        (chainShiftDiskComplexXIsoSucc N n).hom =
      (chainShiftDiskComplexXIsoSucc M n).hom ≫ φ := by
  dsimp [chainShift, chainShiftDiskComplexXIsoSucc, HomologicalComplex.XIsoOfEq]
  have haux : ∀ {a : ℤ} (ha : a = 1),
      (diskComplexMap φ).f a =
        eqToHom (congrArg _ ha) ≫ (diskComplexMap φ).f 1 ≫ eqToHom (congrArg _ ha.symm) := by
    rintro _ rfl; simp
  rw [haux (by omega), diskComplexMap_f_one]; simp

/-- Naturality of `chainShiftDiskComplexXIsoSelf` with respect to `diskComplexMap`. -/
@[reassoc]
theorem chainShift_map_diskComplexMap_f_self {M N : ModuleCat.{u} R} (φ : M ⟶ N) (n : ℤ) :
    ((chainShift n).map (diskComplexMap φ)).f n ≫
        (chainShiftDiskComplexXIsoSelf N n).hom =
      (chainShiftDiskComplexXIsoSelf M n).hom ≫ φ := by
  dsimp [chainShift, chainShiftDiskComplexXIsoSelf, HomologicalComplex.XIsoOfEq]
  have haux : ∀ {a : ℤ} (ha : a = 0),
      (diskComplexMap φ).f a =
        eqToHom (congrArg _ ha) ≫ (diskComplexMap φ).f 0 ≫ eqToHom (congrArg _ ha.symm) := by
    rintro _ rfl; simp
  rw [haux (sub_self n), diskComplexMap_f_zero]; simp

/-- Terms of `(chainShift n).obj (diskComplex M)` vanish outside degrees `n + 1` and `n`. -/
theorem isZero_chainShift_diskComplex_X (M : ModuleCat.{u} R) (n k : ℤ)
    (h₁ : k ≠ n + 1) (h₀ : k ≠ n) :
    IsZero (((chainShift n).obj (diskComplex M)).X k) :=
  isZero_diskComplex_X M (k - n) (by omega) (by omega)

/-- Degree-`n` cycle isomorphism `((chainShift n).obj (diskComplex M)).cycles n ≅ M`. -/
def chainShiftDiskComplexCyclesSelfIso (M : ModuleCat.{u} R) (n : ℤ) :
    ((chainShift n).obj (diskComplex M)).cycles n ≅ M :=
  chainShiftCyclesIso' (diskComplex M) n n 0 (sub_self n) ≪≫ diskComplexCyclesZeroIso M

/-- Cycles of `(chainShift n).obj (diskComplex M)` vanish outside degree `n`. -/
theorem isZero_chainShift_diskComplex_cycles_of_ne (M : ModuleCat.{u} R) (n k : ℤ) (hk : k ≠ n) :
    IsZero (((chainShift n).obj (diskComplex M)).cycles k) :=
  (isZero_diskComplex_cycles_of_ne_zero M (k - n) (sub_ne_zero.mpr hk)).of_iso
    (chainShiftCyclesIso (diskComplex M) n k)

/-- A chain complex `X` is bounded above if `∃ b : ℤ, ∀ n ≥ b, IsZero (X.X n)`. -/
def IsBoundedAbove (X : ChainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  ∃ b : ℤ, ∀ n : ℤ, b ≤ n → IsZero (X.X n)

theorem isBoundedAbove_def (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    IsBoundedAbove X = (∃ b : ℤ, ∀ n : ℤ, b ≤ n → IsZero (X.X n)) := rfl

@[grind =]
theorem isBoundedAbove_iff {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsBoundedAbove X ↔ ∃ b : ℤ, ∀ n : ℤ, b ≤ n → IsZero (X.X n) := Iff.rfl

/-- Strict-inequality characterization of `IsBoundedAbove`. -/
theorem isBoundedAbove_iff_gt {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsBoundedAbove X ↔ ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero (X.X n) :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b - 1, fun n hn ↦ hb n (by omega)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b + 1, fun n hn ↦ hb n (by omega)⟩⟩

/-- A chain complex `X` is bounded below if `∃ b : ℤ, ∀ n ≤ b, IsZero (X.X n)`. -/
def IsBoundedBelow (X : ChainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  ∃ b : ℤ, ∀ n : ℤ, n ≤ b → IsZero (X.X n)

theorem isBoundedBelow_def (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    IsBoundedBelow X = (∃ b : ℤ, ∀ n : ℤ, n ≤ b → IsZero (X.X n)) := rfl

@[grind =]
theorem isBoundedBelow_iff {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsBoundedBelow X ↔ ∃ b : ℤ, ∀ n : ℤ, n ≤ b → IsZero (X.X n) := Iff.rfl

/-- Strict-inequality characterization of `IsBoundedBelow`. -/
theorem isBoundedBelow_iff_lt {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsBoundedBelow X ↔ ∃ b : ℤ, ∀ n : ℤ, n < b → IsZero (X.X n) :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b + 1, fun n hn ↦ hb n (by omega)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b - 1, fun n hn ↦ hb n (by omega)⟩⟩

/-- A chain complex `X` is bounded if it is bounded above and bounded below. -/
def IsBounded (X : ChainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  IsBoundedAbove X ∧ IsBoundedBelow X

theorem isBounded_def (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    IsBounded X = (IsBoundedAbove X ∧ IsBoundedBelow X) := rfl

@[grind =]
theorem isBounded_iff {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsBounded X ↔ IsBoundedAbove X ∧ IsBoundedBelow X := Iff.rfl

/-- Isomorphism invariance of `IsBoundedAbove`. -/
theorem isBoundedAbove_of_iso {X Y : ChainComplex (ModuleCat.{u} R) ℤ} (e : X ≅ Y)
    (hX : IsBoundedAbove X) : IsBoundedAbove Y :=
  let ⟨b, hb⟩ := hX
  ⟨b, fun n hn ↦ (hb n hn).of_iso ((HomologicalComplex.eval _ _ n).mapIso e.symm)⟩

/-- Isomorphism invariance of `IsBoundedBelow`. -/
theorem isBoundedBelow_of_iso {X Y : ChainComplex (ModuleCat.{u} R) ℤ} (e : X ≅ Y)
    (hX : IsBoundedBelow X) : IsBoundedBelow Y :=
  let ⟨b, hb⟩ := hX
  ⟨b, fun n hn ↦ (hb n hn).of_iso ((HomologicalComplex.eval _ _ n).mapIso e.symm)⟩

/-- Isomorphism invariance of `IsBounded`. -/
theorem isBounded_of_iso {X Y : ChainComplex (ModuleCat.{u} R) ℤ} (e : X ≅ Y)
    (hX : IsBounded X) : IsBounded Y :=
  ⟨isBoundedAbove_of_iso e hX.1, isBoundedBelow_of_iso e hX.2⟩

@[simp]
theorem isBoundedAbove_chainShift_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) (k : ℤ) :
    IsBoundedAbove ((chainShift k).obj X) ↔ IsBoundedAbove X :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b - k, fun n hn ↦ by simpa using hb (n + k) (by omega)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b + k, fun n hn ↦ hb (n - k) (by omega)⟩⟩

@[simp]
theorem isBoundedBelow_chainShift_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) (k : ℤ) :
    IsBoundedBelow ((chainShift k).obj X) ↔ IsBoundedBelow X :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b - k, fun n hn ↦ by simpa using hb (n + k) (by omega)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b + k, fun n hn ↦ hb (n - k) (by omega)⟩⟩

@[simp]
theorem isBounded_chainShift_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) (k : ℤ) :
    IsBounded ((chainShift k).obj X) ↔ IsBounded X := by simp [IsBounded]

/-- Every sphere complex `sphereComplex M` is bounded. -/
theorem isBounded_sphereComplex (M : ModuleCat.{u} R) : IsBounded (sphereComplex M) :=
  ⟨⟨1, fun n hn ↦ isZero_sphereComplex_X M n (by omega)⟩,
    ⟨-1, fun n hn ↦ isZero_sphereComplex_X M n (by omega)⟩⟩

/-- Every disk complex `diskComplex M` is bounded. -/
theorem isBounded_diskComplex (M : ModuleCat.{u} R) : IsBounded (diskComplex M) :=
  ⟨⟨2, fun n hn ↦ isZero_diskComplex_X M n (by omega) (by omega)⟩,
    ⟨-1, fun n hn ↦ isZero_diskComplex_X M n (by omega) (by omega)⟩⟩

/-- The class `#L` of chain complexes whose terms all belong to `L`. -/
def termwiseClass (L : ObjectProperty (ModuleCat.{u} R)) :
    ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) := fun X ↦ ∀ n : ℤ, L (X.X n)

theorem termwiseClass_def (L : ObjectProperty (ModuleCat.{u} R)) :
    termwiseClass L = fun X ↦ ∀ n : ℤ, L (X.X n) := rfl

@[simp, grind =]
theorem termwiseClass_iff {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} : termwiseClass L X ↔ ∀ n : ℤ, L (X.X n) := Iff.rfl

/-- The class `C^b(L)` of bounded chain complexes whose terms all belong to `L`. -/
def boundedTermwiseClass (L : ObjectProperty (ModuleCat.{u} R)) :
    ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) := fun X ↦ IsBounded X ∧ ∀ n : ℤ, L (X.X n)

theorem boundedTermwiseClass_def (L : ObjectProperty (ModuleCat.{u} R)) :
    boundedTermwiseClass L = fun X ↦ IsBounded X ∧ ∀ n : ℤ, L (X.X n) := rfl

@[simp, grind =]
theorem boundedTermwiseClass_iff {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    boundedTermwiseClass L X ↔ IsBounded X ∧ ∀ n : ℤ, L (X.X n) := Iff.rfl

/-- The class `C^-(L)` of bounded-below chain complexes whose terms all belong to `L`. -/
def boundedBelowTermwiseClass (L : ObjectProperty (ModuleCat.{u} R)) :
    ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  fun X ↦ IsBoundedBelow X ∧ ∀ n : ℤ, L (X.X n)

theorem boundedBelowTermwiseClass_def (L : ObjectProperty (ModuleCat.{u} R)) :
    boundedBelowTermwiseClass L = fun X ↦ IsBoundedBelow X ∧ ∀ n : ℤ, L (X.X n) := rfl

@[simp, grind =]
theorem boundedBelowTermwiseClass_iff {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    boundedBelowTermwiseClass L X ↔ IsBoundedBelow X ∧ ∀ n : ℤ, L (X.X n) := Iff.rfl

/-- The class `\widetilde{L}` of exact chain complexes whose cycle modules all belong to `L`. -/
def exactCyclesClass (L : ObjectProperty (ModuleCat.{u} R)) :
    ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  fun X ↦ X.Acyclic ∧ ∀ n : ℤ, L (X.cycles n)

theorem exactCyclesClass_def (L : ObjectProperty (ModuleCat.{u} R)) :
    exactCyclesClass L = fun X ↦ X.Acyclic ∧ ∀ n : ℤ, L (X.cycles n) := rfl

@[simp, grind =]
theorem exactCyclesClass_iff {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    exactCyclesClass L X ↔ X.Acyclic ∧ ∀ n : ℤ, L (X.cycles n) := Iff.rfl

/-- Inclusion `boundedTermwiseClass L ≤ boundedBelowTermwiseClass L`. -/
theorem boundedTermwiseClass_le_boundedBelowTermwiseClass
    (L : ObjectProperty (ModuleCat.{u} R)) :
    boundedTermwiseClass L ≤ boundedBelowTermwiseClass L := fun _ h ↦ ⟨h.1.2, h.2⟩

/-- Inclusion `boundedBelowTermwiseClass L ≤ termwiseClass L`. -/
theorem boundedBelowTermwiseClass_le_termwiseClass
    (L : ObjectProperty (ModuleCat.{u} R)) :
    boundedBelowTermwiseClass L ≤ termwiseClass L := fun _ h ↦ h.2

/-- When `L` is closed under extensions, `\widetilde{L} ≤ #L`. -/
theorem exactCyclesClass_le_termwiseClass (L : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderExtensions] : exactCyclesClass L ≤ termwiseClass L := by
  intro X ⟨hAcyc, hCyc⟩ n
  have hS := X.cyclesShortComplex_shortExact n (n - 1) (by simp) (hAcyc (n - 1))
  rw [X.cyclesShortComplex_def] at hS
  exact L.prop_X₂_of_shortExact hS (hCyc n) (hCyc (n - 1))

/-- Shifted sphere complexes of modules in `L` belong to `boundedTermwiseClass L` when `0 ∈ L`. -/
theorem sphereComplex_mem_boundedTermwiseClass {L : ObjectProperty (ModuleCat.{u} R)}
    [L.IsClosedUnderIsomorphisms] {Z₀ : ModuleCat.{u} R} (hZ₀ : IsZero Z₀) (h0 : L Z₀)
    {M : ModuleCat.{u} R} (hM : L M) (n : ℤ) :
    boundedTermwiseClass L ((chainShift n).obj (sphereComplex M)) := by
  refine ⟨(isBounded_chainShift_iff _ _).mpr (isBounded_sphereComplex M), fun i ↦ ?_⟩
  by_cases hi : i - n = 0
  · exact L.prop_of_iso (((sphereComplex M).XIsoOfEq hi).trans (sphereComplexXIsoZero M)).symm hM
  · exact L.prop_of_iso (hZ₀.iso (isZero_sphereComplex_X M (i - n) hi)) h0

/-- Shifted disk complexes of modules in `L` belong to `boundedTermwiseClass L` when `0 ∈ L`. -/
theorem diskComplex_mem_boundedTermwiseClass {L : ObjectProperty (ModuleCat.{u} R)}
    [L.IsClosedUnderIsomorphisms] {Z₀ : ModuleCat.{u} R} (hZ₀ : IsZero Z₀) (h0 : L Z₀)
    {M : ModuleCat.{u} R} (hM : L M) (n : ℤ) :
    boundedTermwiseClass L ((chainShift n).obj (diskComplex M)) := by
  refine ⟨(isBounded_chainShift_iff _ _).mpr (isBounded_diskComplex M), fun i ↦ ?_⟩
  by_cases h₁ : i - n = 1
  · exact L.prop_of_iso (((diskComplex M).XIsoOfEq h₁).trans (diskComplexXIsoOne M)).symm hM
  · by_cases h₀ : i - n = 0
    · exact L.prop_of_iso (((diskComplex M).XIsoOfEq h₀).trans (diskComplexXIsoZero M)).symm hM
    · exact L.prop_of_iso (hZ₀.iso (isZero_diskComplex_X M (i - n) h₁ h₀)) h0

/-- Shifted disk complexes of modules in `L` belong to `exactCyclesClass L` when `0 ∈ L`. -/
theorem diskComplex_mem_exactCyclesClass {L : ObjectProperty (ModuleCat.{u} R)}
    [L.IsClosedUnderIsomorphisms] {Z₀ : ModuleCat.{u} R} (hZ₀ : IsZero Z₀) (h0 : L Z₀)
    {M : ModuleCat.{u} R} (hM : L M) (n : ℤ) :
    exactCyclesClass L ((chainShift n).obj (diskComplex M)) := by
  refine ⟨(acyclic_chainShift_iff _ _).mpr (acyclic_diskComplex M), fun i ↦ ?_⟩
  by_cases hi : i = n
  · subst hi; exact L.prop_of_iso (chainShiftDiskComplexCyclesSelfIso M i).symm hM
  · exact L.prop_of_iso (hZ₀.iso (isZero_chainShift_diskComplex_cycles_of_ne M n i hi)) h0

end ChainComplexConstructors

/-! ### 3. Projective Complexes, Null-Homotopy, and Subprojectivity Pillars -/

section ProjectiveComplexes

variable {R : Type u} [Ring R]

/-- Assemble a null-homotopy `Homotopy f 0` on `ChainComplex (ModuleCat.{u} R) ℤ` from degreewise
maps `s n : M.X n ⟶ N.X (n + 1)`. -/
def mkHomotopyChainComplexInt {M N : ChainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N)
    (s : ∀ n : ℤ, M.X n ⟶ N.X (n + 1))
    (comm : ∀ n : ℤ,
      f.f (n + 1) = M.d (n + 1) n ≫ s n + s (n + 1) ≫ N.d (n + 1 + 1) (n + 1)) :
    Homotopy f 0 where
  hom i j := if hij : i + 1 = j then s i ≫ eqToHom (congrArg N.X hij) else 0
  zero i j hij := dite_eq_right (by simpa [ComplexShape.down_Rel] using hij)
  comm i := by
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, i = n + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1 + 1) (n + 1) by simp)]
    simpa using comm n

@[simp]
theorem mkHomotopyChainComplexInt_hom {M N : ChainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N)
    (s : ∀ n : ℤ, M.X n ⟶ N.X (n + 1))
    (comm : ∀ n : ℤ,
      f.f (n + 1) = M.d (n + 1) n ≫ s n + s (n + 1) ≫ N.d (n + 1 + 1) (n + 1))
    (n : ℤ) : (mkHomotopyChainComplexInt f s comm).hom n (n + 1) = s n := by
  simp [mkHomotopyChainComplexInt]

/-- Every contractible chain complex of projective modules is projective. -/
theorem projective_of_homotopy_id_zero {Q : ChainComplex (ModuleCat.{u} R) ℤ}
    (h : Homotopy (𝟙 Q) 0) (hP : ∀ n : ℤ, Projective (Q.X n)) : Projective Q where
  factors {E X} f e _ := by
    have he (j : ℤ) : Epi (e.f j) :=
      inferInstanceAs (Epi ((HomologicalComplex.eval _ _ j).map e))
    have hid : Homotopy.nullHomotopicMap h.hom = 𝟙 Q :=
      HomologicalComplex.hom_ext _ _ fun i ↦ by
        simpa [Homotopy.nullHomotopicMap] using (h.comm i).symm
    let hom' (i j : ℤ) : Q.X i ⟶ E.X j :=
      @Projective.factorThru _ _ (Q.X i) (X.X j) (E.X j) (hP i) (h.hom i j ≫ f.f j) (e.f j) (he j)
    have hfac (i j : ℤ) : hom' i j ≫ e.f j = h.hom i j ≫ f.f j :=
      @Projective.factorThru_comp _ _ (Q.X i) (X.X j) (E.X j) (hP i)
        (h.hom i j ≫ f.f j) (e.f j) (he j)
    refine ⟨Homotopy.nullHomotopicMap hom', ?_⟩
    rw [Homotopy.nullHomotopicMap_comp]
    simp only [hfac, ← Homotopy.nullHomotopicMap_comp, hid, Category.id_comp]

/-- `ChainComplex (ModuleCat.{u} R) ℤ` has enough projectives. -/
instance instEnoughProjectivesChainComplex :
    EnoughProjectives (ChainComplex (ModuleCat.{u} R) ℤ) where
  presentation L := by
    obtain ⟨Q, π, hQ, hπ, ⟨h⟩⟩ :=
      HomologicalComplex.exists_projective_contractible_epi_f
        (fun i ↦ ⟨i - 1, by simp⟩) (fun j ↦ ⟨j + 1, by simp⟩) L
    exact ⟨{ p := Q
             projective := projective_of_homotopy_id_zero h hQ
             f := π
             epi := ⟨fun _ _ hgg ↦ HomologicalComplex.hom_ext _ _ fun i ↦
               (cancel_epi (π.f i)).mp (by simpa using HomologicalComplex.congr_hom hgg i)⟩ }⟩

/-- A chain complex is projective iff it is contractible and has projective terms. -/
theorem projective_chainComplex_iff_contractible_and_projective_X
    (P : ChainComplex (ModuleCat.{u} R) ℤ) :
    Projective P ↔ Nonempty (Homotopy (𝟙 P) 0) ∧ ∀ n : ℤ, Projective (P.X n) := by
  refine ⟨fun hP ↦ ?_, fun ⟨⟨h⟩, hX⟩ ↦ projective_of_homotopy_id_zero h hX⟩
  obtain ⟨Q, π, hQX, hπ, ⟨hQ⟩⟩ :=
    HomologicalComplex.exists_projective_contractible_epi_f
      (fun i ↦ ⟨i - 1, by simp⟩) (fun j ↦ ⟨j + 1, by simp⟩) P
  have hepi : Epi π := ⟨fun _ _ hgg ↦ HomologicalComplex.hom_ext _ _ fun i ↦
    (cancel_epi (π.f i)).mp (by simpa using HomologicalComplex.congr_hom hgg i)⟩
  let s : P ⟶ Q := Projective.factorThru (𝟙 P) π
  have hs : s ≫ π = 𝟙 P := Projective.factorThru_comp (𝟙 P) π
  refine ⟨⟨(Homotopy.ofEq (by simp [← hs])).trans
    (((hQ.compLeft s).compRight π).trans (Homotopy.ofEq (by simp)))⟩, fun n ↦ ?_⟩
  have := hQX n
  exact (Retract.mk (s.f n) (π.f n) (by simpa using HomologicalComplex.congr_hom hs n)).projective

/-- A chain complex is projective iff it is exact and every cycle module is projective. -/
theorem projective_chainComplex_iff_acyclic_and_projective_cycles
    (P : ChainComplex (ModuleCat.{u} R) ℤ) :
    Projective P ↔ P.Acyclic ∧ ∀ n : ℤ, Projective (P.cycles n) := by
  rw [projective_chainComplex_iff_contractible_and_projective_X]
  refine ⟨fun ⟨⟨h⟩, hX⟩ ↦ ⟨h.acyclic, fun n ↦ ?_⟩, fun ⟨hAcyc, hZ⟩ ↦ ?_⟩
  · have := hX (n + 1); exact h.projective_cycles (i := n + 1) (j := n) (by simp)
  · have : (isProjective (ModuleCat.{u} R)).IsClosedUnderExtensions :=
      subprojDom_top (A := ModuleCat.{u} R) ▸ inferInstance
    exact ⟨hAcyc.nonempty_homotopy_id_zero_of_projective_cycles hZ,
      exactCyclesClass_le_termwiseClass (isProjective (ModuleCat.{u} R)) P ⟨hAcyc, hZ⟩⟩

/-- Equality of object properties $\mathcal{P}_{C(R)} = \widetilde{\mathcal{P}_{R\text{-Mod}}}$. -/
@[simp]
theorem isProjective_chainComplex_eq_exactCyclesClass :
    isProjective (ChainComplex (ModuleCat.{u} R) ℤ) =
      exactCyclesClass (isProjective (ModuleCat.{u} R)) := by
  ext P; exact projective_chainComplex_iff_acyclic_and_projective_cycles P

/-- For projective `P`, `(chainShift n).obj (diskComplex P)` is a projective chain complex. -/
theorem projective_chainShift_diskComplex (P : ModuleCat.{u} R) [Projective P] (n : ℤ) :
    Projective ((chainShift n).obj (diskComplex P)) :=
  projective_of_homotopy_id_zero
    ((Homotopy.ofEq ((chainShift n).map_id _).symm).trans
      ((chainShiftHomotopy (diskComplexHomotopyIdZero P) n).trans
        (Homotopy.ofEq ((chainShift n).map_zero _ _))))
    (fun i ↦ projective_diskComplex_X P (i - n))

/-- Every chain map factoring through a projective chain complex is null-homotopic. -/
theorem FactorsThroughProjective.nonempty_homotopy_zero
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} {f : M ⟶ N}
    (hf : FactorsThroughProjective f) : Nonempty (Homotopy f 0) := by
  obtain ⟨Q, hQ, β, α, rfl⟩ := hf
  obtain ⟨⟨h⟩, _⟩ := (projective_chainComplex_iff_contractible_and_projective_X Q).mp hQ
  exact ⟨(Homotopy.ofEq (by simp)).trans
    (((h.compLeft β).compRight α).trans (Homotopy.ofEq (by simp)))⟩

/-- If `M` is `N`-subprojective in `ChainComplex (ModuleCat.{u} R) ℤ`, then every `f : M ⟶ N` is
null-homotopic. -/
theorem IsSubprojective.nonempty_homotopy_zero
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hMN : IsSubprojective M N)
    (f : M ⟶ N) : Nonempty (Homotopy f 0) :=
  ((isSubprojective_iff_forall_factorsThroughProjective.mp hMN) f).nonempty_homotopy_zero

/-- Vanishing of `Hom_{K(R)}(M, N)` is equivalent to every `f : M ⟶ N` being null-homotopic. -/
theorem subsingleton_homotopyCategory_hom_iff
    (M N : ChainComplex (ModuleCat.{u} R) ℤ) :
    Subsingleton ((HomotopyCategory.quotient _ _).obj M ⟶
      (HomotopyCategory.quotient _ _).obj N) ↔
      ∀ f : M ⟶ N, Nonempty (Homotopy f 0) := by
  refine ⟨fun hsub f ↦ (HomotopyCategory.quotient_map_eq_zero_iff f).mp (hsub.elim _ 0),
    fun H ↦ subsingleton_of_forall_eq 0 fun g ↦ ?_⟩
  rw [← HomotopyCategory.quotient_map_out g]
  exact (HomotopyCategory.quotient_map_eq_zero_iff g.out).mpr (H g.out)

private lemma diskComplex_d_shift_aux (N : ModuleCat.{u} R) {a b : ℤ} (ha : a = 1) (hb : b = 0) :
    (diskComplex N).d a b =
      eqToHom (congrArg _ ha) ≫ (diskComplexXIsoOne N).hom ≫
        (diskComplexXIsoZero N).inv ≫ eqToHom (congrArg _ hb.symm) := by
  subst ha hb; simp [diskComplex_d_one_zero]

/-- Canonical chain map `M ⟶ (chainShift n).obj (diskComplex N)` extending `f₀ : M.X n ⟶ N`. -/
def liftToChainShiftDisk (M : ChainComplex (ModuleCat.{u} R) ℤ) (N : ModuleCat.{u} R)
    (n : ℤ) (f₀ : M.X n ⟶ N) : M ⟶ (chainShift n).obj (diskComplex N) where
  f k :=
    if hk1 : k = n + 1 then
      n.negOnePow •
        (M.d k n ≫ f₀ ≫ (chainShiftDiskComplexXIsoSucc N n).inv ≫
          eqToHom (by dsimp [chainShift]; rw [hk1]))
    else if hk0 : k = n then
      eqToHom (congrArg M.X hk0) ≫ f₀ ≫ (chainShiftDiskComplexXIsoSelf N n).inv ≫
        eqToHom (by dsimp [chainShift]; rw [hk0])
    else 0
  comm' i j hij := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    subst hij'
    by_cases hj1 : j + 1 = n + 1
    · have hjn : j = n := by omega
      subst hjn; have hne : j ≠ j + 1 := by omega
      rw [dite_eq_left rfl, dite_eq_right hne, dite_eq_left rfl]
      dsimp [chainShiftDiskComplexXIsoSucc, chainShiftDiskComplexXIsoSelf,
        HomologicalComplex.XIsoOfEq]
      rw [diskComplex_d_shift_aux N (by omega) (sub_self j)]
      simp [Units.smul_def, smul_smul, ← Units.val_mul]
    · rw [dite_eq_right hj1]
      by_cases hj0 : j + 1 = n
      · subst hj0
        rw [dite_eq_left rfl, dite_eq_right (by omega), dite_eq_right (by omega), comp_zero]
        dsimp [chainShift]
        rw [diskComplex_d_eq_zero_of_ne_one N (j + 1 - (j + 1)) (j - (j + 1)) (by omega),
          smul_zero, comp_zero]
      · rw [dite_eq_right hj0, zero_comp]
        by_cases hjj : j = n + 1
        · subst hjj; simp [Units.smul_def]
        · rw [dite_eq_right hjj, dite_eq_right (by omega), comp_zero]

@[simp]
theorem liftToChainShiftDisk_f_self (M : ChainComplex (ModuleCat.{u} R) ℤ) (N : ModuleCat.{u} R)
    (n : ℤ) (f₀ : M.X n ⟶ N) :
    (liftToChainShiftDisk M N n f₀).f n = f₀ ≫ (chainShiftDiskComplexXIsoSelf N n).inv := by
  have hne : n ≠ n + 1 := by omega
  change (if hk1 : n = n + 1 then _ else if hk0 : n = n then _ else 0) = _
  rw [dite_eq_right hne, dite_eq_left rfl]; simp

/-- Uniqueness of chain maps `M ⟶ (chainShift n).obj (diskComplex N)` from their degree-`n`
component. -/
theorem eq_liftToChainShiftDisk {M : ChainComplex (ModuleCat.{u} R) ℤ} {N : ModuleCat.{u} R}
    {n : ℤ} (f : M ⟶ (chainShift n).obj (diskComplex N)) :
    f = liftToChainShiftDisk M N n (f.f n ≫ (chainShiftDiskComplexXIsoSelf N n).hom) := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  by_cases hk0 : k = n
  · subst hk0; simp
  · by_cases hk1 : k = n + 1
    · subst hk1
      have hcomm := f.comm (n + 1) n
      change f.f (n + 1) = if hk1 : n + 1 = n + 1 then _ else _
      rw [dite_eq_left rfl]
      rw [chainShift_diskComplex_d_succ_self N n] at hcomm
      have hcomm' : n.negOnePow • (M.d (n + 1) n ≫ f.f n) =
          f.f (n + 1) ≫ (chainShiftDiskComplexXIsoSucc N n).hom ≫
            (chainShiftDiskComplexXIsoSelf N n).inv := by
        simpa [Units.smul_def, smul_smul, ← Units.val_mul] using
          congrArg (n.negOnePow • ·) hcomm.symm
      rw [← cancel_mono (chainShiftDiskComplexXIsoSucc N n).hom,
        ← cancel_mono (chainShiftDiskComplexXIsoSelf N n).inv]
      simpa [Units.smul_def, Category.assoc] using hcomm'.symm
    · exact (isZero_chainShift_diskComplex_X N n k hk1 hk0).eq_of_tgt _ _

/-- Canonical chain map `(chainShift n).obj (diskComplex P) ⟶ N` extending
`α₀ : P ⟶ N.X (n + 1)`. -/
def descFromChainShiftDisk (P : ModuleCat.{u} R) (N : ChainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) (α₀ : P ⟶ N.X (n + 1)) :
    (chainShift n).obj (diskComplex P) ⟶ N where
  f k :=
    if hk1 : k = n + 1 then
      eqToHom (by dsimp [chainShift]; rw [hk1]) ≫ (chainShiftDiskComplexXIsoSucc P n).hom ≫
        α₀ ≫ eqToHom (congrArg N.X hk1.symm)
    else if hk0 : k = n then
      n.negOnePow •
        (eqToHom (by dsimp [chainShift]; rw [hk0]) ≫ (chainShiftDiskComplexXIsoSelf P n).hom ≫
          α₀ ≫ N.d (n + 1) n ≫ eqToHom (congrArg N.X hk0.symm))
    else 0
  comm' i j hij := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    subst hij'
    by_cases hj1 : j + 1 = n + 1
    · have hjn : j = n := by omega
      subst hjn; have hne : j ≠ j + 1 := by omega
      rw [dite_eq_left rfl, dite_eq_right hne, dite_eq_left rfl]
      dsimp [chainShiftDiskComplexXIsoSucc, chainShiftDiskComplexXIsoSelf,
        HomologicalComplex.XIsoOfEq]
      rw [diskComplex_d_shift_aux P (by omega) (sub_self j)]
      simp [Units.smul_def, smul_smul, ← Units.val_mul]
    · rw [dite_eq_right hj1]
      by_cases hj0 : j + 1 = n
      · subst hj0
        have hne1 : j ≠ j + 1 + 1 := by omega
        have hne0 : j ≠ j + 1 := by omega
        rw [dite_eq_left rfl, dite_eq_right hne1, dite_eq_right hne0, comp_zero]
        simp [Units.smul_def]
      · rw [dite_eq_right hj0, zero_comp]
        exact (isZero_chainShift_diskComplex_X P n (j + 1) hj1 hj0).eq_of_src _ _

@[simp]
theorem descFromChainShiftDisk_f_succ (P : ModuleCat.{u} R)
    (N : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (α₀ : P ⟶ N.X (n + 1)) :
    (descFromChainShiftDisk P N n α₀).f (n + 1) =
      (chainShiftDiskComplexXIsoSucc P n).hom ≫ α₀ := by
  simp [descFromChainShiftDisk]

@[simp]
theorem descFromChainShiftDisk_f_self (P : ModuleCat.{u} R)
    (N : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (α₀ : P ⟶ N.X (n + 1)) :
    (descFromChainShiftDisk P N n α₀).f n =
      n.negOnePow • ((chainShiftDiskComplexXIsoSelf P n).hom ≫ α₀ ≫ N.d (n + 1) n) := by
  have hne : n ≠ n + 1 := by omega
  dsimp [descFromChainShiftDisk]
  rw [dite_eq_right hne, ite_eq_left rfl]; simp

/-- A chain map `f : M ⟶ N` factors through a projective chain complex iff `f` is null-homotopic
via a homotopy `h` whose components `h.hom n (n + 1)` factor through projective modules. -/
theorem factorsThroughProjective_chainComplex_iff
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} {f : M ⟶ N} :
    FactorsThroughProjective f ↔
      ∃ h : Homotopy f 0, ∀ n : ℤ, FactorsThroughProjective (h.hom n (n + 1)) := by
  refine ⟨fun ⟨Q, hQ, β, α, hβα⟩ ↦ ?_, fun ⟨h, hfac⟩ ↦ ?_⟩
  · subst hβα
    obtain ⟨⟨hQ0⟩, hQX⟩ := (projective_chainComplex_iff_contractible_and_projective_X Q).mp hQ
    let h' : Homotopy (β ≫ α) 0 :=
      (Homotopy.ofEq (by simp)).trans
        (((hQ0.compLeft β).compRight α).trans (Homotopy.ofEq (by simp)))
    exact ⟨h', fun n ↦ ⟨Q.X n, hQX n, β.f n, hQ0.hom n (n + 1) ≫ α.f (n + 1), by simp [h']⟩⟩
  · choose P hP β₀ α₀ hβα using hfac
    let D (n : ℤ) : ChainComplex (ModuleCat.{u} R) ℤ := (chainShift n).obj (diskComplex (P n))
    have hPD (n : ℤ) : Projective (D n) := @projective_chainShift_diskComplex R _ (P n) (hP n) n
    let Q : ChainComplex (ModuleCat.{u} R) ℤ := ∐ D
    have hPQ : Projective Q := Projective.of_isColimit_cofan (coproductIsCoproduct D)
    let δ (n : ℤ) : M ⟶ D n := liftToChainShiftDisk M (P n) n (n.negOnePow • β₀ n)
    let γ (n : ℤ) : D n ⟶ N := descFromChainShiftDisk (P n) N n (α₀ n)
    have hδ_zero (n k : ℤ) (h1 : k ≠ n + 1) (h0 : k ≠ n) : (δ n).f k = 0 :=
      (isZero_chainShift_diskComplex_X (P n) n k h1 h0).eq_of_tgt _ _
    let β : M ⟶ Q :=
      { f m := (δ m ≫ Sigma.ι D m).f m + (δ (m - 1) ≫ Sigma.ι D (m - 1)).f m
        comm' i j hij := by
          have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
          subst hij'; rw [show j + 1 - 1 = j by omega]
          have h1 : (δ (j - 1) ≫ Sigma.ι D (j - 1)).f (j + 1) = 0 := by
            rw [HomologicalComplex.comp_f, hδ_zero (j - 1) (j + 1) (by omega) (by omega), zero_comp]
          have h2 : (δ (j + 1) ≫ Sigma.ι D (j + 1)).f j = 0 := by
            rw [HomologicalComplex.comp_f, hδ_zero (j + 1) j (by omega) (by omega), zero_comp]
          calc
            ((δ (j + 1) ≫ Sigma.ι D (j + 1)).f (j + 1) + (δ j ≫ Sigma.ι D j).f (j + 1)) ≫
                Q.d (j + 1) j
              = (δ (j + 1) ≫ Sigma.ι D (j + 1)).f (j + 1) ≫ Q.d (j + 1) j +
                  (δ j ≫ Sigma.ι D j).f (j + 1) ≫ Q.d (j + 1) j +
                  (δ (j - 1) ≫ Sigma.ι D (j - 1)).f (j + 1) ≫ Q.d (j + 1) j := by
                rw [h1, zero_comp, add_zero, Preadditive.add_comp]
            _ = M.d (j + 1) j ≫ (δ (j + 1) ≫ Sigma.ι D (j + 1)).f j +
                  M.d (j + 1) j ≫ (δ j ≫ Sigma.ι D j).f j +
                  M.d (j + 1) j ≫ (δ (j - 1) ≫ Sigma.ι D (j - 1)).f j := by
                rw [(δ (j + 1) ≫ Sigma.ι D (j + 1)).comm (j + 1) j,
                  (δ j ≫ Sigma.ι D j).comm (j + 1) j,
                  (δ (j - 1) ≫ Sigma.ι D (j - 1)).comm (j + 1) j]
            _ = M.d (j + 1) j ≫ ((δ j ≫ Sigma.ι D j).f j +
                  (δ (j - 1) ≫ Sigma.ι D (j - 1)).f j) := by
                rw [h2, comp_zero, zero_add, Preadditive.comp_add] }
    refine ⟨Q, hPQ, β, Sigma.desc γ, HomologicalComplex.hom_ext _ _ fun m ↦ ?_⟩
    have hm1 : (δ m).f m ≫ (γ m).f m = h.hom m (m + 1) ≫ N.d (m + 1) m := by
      simp [δ, γ, Units.smul_def, smul_smul, ← Units.val_mul, ← reassoc_of% hβα m]
    have hm2 : (δ (m - 1)).f m ≫ (γ (m - 1)).f m = M.d m (m - 1) ≫ h.hom (m - 1) m := by
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show k + 1 - 1 = k by omega]
      have hδ1 : (δ k).f (k + 1) =
          M.d (k + 1) k ≫ β₀ k ≫ (chainShiftDiskComplexXIsoSucc (P k) k).inv := by
        simp [δ, liftToChainShiftDisk, Units.smul_def, smul_smul, ← Units.val_mul]
      rw [hδ1, show (γ k).f (k + 1) = (chainShiftDiskComplexXIsoSucc (P k) k).hom ≫ α₀ k from
        descFromChainShiftDisk_f_succ (P k) N k (α₀ k)]
      simp [hβα k]
    have hc := h.comm m
    rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel m (m - 1) by simp),
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (m + 1) m by simp)] at hc
    have hcomp1 : ((δ m ≫ Sigma.ι D m).f m) ≫ (Sigma.desc γ).f m = (δ m).f m ≫ (γ m).f m := by
      rw [← HomologicalComplex.comp_f, Category.assoc, Sigma.ι_comp_desc, HomologicalComplex.comp_f]
    have hcomp2 :
        ((δ (m - 1) ≫ Sigma.ι D (m - 1)).f m) ≫ (Sigma.desc γ).f m =
          (δ (m - 1)).f m ≫ (γ (m - 1)).f m := by
      rw [← HomologicalComplex.comp_f, Category.assoc, Sigma.ι_comp_desc, HomologicalComplex.comp_f]
    calc
      (β ≫ Sigma.desc γ).f m
        = ((δ m ≫ Sigma.ι D m).f m) ≫ (Sigma.desc γ).f m +
            ((δ (m - 1) ≫ Sigma.ι D (m - 1)).f m) ≫ (Sigma.desc γ).f m := by
          simp [β, Preadditive.add_comp]
      _ = (δ m).f m ≫ (γ m).f m + (δ (m - 1)).f m ≫ (γ (m - 1)).f m := by rw [hcomp1, hcomp2]
      _ = f.f m := by rw [hm1, hm2, hc, HomologicalComplex.zero_f, add_zero, add_comm]

/-- When `M.X n` is `N.X (n + 1)`-subprojective for all `n : ℤ`, `IsSubprojective M N` holds iff
every chain map `f : M ⟶ N` is null-homotopic. -/
theorem isSubprojective_chainComplex_iff_homotopy
    {M N : ChainComplex (ModuleCat.{u} R) ℤ}
    (hsub : ∀ n : ℤ, IsSubprojective (M.X n) (N.X (n + 1))) :
    IsSubprojective M N ↔ ∀ f : M ⟶ N, Nonempty (Homotopy f 0) := by
  refine ⟨fun hMN ↦ hMN.nonempty_homotopy_zero, fun H ↦ ?_⟩
  rw [isSubprojective_iff_forall_factorsThroughProjective]
  intro f; obtain ⟨h⟩ := H f
  exact factorsThroughProjective_chainComplex_iff.mpr
    ⟨h, fun n ↦ (isSubprojective_iff_forall_factorsThroughProjective.mp (hsub n)) (h.hom n (n + 1))⟩

/-- Homotopy-category formulation of `isSubprojective_chainComplex_iff_homotopy`. -/
theorem isSubprojective_chainComplex_iff_subsingleton_homotopyCategory
    {M N : ChainComplex (ModuleCat.{u} R) ℤ}
    (hsub : ∀ n : ℤ, IsSubprojective (M.X n) (N.X (n + 1))) :
    IsSubprojective M N ↔
      Subsingleton ((HomotopyCategory.quotient _ _).obj M ⟶
        (HomotopyCategory.quotient _ _).obj N) :=
  (isSubprojective_chainComplex_iff_homotopy hsub).trans
    (subsingleton_homotopyCategory_hom_iff M N).symm

/-- For any `M` and `N`, `M` is `(chainShift n).obj (diskComplex N)`-subprojective iff `M.X n` is
`N`-subprojective. -/
theorem isSubprojective_chainShift_diskComplex_right_iff
    (M : ChainComplex (ModuleCat.{u} R) ℤ) (N : ModuleCat.{u} R) (n : ℤ) :
    IsSubprojective M ((chainShift n).obj (diskComplex N)) ↔
      IsSubprojective (M.X n) N := by
  simp only [isSubprojective_iff_forall_factorsThroughProjective]
  refine ⟨fun H f₀ ↦ ?_, fun H f ↦ ?_⟩
  · obtain ⟨Q, hQ, β, α, hβα⟩ := H (liftToChainShiftDisk M N n f₀)
    obtain ⟨_, hQX⟩ := (projective_chainComplex_iff_contractible_and_projective_X Q).mp hQ
    refine ⟨Q.X n, hQX n, β.f n, α.f n ≫ (chainShiftDiskComplexXIsoSelf N n).hom, ?_⟩
    simpa [Category.assoc] using
      congrArg (· ≫ (chainShiftDiskComplexXIsoSelf N n).hom) (HomologicalComplex.congr_hom hβα n)
  · obtain ⟨P, hP, β₀, α₀, hβα⟩ := H (f.f n ≫ (chainShiftDiskComplexXIsoSelf N n).hom)
    have hPD : Projective ((chainShift n).obj (diskComplex P)) :=
      @projective_chainShift_diskComplex R _ P hP n
    refine ⟨(chainShift n).obj (diskComplex P), hPD,
      liftToChainShiftDisk M P n β₀, (chainShift n).map (diskComplexMap α₀), ?_⟩
    rw [eq_liftToChainShiftDisk (liftToChainShiftDisk M P n β₀ ≫
        (chainShift n).map (diskComplexMap α₀)),
      HomologicalComplex.comp_f, liftToChainShiftDisk_f_self, Category.assoc, Category.assoc,
      chainShift_map_diskComplexMap_f_self α₀ n, Iso.inv_hom_id_assoc, hβα,
      ← eq_liftToChainShiftDisk f]

/-- `M` is `diskComplex N`-subprojective iff `M.X 0` is `N`-subprojective. -/
theorem isSubprojective_diskComplex_right_iff
    (M : ChainComplex (ModuleCat.{u} R) ℤ) (N : ModuleCat.{u} R) :
    IsSubprojective M (diskComplex N) ↔ IsSubprojective (M.X 0) N :=
  ⟨fun h ↦ (isSubprojective_chainShift_diskComplex_right_iff M N 0).mp
    (h.of_iso_right ((chainShiftZeroIso (R := R)).symm.app (diskComplex N))),
    fun h ↦ ((isSubprojective_chainShift_diskComplex_right_iff M N 0).mpr h).of_iso_right
      ((chainShiftZeroIso (R := R)).app (diskComplex N))⟩

/-- Dual disk subprojectivity: `(chainShift n).obj (diskComplex M)` is `N`-subprojective iff `M` is
`N.X (n + 1)`-subprojective. -/
theorem isSubprojective_chainShift_diskComplex_left_iff
    (M : ModuleCat.{u} R) (N : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    IsSubprojective ((chainShift n).obj (diskComplex M)) N ↔
      IsSubprojective M (N.X (n + 1)) := by
  simp only [isSubprojective_iff_forall_factorsThroughProjective]
  refine ⟨fun H f₀ ↦ ?_, fun H f ↦ ?_⟩
  · obtain ⟨Q, hQ, β, α, hβα⟩ := H (descFromChainShiftDisk M N n f₀)
    obtain ⟨_, hQX⟩ := (projective_chainComplex_iff_contractible_and_projective_X Q).mp hQ
    refine ⟨Q.X (n + 1), hQX (n + 1),
      (chainShiftDiskComplexXIsoSucc M n).inv ≫ β.f (n + 1), α.f (n + 1), ?_⟩
    simpa [Category.assoc] using congrArg ((chainShiftDiskComplexXIsoSucc M n).inv ≫ ·)
      (HomologicalComplex.congr_hom hβα (n + 1))
  · obtain ⟨P, hP, β₀, α₀, hβα⟩ := H ((chainShiftDiskComplexXIsoSucc M n).inv ≫ f.f (n + 1))
    have hPD : Projective ((chainShift n).obj (diskComplex P)) :=
      @projective_chainShift_diskComplex R _ P hP n
    refine ⟨(chainShift n).obj (diskComplex P), hPD,
      (chainShift n).map (diskComplexMap β₀), descFromChainShiftDisk P N n α₀, ?_⟩
    refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
    by_cases hk1 : k = n + 1
    · subst hk1
      rw [HomologicalComplex.comp_f, descFromChainShiftDisk_f_succ, ← Category.assoc,
        chainShift_map_diskComplexMap_f_succ β₀ n, Category.assoc, hβα, Iso.hom_inv_id_assoc]
    · by_cases hk0 : k = n
      · subst hk0
        have hf0 : f.f k = k.negOnePow •
            ((chainShiftDiskComplexXIsoSelf M k).hom ≫
              (chainShiftDiskComplexXIsoSucc M k).inv ≫ f.f (k + 1) ≫ N.d (k + 1) k) := by
          have hc := f.comm (k + 1) k
          rw [chainShift_diskComplex_d_succ_self M k] at hc
          have hc' := congrArg ((chainShiftDiskComplexXIsoSelf M k).hom ≫
            (chainShiftDiskComplexXIsoSucc M k).inv ≫ ·) (congrArg (k.negOnePow • ·) hc.symm)
          simpa [Units.smul_def, smul_smul, ← Units.val_mul, Category.assoc] using hc'
        rw [HomologicalComplex.comp_f, descFromChainShiftDisk_f_self, Units.smul_def,
          Preadditive.comp_zsmul, ← Category.assoc, ← Category.assoc,
          chainShift_map_diskComplexMap_f_self β₀ k, Category.assoc,
          Category.assoc, reassoc_of% hβα, ← Units.smul_def, ← hf0]
      · exact (isZero_chainShift_diskComplex_X M n k hk1 hk0).eq_of_src _ _

/-- If `(chainShift n).obj (sphereComplex L)` is `N`-subprojective, then `L` is
`N.cycles n`-subprojective. -/
theorem isSubprojective_cycles_of_chainShift_sphereComplex
    {L : ModuleCat.{u} R} {N : ChainComplex (ModuleCat.{u} R) ℤ} {n : ℤ}
    (h : IsSubprojective ((chainShift n).obj (sphereComplex L)) N) :
    IsSubprojective L (N.cycles n) := by
  rw [isSubprojective_iff_forall_factorsThroughProjective]
  intro φ
  let gSingle : (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).obj L ⟶ N :=
    HomologicalComplex.mkHomFromSingle (φ ≫ N.iCycles n) fun j hj ↦ by
      have hj' : j = n - 1 := by simp only [ComplexShape.down_Rel] at hj; omega
      subst hj'; simp
  let g : (chainShift n).obj (sphereComplex L) ⟶ N :=
    (chainShiftSphereComplexIso L n).hom ≫ gSingle
  obtain ⟨Q, hQ, β, α, hβα⟩ := (isSubprojective_iff_forall_factorsThroughProjective.mp h) g
  obtain ⟨_, hQZ⟩ := (projective_chainComplex_iff_acyclic_and_projective_cycles Q).mp hQ
  let eL : ((chainShift n).obj (sphereComplex L)).X n ≅ L :=
    (sphereComplex L).XIsoOfEq (sub_self n) ≪≫ sphereComplexXIsoZero L
  have heL_d : eL.inv ≫ ((chainShift n).obj (sphereComplex L)).d n (n - 1) = 0 := by simp
  let ιL : L ⟶ ((chainShift n).obj (sphereComplex L)).cycles n :=
    ((chainShift n).obj (sphereComplex L)).liftCycles eL.inv (n - 1) (by simp) heL_d
  refine ⟨Q.cycles n, hQZ n, ιL ≫ HomologicalComplex.cyclesMap β n,
    HomologicalComplex.cyclesMap α n, ?_⟩
  rw [Category.assoc, ← HomologicalComplex.cyclesMap_comp, hβα, ← cancel_mono (N.iCycles n)]
  have hι : ιL ≫ ((chainShift n).obj (sphereComplex L)).iCycles n = eL.inv :=
    ((chainShift n).obj (sphereComplex L)).liftCycles_i _ _ _ _
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc ιL, hι]
  dsimp [eL, g, gSingle, chainShiftSphereComplexIso]
  rw [dite_eq_left rfl]; simp

/-- When `N` is exact at `n`, `(chainShift n).obj (sphereComplex L)` is `N`-subprojective iff `L`
is `N.cycles n`-subprojective. -/
theorem isSubprojective_chainShift_sphereComplex_iff
    {L : ModuleCat.{u} R} {N : ChainComplex (ModuleCat.{u} R) ℤ} {n : ℤ}
    (hN : N.ExactAt n) :
    IsSubprojective ((chainShift n).obj (sphereComplex L)) N ↔
      IsSubprojective L (N.cycles n) := by
  refine ⟨isSubprojective_cycles_of_chainShift_sphereComplex, fun hL ↦ ?_⟩
  rw [isSubprojective_iff_forall_factorsThroughProjective]
  intro g
  let eL : ((chainShift n).obj (sphereComplex L)).X n ≅ L :=
    (sphereComplex L).XIsoOfEq (sub_self n) ≪≫ sphereComplexXIsoZero L
  have hg_d : (eL.inv ≫ g.f n) ≫ N.d n (n - 1) = 0 := by
    rw [Category.assoc, g.comm n (n - 1)]; simp
  let ψ : L ⟶ N.cycles n := N.liftCycles (eL.inv ≫ g.f n) (n - 1) (by simp) hg_d
  obtain ⟨P, hP, β₀, α₀, hψ⟩ := (isSubprojective_iff_forall_factorsThroughProjective.mp hL) ψ
  have hepi : Epi (N.toCycles (n + 1) n) := HomologicalComplex.epi_toCycles_of_exactAt hN (by simp)
  let α₁ : P ⟶ N.X (n + 1) := @Projective.factorThru _ _ P _ _ hP α₀ (N.toCycles (n + 1) n) hepi
  have hα₁ : α₁ ≫ N.toCycles (n + 1) n = α₀ :=
    @Projective.factorThru_comp _ _ P _ _ hP α₀ (N.toCycles (n + 1) n) hepi
  let s (k : ℤ) : ((chainShift n).obj (sphereComplex L)).X k ⟶ N.X (k + 1) :=
    if hk : k = n then
      eqToHom (by dsimp [chainShift]; rw [hk]) ≫ eL.hom ≫ β₀ ≫ α₁ ≫
        eqToHom (congrArg N.X (congrArg (· + 1) hk.symm))
    else 0
  have hcomm : ∀ k : ℤ, g.f (k + 1) =
      ((chainShift n).obj (sphereComplex L)).d (k + 1) k ≫ s k +
        s (k + 1) ≫ N.d (k + 1 + 1) (k + 1) := fun k ↦ by
    by_cases hk : k + 1 = n
    · subst hk; have hne : k ≠ k + 1 := by omega
      simp only [s, dite_eq_right hne, dite_eq_left rfl, comp_zero, zero_add, eqToHom_refl,
        Category.id_comp, Category.comp_id, Category.assoc]
      have hd : α₁ ≫ N.d (k + 1 + 1) (k + 1) = α₀ ≫ N.iCycles (k + 1) := by
        rw [← N.toCycles_i (k + 1 + 1) (k + 1), ← Category.assoc, hα₁]
      rw [hd, ← Category.assoc β₀, hψ]; simp [ψ]
    · exact (isZero_sphereComplex_X L (k + 1 - n) (sub_ne_zero.mpr hk)).eq_of_src _ _
  refine factorsThroughProjective_chainComplex_iff.mpr
    ⟨mkHomotopyChainComplexInt g s hcomm, fun k ↦ ?_⟩
  rw [mkHomotopyChainComplexInt_hom]
  by_cases hk : k = n
  · subst hk; exact ⟨P, hP, eL.hom ≫ β₀, α₁, by simp [s]⟩
  · exact ⟨ModuleCat.of R PUnit,
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)).projective, 0, 0,
      by simp [s, dite_eq_right hk]⟩

/-- `N.ExactAt n` holds iff `(chainShift n).obj (sphereComplex (ModuleCat.of R R))` is
`N`-subprojective. -/
theorem exactAt_iff_isSubprojective_sphereComplex_self
    (N : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    N.ExactAt n ↔
      IsSubprojective ((chainShift n).obj (sphereComplex (ModuleCat.of R R))) N := by
  refine ⟨fun hN ↦ (isSubprojective_chainShift_sphereComplex_iff hN).mpr
    (Projective.isSubprojective _), fun hsub ↦ ?_⟩
  rw [N.exactAt_iff' (n + 1) n (n - 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g]
  intro x hx
  let φ₀ : ModuleCat.of R R ⟶ N.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton R (N.X n) x)
  have hφ₀ : φ₀ ≫ N.d n (n - 1) = 0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      change (N.d n (n - 1)).hom (r • x) = 0
      rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero]
  let gSingle :
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).obj
        (ModuleCat.of R R) ⟶ N :=
    HomologicalComplex.mkHomFromSingle φ₀ fun j hj ↦ by
      have hj' : j = n - 1 := by simp only [ComplexShape.down_Rel] at hj; omega
      subst hj'; exact hφ₀
  let g : (chainShift n).obj (sphereComplex (ModuleCat.of R R)) ⟶ N :=
    (chainShiftSphereComplexIso (ModuleCat.of R R) n).hom ≫ gSingle
  obtain ⟨h⟩ := hsub.nonempty_homotopy_zero g
  have hc := h.comm n
  rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
    prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)] at hc
  have hd0 : ((chainShift n).obj (sphereComplex (ModuleCat.of R R))).d n (n - 1) = 0 := by simp
  rw [hd0, zero_comp, zero_add, HomologicalComplex.zero_f, add_zero] at hc
  let eR : ((chainShift n).obj (sphereComplex (ModuleCat.of R R))).X n ≅ ModuleCat.of R R :=
    (sphereComplex (ModuleCat.of R R)).XIsoOfEq (sub_self n) ≪≫
      sphereComplexXIsoZero (ModuleCat.of R R)
  have hgf : eR.inv ≫ g.f n = φ₀ := by
    dsimp [eR, g, gSingle, chainShiftSphereComplexIso]
    rw [dite_eq_left rfl]; simp
  refine ⟨(eR.inv ≫ h.hom n (n + 1)).hom (1 : R), ?_⟩
  change ((eR.inv ≫ h.hom n (n + 1)) ≫ N.d (n + 1) n).hom (1 : R) = x
  rw [Category.assoc, ← hc, hgf]; simp [φ₀]

/-- `N` is exact (acyclic) iff `(chainShift n).obj (sphereComplex (ModuleCat.of R R))` is
`N`-subprojective for all `n : ℤ`. -/
theorem acyclic_iff_forall_isSubprojective_sphereComplex_self
    (N : ChainComplex (ModuleCat.{u} R) ℤ) :
    N.Acyclic ↔
      ∀ n : ℤ, IsSubprojective ((chainShift n).obj (sphereComplex (ModuleCat.of R R))) N :=
  forall_congr' (exactAt_iff_isSubprojective_sphereComplex_self N)

end ProjectiveComplexes

end Papers.arxiv_2203_01067
