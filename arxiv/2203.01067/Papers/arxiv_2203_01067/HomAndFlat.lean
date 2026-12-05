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
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Papers.arxiv_2203_01067.Foundations
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Homology.Homotopy

/-!
# Graded `Hom` Complexes, Null-Homotopy Factorization, DG-Classes, and Flat Modules

Over an associative ring with unit `R` (without commutativity assumptions unless explicitly stated),
we formalize under standard Lean axioms:

1. **Functorial `Hom`-exactness and the graded `Hom` complex**: covariant and contravariant
   `Hom`-exactness (`IsCovariantHomExact`, `IsContravariantHomExact`), the graded abelian-group
   chain complex `homBullet X Y` ($\mathrm{Hom}^\bullet(X, Y)$), cycle and homology equivalences
   with shifted chain maps and homotopy-category morphisms (`homBulletCyclesEquivHomShiftLeft`,
   `homBulletCyclesEquivHomShiftRight`, `homBulletHomologyEquivHomotopyHomShiftLeft`,
   `homBulletHomologyEquivHomotopyHomShiftRight`), the left-exact functor `homBulletFunctor X`
   (`PreservesFiniteLimits (homBulletFunctor X)`), exactness/acyclicity criteria, and `dgClass`
   ($dg\widetilde{\mathcal{L}}$).
2. **Null-homotopy factorization through module classes**: `FactorsThroughClass` and coherent
   degreewise null-homotopy constructions for bounded-above targets
   (`exists_homotopy_factorsThroughClass_of_isBoundedAbove`) and bounded-below sources
   (`exists_homotopy_factorsThroughClass_of_isBoundedBelow`).
3. **Flat and finitely presented modules**: `flatModules`, `fpModules`, `subprojDom_fpModules`
   (${\underline{\mathfrak{Pr}}}_{R\text{-Mod}}^{-1}(\mathcal{FP}) = \mathcal{F}$), and
   `flatComplexes` ($\widetilde{\mathcal{F}}$).

## Main declarations

- `Papers.arxiv_2203_01067.IsCovariantHomExact`,
  `Papers.arxiv_2203_01067.IsContravariantHomExact`,
  `Papers.arxiv_2203_01067.homBullet`,
  `Papers.arxiv_2203_01067.homBulletCyclesEquivHomShiftLeft`,
  `Papers.arxiv_2203_01067.homBulletCyclesEquivHomShiftRight`,
  `Papers.arxiv_2203_01067.homBulletHomologyEquivHomotopyHomShiftLeft`,
  `Papers.arxiv_2203_01067.homBulletHomologyEquivHomotopyHomShiftRight`,
  `Papers.arxiv_2203_01067.homBulletFunctor`,
  `Papers.arxiv_2203_01067.instPreservesFiniteLimitsHomBulletFunctor`,
  `Papers.arxiv_2203_01067.homBullet_exactAt_iff_homotopy_shiftLeft`,
  `Papers.arxiv_2203_01067.homBullet_acyclic_iff`,
  `Papers.arxiv_2203_01067.dgClass`.
- `Papers.arxiv_2203_01067.FactorsThroughClass`,
  `Papers.arxiv_2203_01067.exists_homotopy_factorsThroughClass_of_isBoundedAbove`,
  `Papers.arxiv_2203_01067.exists_homotopy_factorsThroughClass_of_isBoundedAbove'`,
  `Papers.arxiv_2203_01067.exists_homotopy_factorsThroughClass_of_isBoundedBelow`.
- `Papers.arxiv_2203_01067.flatModules`,
  `Papers.arxiv_2203_01067.fpModules`,
  `Papers.arxiv_2203_01067.subprojDom_fpModules`,
  `Papers.arxiv_2203_01067.flatComplexes`.

## Source correspondence

- `main.tex` (`arXiv:2203.01067v1`), Section 1 (Introduction, lines
  126, 134, 142, 154), Section 2 (Lemma 2.1, lines 196–208; Lemma 2.5, lines 245–261), and Section
  3 (lines 370–386).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace Papers.arxiv_2203_01067

universe u

/-! ### 1. Functorial `Hom`-Exactness, `homBullet`, and `dgClass` -/

section HomBulletAndDgClass

variable {R : Type u} [Ring R]

/-- A chain complex `X` is `Hom_R(L, -)`-exact if applying `preadditiveCoyoneda.obj (op G)` yields
an exact complex of abelian groups for every `G` satisfying `L G`. -/
def IsCovariantHomExact (L : ObjectProperty (ModuleCat.{u} R))
    (X : ChainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  ∀ ⦃G : ModuleCat.{u} R⦄, L G →
    (((preadditiveCoyoneda.obj (op G)).mapHomologicalComplex (ComplexShape.down ℤ)).obj X).Acyclic

theorem isCovariantHomExact_def (L : ObjectProperty (ModuleCat.{u} R))
    (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    IsCovariantHomExact L X =
      (∀ ⦃G : ModuleCat.{u} R⦄, L G →
        (((preadditiveCoyoneda.obj (op G)).mapHomologicalComplex
          (ComplexShape.down ℤ)).obj X).Acyclic) := rfl

/-- Elementwise characterization of `IsCovariantHomExact`: every `f : G ⟶ X.X n` with
`f ≫ X.d n (n - 1) = 0` lifts along `X.d (n + 1) n`. -/
theorem isCovariantHomExact_iff_lifts {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsCovariantHomExact L X ↔
      ∀ ⦃G : ModuleCat.{u} R⦄, L G → ∀ (n : ℤ) (f : G ⟶ X.X n),
        f ≫ X.d n (n - 1) = 0 → ∃ g : G ⟶ X.X (n + 1), g ≫ X.d (n + 1) n = f := by
  refine ⟨fun H G hG n f hf ↦ ?_, fun H G hG n ↦ ?_⟩
  · have hex := H hG n
    rw [HomologicalComplex.exactAt_iff' _ (n + 1) n (n - 1) (by simp) (by simp),
      ShortComplex.ab_exact_iff] at hex
    exact hex f hf
  · rw [HomologicalComplex.exactAt_iff' _ (n + 1) n (n - 1) (by simp) (by simp),
      ShortComplex.ab_exact_iff]
    exact fun f hf ↦ H hG n f hf

/-- Cycle-lifting form of `IsCovariantHomExact`: every `α : G ⟶ X.cycles n` lifts along
`X.toCycles (n + 1) n`. -/
theorem IsCovariantHomExact.exists_lift_toCycles {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} (hX : IsCovariantHomExact L X)
    {G : ModuleCat.{u} R} (hG : L G) (n : ℤ) (α : G ⟶ X.cycles n) :
    ∃ γ : G ⟶ X.X (n + 1), γ ≫ X.toCycles (n + 1) n = α := by
  obtain ⟨γ, hγ⟩ := (isCovariantHomExact_iff_lifts.mp hX) hG n (α ≫ X.iCycles n) (by simp)
  exact ⟨γ, (cancel_mono (X.iCycles n)).mp (by rw [Category.assoc, X.toCycles_i, hγ])⟩

/-- Every exact chain complex `X` is `Hom_R(isProjective, -)`-exact. -/
theorem isCovariantHomExact_isProjective_of_acyclic {X : ChainComplex (ModuleCat.{u} R) ℤ}
    (hX : X.Acyclic) : IsCovariantHomExact (isProjective (ModuleCat.{u} R)) X := by
  rw [isCovariantHomExact_iff_lifts]
  intro P hP n f hf
  have hepi : Epi (X.toCycles (n + 1) n) :=
    HomologicalComplex.epi_toCycles_of_exactAt (hX n) (by simp)
  let α : P ⟶ X.cycles n := X.liftCycles f (n - 1) (by simp) hf
  refine ⟨@Projective.factorThru _ _ P _ _ hP α (X.toCycles (n + 1) n) hepi, ?_⟩
  rw [← X.toCycles_i (n + 1) n, ← Category.assoc,
    @Projective.factorThru_comp _ _ P _ _ hP α (X.toCycles (n + 1) n) hepi, X.liftCycles_i]

/-- A chain complex `X` is `Hom_R(-, L)`-exact if applying `preadditiveYoneda.obj G` to `X.op`
yields an exact cochain complex of abelian groups for every `G` satisfying `L G`. -/
def IsContravariantHomExact (L : ObjectProperty (ModuleCat.{u} R))
    (X : ChainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  ∀ ⦃G : ModuleCat.{u} R⦄, L G →
    (((preadditiveYoneda.obj G).mapHomologicalComplex (ComplexShape.down ℤ).symm).obj X.op).Acyclic

theorem isContravariantHomExact_def (L : ObjectProperty (ModuleCat.{u} R))
    (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    IsContravariantHomExact L X =
      (∀ ⦃G : ModuleCat.{u} R⦄, L G →
        (((preadditiveYoneda.obj G).mapHomologicalComplex
          (ComplexShape.down ℤ).symm).obj X.op).Acyclic) := rfl

/-- Elementwise characterization of `IsContravariantHomExact`: every `f : X.X n ⟶ G` with
`X.d (n + 1) n ≫ f = 0` extends along `X.d n (n - 1)`. -/
theorem isContravariantHomExact_iff_extensions {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    IsContravariantHomExact L X ↔
      ∀ ⦃G : ModuleCat.{u} R⦄, L G → ∀ (n : ℤ) (f : X.X n ⟶ G),
        X.d (n + 1) n ≫ f = 0 → ∃ g : X.X (n - 1) ⟶ G, X.d n (n - 1) ≫ g = f := by
  refine ⟨fun H G hG n f hf ↦ ?_, fun H G hG n ↦ ?_⟩
  · have hex := H hG n
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
        (ComplexShape.prev_eq' _ (by simp))
        (ComplexShape.next_eq' _ (by simp)),
      ShortComplex.ab_exact_iff] at hex
    exact hex f hf
  · rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
        (ComplexShape.prev_eq' _ (by simp))
        (ComplexShape.next_eq' _ (by simp)),
      ShortComplex.ab_exact_iff]
    exact fun f hf ↦ H hG n f hf

/-- Cycle-extension form of `IsContravariantHomExact`: when `X` is acyclic, every
`β : X.cycles (n - 1) ⟶ G` extends along `X.iCycles (n - 1)`. -/
theorem IsContravariantHomExact.exists_ext_iCycles {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} (hAcyc : X.Acyclic)
    (hX : IsContravariantHomExact L X) {G : ModuleCat.{u} R} (hG : L G) (n : ℤ)
    (β : X.cycles (n - 1) ⟶ G) :
    ∃ γ : X.X (n - 1) ⟶ G, X.iCycles (n - 1) ≫ γ = β := by
  have hepi : Epi (X.toCycles n (n - 1)) :=
    HomologicalComplex.epi_toCycles_of_exactAt (hAcyc (n - 1)) (by simp)
  have hzero : X.d (n + 1) n ≫ X.toCycles n (n - 1) ≫ β = 0 := by
    have hd : X.d (n + 1) n ≫ X.toCycles n (n - 1) = 0 :=
      (cancel_mono (X.iCycles (n - 1))).mp (by simp)
    rw [← Category.assoc, hd, zero_comp]
  obtain ⟨γ, hγ⟩ := (isContravariantHomExact_iff_extensions.mp hX) hG n
    (X.toCycles n (n - 1) ≫ β) hzero
  refine ⟨γ, (cancel_epi (X.toCycles n (n - 1))).mp ?_⟩
  rwa [← Category.assoc, X.toCycles_i]

/-- Type-level abbreviation for the degree-`n` graded Hom group `∏ i : ℤ, (X.X i ⟶ Y.X (i + n))`. -/
abbrev HomBulletTerm (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) : Type u :=
  ∀ i : ℤ, X.X i ⟶ Y.X (i + n)

/-- Differential `d_n` on `HomBulletTerm X Y n` sending `ψ` to
`fun i ↦ ψ i ≫ Y.d (i + n) (i + m) - (-1)^n • (X.d i (i - 1) ≫ ψ (i - 1))` when `m + 1 = n`. -/
def homBulletD (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n m : ℤ) :
    AddCommGrpCat.of (HomBulletTerm X Y n) ⟶ AddCommGrpCat.of (HomBulletTerm X Y m) :=
  if hnm : m + 1 = n then
    AddCommGrpCat.ofHom
      { toFun ψ i :=
          ψ i ≫ Y.d (i + n) (i + m) -
            n.negOnePow •
              (X.d i (i - 1) ≫ ψ (i - 1) ≫ eqToHom (congrArg Y.X (by omega)))
        map_zero' := by ext i; simp
        map_add' ψ₁ ψ₂ := by
          ext i; simp [Preadditive.add_comp, Preadditive.comp_add, smul_add, add_sub_add_comm] }
  else 0

/-- The graded `Hom` chain complex $\mathrm{Hom}^\bullet(X, Y)$ of abelian groups. -/
def homBullet (X Y : ChainComplex (ModuleCat.{u} R) ℤ) : ChainComplex AddCommGrpCat.{u} ℤ where
  X n := AddCommGrpCat.of (HomBulletTerm X Y n)
  d n m := homBulletD X Y n m
  shape n m hnm := dite_eq_right (by simpa [ComplexShape.down_Rel] using hnm)
  d_comp_d' n m k hnm hmk := by
    have h1 : m + 1 = n := by simpa [ComplexShape.down_Rel] using hnm
    have h2 : k + 1 = m := by simpa [ComplexShape.down_Rel] using hmk
    refine AddCommGrpCat.ext fun (ψ : HomBulletTerm X Y n) ↦ funext fun i ↦ ?_
    dsimp [homBulletD]
    rw [dite_eq_left h1, dite_eq_left h2]
    change
      (ψ i ≫ Y.d (i + n) (i + m) -
          n.negOnePow • (X.d i (i - 1) ≫ ψ (i - 1) ≫ eqToHom (congrArg Y.X (by omega)))) ≫
        Y.d (i + m) (i + k) -
      m.negOnePow •
        (X.d i (i - 1) ≫
          (ψ (i - 1) ≫ Y.d (i - 1 + n) (i - 1 + m) -
            n.negOnePow •
              (X.d (i - 1) (i - 1 - 1) ≫ ψ (i - 1 - 1) ≫ eqToHom (congrArg Y.X (by omega)))) ≫
          eqToHom (congrArg Y.X (by omega))) = 0
    have hyd : ∀ {a b c : ℤ} (hab : a = b),
        Y.d c a ≫ eqToHom (congrArg Y.X hab) = Y.d c b := by rintro _ _ _ rfl; simp
    have hyeq : ∀ {a b : ℤ} (hab : a = b) (g : X.X (i - 1) ⟶ Y.X a),
        g ≫ eqToHom (congrArg Y.X hab) ≫ Y.d b (i + k) = g ≫ Y.d a (i + k) := by
      rintro _ _ rfl _; simp
    have hsign : m.negOnePow = -n.negOnePow := by
      rw [h1.symm, Int.negOnePow_succ, neg_neg]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      HomologicalComplex.d_comp_d, comp_zero, zero_sub, Units.smul_def, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, HomologicalComplex.d_comp_d_assoc, zero_comp, smul_zero, sub_zero]
    rw [hyeq (by omega) (ψ (i - 1)), hyd (by omega), hsign]
    simp

/-- A degree-`n` element `ψ : (homBullet X Y).X n` is a cycle iff `ψ` defines a chain map
`X ⟶ (chainShift (-n)).obj Y`. -/
theorem homBullet_mem_ker_iff (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (ψ : HomBulletTerm X Y n) :
    ((homBullet X Y).d n (n - 1)).hom ψ = 0 ↔
      ∀ i : ℤ,
        (ψ i ≫ eqToHom (congrArg Y.X (by omega))) ≫ ((chainShift (-n)).obj Y).d i (i - 1) =
          X.d i (i - 1) ≫ ψ (i - 1) ≫ eqToHom (congrArg Y.X (by omega)) := by
  have hrel : n - 1 + 1 = n := by omega
  have hd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
      eqToHom (congrArg Y.X ha) ≫ Y.d a₂ b₂ =
        Y.d a₁ b₁ ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ _ _ rfl rfl; simp
  change (homBulletD X Y n (n - 1)).hom ψ = 0 ↔ _
  dsimp [homBulletD]
  rw [dite_eq_left hrel]
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi : ψ i ≫ Y.d (i + n) (i + (n - 1)) -
        n.negOnePow • (X.d i (i - 1) ≫ ψ (i - 1) ≫ eqToHom (congrArg Y.X (by omega))) = 0 :=
      congrFun h i
    have hi' := sub_eq_zero.mp hi
    rw [Units.smul_def, Preadditive.comp_zsmul, Category.assoc,
      hd (by omega : i + n = i - -n) (by omega : i + (n - 1) = i - 1 - -n),
      ← Category.assoc, hi']
    simp [Units.smul_def, smul_smul, ← Units.val_mul]
  · change ψ i ≫ Y.d (i + n) (i + (n - 1)) -
        n.negOnePow • (X.d i (i - 1) ≫ ψ (i - 1) ≫ eqToHom (congrArg Y.X (by omega))) = 0
    have hi := h i
    rw [Units.smul_def, Preadditive.comp_zsmul, Category.assoc,
      hd (by omega : i + n = i - -n) (by omega : i + (n - 1) = i - 1 - -n)] at hi
    have hi1 := congrArg (· ≫ eqToHom (congrArg Y.X (by omega : i - 1 - -n = i + (n - 1)))) hi
    simp only [Preadditive.zsmul_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id] at hi1
    have hi2 := congrArg (n.negOnePow • ·) hi1
    rw [Int.negOnePow_neg, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul] at hi2
    exact sub_eq_zero.mpr hi2

/-- Additive equivalence between cycles of `homBullet X Y` in degree `n` and chain maps
`X ⟶ (chainShift (-n)).obj Y`. -/
def homBulletCyclesEquivHomShiftRight (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    AddMonoidHom.ker ((homBullet X Y).d n (n - 1)).hom ≃+
      (X ⟶ (chainShift (-n)).obj Y) where
  toFun ψ :=
    { f i := (ψ.1 : HomBulletTerm X Y n) i ≫ eqToHom (congrArg Y.X (by omega))
      comm' i j hij := by
        have hij' : j = i - 1 := by simp only [ComplexShape.down_Rel] at hij; omega
        subst hij'
        exact (homBullet_mem_ker_iff X Y n ψ.1).mp ψ.2 i }
  invFun f :=
    ⟨(fun i ↦ f.f i ≫ eqToHom (congrArg Y.X (by omega)) : HomBulletTerm X Y n),
      (homBullet_mem_ker_iff X Y n _).mpr fun i ↦ by
        simpa [Category.assoc] using f.comm i (i - 1)⟩
  left_inv ψ := Subtype.ext <| funext fun i ↦ by simp
  right_inv f := HomologicalComplex.hom_ext _ _ fun i ↦ by simp
  map_add' ψ₁ ψ₂ := HomologicalComplex.hom_ext _ _ fun i ↦ by
    change ((ψ₁.1 : HomBulletTerm X Y n) i + (ψ₂.1 : HomBulletTerm X Y n) i) ≫ _ = _
    simp [Preadditive.add_comp]

/-- A degree-`n` cycle `ψ` of `homBullet X Y` is a boundary iff the corresponding chain map
`homBulletCyclesEquivHomShiftRight X Y n ψ : X ⟶ (chainShift (-n)).obj Y` is null-homotopic. -/
theorem homBullet_mem_range_d_iff_homotopy_shiftRight
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (ψ : AddMonoidHom.ker ((homBullet X Y).d n (n - 1)).hom) :
    (∃ σ : HomBulletTerm X Y (n + 1), ((homBullet X Y).d (n + 1) n).hom σ = ψ.1) ↔
      Nonempty (Homotopy (homBulletCyclesEquivHomShiftRight X Y n ψ) 0) := by
  have hrel : n + 1 = n + 1 := rfl
  have hd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
      eqToHom (congrArg Y.X ha) ≫ Y.d a₂ b₂ =
        Y.d a₁ b₁ ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ _ _ rfl rfl; simp
  let f : X ⟶ (chainShift (-n)).obj Y := homBulletCyclesEquivHomShiftRight X Y n ψ
  refine ⟨fun ⟨σ', hσ⟩ ↦ ?_, fun ⟨h⟩ ↦ ?_⟩
  · let s (k : ℤ) : X.X k ⟶ ((chainShift (-n)).obj Y).X (k + 1) :=
      (-n).negOnePow • (σ' k ≫ eqToHom (congrArg Y.X (by omega)))
    refine ⟨mkHomotopyChainComplexInt f s fun k ↦ ?_⟩
    have hk :
        σ' (k + 1) ≫ Y.d (k + 1 + (n + 1)) (k + 1 + n) -
          (n + 1).negOnePow • (X.d (k + 1) (k + 1 - 1) ≫ σ' (k + 1 - 1) ≫
            eqToHom (congrArg Y.X (by omega))) =
          (ψ.1 : HomBulletTerm X Y n) (k + 1) := by
      have hk0 := congrFun hσ (k + 1)
      change ((homBulletD X Y (n + 1) n).hom σ') (k + 1) = _ at hk0
      dsimp [homBulletD] at hk0
      rwa [dite_eq_left hrel] at hk0
    have hk' := congrArg (· ≫ eqToHom (congrArg Y.X (by omega : k + 1 + n = k + 1 - -n))) hk.symm
    simp only [Category.assoc, Preadditive.sub_comp, Units.smul_def, Preadditive.zsmul_comp] at hk'
    change f.f (k + 1) = _
    dsimp only [f, homBulletCyclesEquivHomShiftRight, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hk']
    dsimp only [s, chainShift_obj_d]
    have hσeq : ∀ {a b : ℤ} (hab : a = b) (hb : b + (n + 1) = k + 1 - -n),
        X.d (k + 1) a ≫ σ' a ≫ eqToHom (congrArg Y.X (by omega : a + (n + 1) = k + 1 - -n)) =
          X.d (k + 1) b ≫ σ' b ≫ eqToHom (congrArg Y.X hb) := by
      rintro _ _ rfl _; rfl
    simp only [eqToHom_trans]
    rw [hσeq (by omega : k + 1 - 1 = k) (by omega)]
    simp only [Int.negOnePow_neg, Int.negOnePow_succ, Units.val_neg, Units.smul_def,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      hd (by omega : k + 1 + (n + 1) = k + 1 + 1 - -n) (by omega : k + 1 + n = k + 1 - -n),
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, sub_neg_eq_add,
      neg_smul]
    exact add_comm _ _
  · let σ : HomBulletTerm X Y (n + 1) := fun i ↦
      n.negOnePow • (h.hom i (i + 1) ≫ eqToHom (congrArg Y.X (by omega)))
    refine ⟨σ, funext fun i ↦ ?_⟩
    change ((homBulletD X Y (n + 1) n).hom σ) i = (ψ.1 : HomBulletTerm X Y n) i
    dsimp [homBulletD]
    rw [dite_eq_left hrel]
    dsimp
    have hc := h.comm i
    rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (i + 1) i by simp),
      HomologicalComplex.zero_f, add_zero] at hc
    have hc' := congrArg (· ≫ eqToHom (congrArg Y.X (by omega : i - -n = i + n))) hc
    dsimp only [f, homBulletCyclesEquivHomShiftRight, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      chainShift_obj_d] at hc'
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Int.negOnePow_neg] at hc'
    rw [hc']
    dsimp only [σ]
    have hheq : ∀ {a b : ℤ} (hab : a = b) (hb : b - -n = i + n),
        h.hom (i - 1) a ≫ eqToHom (congrArg Y.X (by omega : a - -n = i + n)) =
          h.hom (i - 1) b ≫ eqToHom (congrArg Y.X hb) := by
      rintro _ _ rfl _; rfl
    have ht1 : eqToHom (congrArg Y.X (by omega : i + 1 - -n = i + (n + 1))) ≫
        Y.d (i + (n + 1)) (i + n) =
        Y.d (i + 1 - -n) (i - -n) ≫ eqToHom (congrArg Y.X (by omega : i - -n = i + n)) :=
      hd (by omega) (by omega)
    have hfirst : (n.negOnePow • (h.hom i (i + 1) ≫
          eqToHom (congrArg Y.X (by omega : i + 1 - -n = i + (n + 1))))) ≫
          Y.d (i + (n + 1)) (i + n) =
        (n.negOnePow : ℤ) • (h.hom i (i + 1) ≫ Y.d (i + 1 - -n) (i - -n) ≫
          eqToHom (congrArg Y.X (by omega : i - -n = i + n))) := by
      rw [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, ht1, ← Preadditive.comp_zsmul]
    have hsecond : -((n + 1).negOnePow • (X.d i (i - 1) ≫
        (n.negOnePow • (h.hom (i - 1) (i - 1 + 1) ≫
          eqToHom (congrArg Y.X (by omega : i - 1 + 1 - -n = i - 1 + (n + 1))))) ≫
        eqToHom (congrArg Y.X (by omega : i - 1 + (n + 1) = i + n)))) =
        X.d i (i - 1) ≫ h.hom (i - 1) i ≫ eqToHom (congrArg Y.X (by omega : i - -n = i + n)) := by
      simp only [Int.negOnePow_succ, Units.val_neg, Units.smul_def, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, Category.assoc, eqToHom_trans, neg_smul, smul_smul, neg_mul,
        neg_neg, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      exact congrArg (X.d i (i - 1) ≫ ·) (hheq (by omega : i - 1 + 1 = i) (by omega))
    rw [sub_eq_add_neg, hfirst, hsecond]
    exact add_comm _ _

/-- Exactness of `homBullet X Y` at degree `n` is equivalent to every chain map
`f : X ⟶ (chainShift (-n)).obj Y` being null-homotopic. -/
theorem homBullet_exactAt_iff_homotopy_shiftRight
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).ExactAt n ↔
      ∀ f : X ⟶ (chainShift (-n)).obj Y, Nonempty (Homotopy f 0) := by
  rw [(homBullet X Y).exactAt_iff' (n + 1) n (n - 1) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_X₁,
    HomologicalComplex.shortComplexFunctor'_obj_X₂, HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g]
  refine ⟨fun H f ↦ ?_, fun H ψ hψ ↦ ?_⟩
  · let ψ := (homBulletCyclesEquivHomShiftRight X Y n).symm f
    have hmem : ∃ σ : HomBulletTerm X Y (n + 1), ((homBullet X Y).d (n + 1) n).hom σ = ψ.1 :=
      H ψ.1 ψ.2
    simpa [ψ] using (homBullet_mem_range_d_iff_homotopy_shiftRight X Y n ψ).mp hmem
  · exact (homBullet_mem_range_d_iff_homotopy_shiftRight X Y n ⟨ψ, hψ⟩).mpr (H _)

/-- Equivalence between chain maps `(chainShift n).obj X ⟶ Y` and `X ⟶ (chainShift (-n)).obj Y`. -/
def chainShiftHomEquiv (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    ((chainShift n).obj X ⟶ Y) ≃+ (X ⟶ (chainShift (-n)).obj Y) where
  toFun g :=
    { f i := eqToHom (congrArg X.X (by omega)) ≫ g.f (i + n) ≫ eqToHom (congrArg Y.X (by omega))
      comm' i j hij := by
        have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
        subst hij'
        have hg := g.comm (j + 1 + n) (j + n)
        dsimp only [chainShift_obj_d] at hg ⊢
        have hxd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
            X.d a₁ b₁ ≫ eqToHom (congrArg X.X hb) =
              eqToHom (congrArg X.X ha) ≫ X.d a₂ b₂ := by rintro _ _ _ _ rfl rfl; simp
        have hyd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
            eqToHom (congrArg Y.X ha) ≫ Y.d a₂ b₂ =
              Y.d a₁ b₁ ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ _ _ rfl rfl; simp
        have hg' := congrArg (n.negOnePow • ·)
          (congrArg (fun k ↦ eqToHom (congrArg X.X (by omega : j + 1 = j + 1 + n - n)) ≫ k ≫
            eqToHom (congrArg Y.X (by omega : j + n = j - -n))) hg)
        simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
          smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
          Int.negOnePow_neg] at hg' ⊢
        rw [hyd (by omega : j + 1 + n = j + 1 - -n) (by omega : j + n = j - -n), hg',
          ← Category.assoc (X.d (j + 1) j),
          hxd (by omega : j + 1 = j + 1 + n - n) (by omega : j = j + n - n), Category.assoc] }
  invFun f :=
    { f k := f.f (k - n) ≫ eqToHom (congrArg Y.X (by omega))
      comm' i j hij := by
        have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
        subst hij'
        have hf := f.comm (j + 1 - n) (j - n)
        dsimp only [chainShift_obj_d] at hf ⊢
        have hyd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
            eqToHom (congrArg Y.X ha) ≫ Y.d a₂ b₂ =
              Y.d a₁ b₁ ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ _ _ rfl rfl; simp
        have hf' := congrArg (n.negOnePow • ·)
          (congrArg (· ≫ eqToHom (congrArg Y.X (by omega : j - n - -n = j))) hf)
        simp only [Int.negOnePow_neg, Units.smul_def, Preadditive.comp_zsmul,
          Preadditive.zsmul_comp, Category.assoc, smul_smul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, one_smul] at hf' ⊢
        have hyd' : eqToHom (congrArg Y.X (by omega : j + 1 - n - -n = j + 1)) ≫ Y.d (j + 1) j =
            Y.d (j + 1 - n - -n) (j - n - -n) ≫
              eqToHom (congrArg Y.X (by omega : j - n - -n = j)) :=
          hyd (by omega) (by omega)
        rw [hyd', hf'] }
  left_inv g := HomologicalComplex.hom_ext _ _ fun k ↦ by
    have hfg : ∀ {a b : ℤ} (hab : a = b) (hx : a - n = b - n),
        eqToHom (congrArg X.X hx) ≫ g.f b ≫
          eqToHom (congrArg Y.X hab.symm) = g.f a := by rintro _ _ rfl _; simp
    change (eqToHom _ ≫ g.f (k - n + n) ≫ eqToHom _) ≫ eqToHom _ = g.f k
    simp only [Category.assoc, eqToHom_trans]
    exact hfg (by omega : k = k - n + n) (by omega)
  right_inv f := HomologicalComplex.hom_ext _ _ fun i ↦ by
    have hff : ∀ {a b : ℤ} (hab : a = b) (hb : b - -n = a - -n),
        eqToHom (congrArg X.X hab) ≫ f.f b ≫ eqToHom (congrArg Y.X hb) = f.f a := by
      rintro _ _ rfl _; simp
    have : eqToHom (congrArg X.X (by omega : i = i + n - n)) ≫
          (f.f (i + n - n) ≫ eqToHom (congrArg Y.X (by omega : i + n - n - -n = i + n))) ≫
          eqToHom (congrArg Y.X (by omega : i + n = i - -n)) =
        f.f i := by
      rw [Category.assoc (f.f (i + n - n)), eqToHom_trans]
      exact hff (by omega : i = i + n - n) (by omega)
    exact this
  map_add' _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ by
    simp [Preadditive.add_comp, Preadditive.comp_add]

/-- Additive equivalence between cycles of `homBullet X Y` in degree `n` and chain maps
`(chainShift n).obj X ⟶ Y`. -/
def homBulletCyclesEquivHomShiftLeft (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    AddMonoidHom.ker ((homBullet X Y).d n (n - 1)).hom ≃+
      ((chainShift n).obj X ⟶ Y) :=
  (homBulletCyclesEquivHomShiftRight X Y n).trans (chainShiftHomEquiv X Y n).symm

/-- Canonical isomorphism identifying `(homBullet X Y).cycles n` with the kernel subgroup of
`(homBullet X Y).d n (n - 1)`. -/
def homBulletCyclesIsoKer (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).cycles n ≅
      AddCommGrpCat.of (AddMonoidHom.ker ((homBullet X Y).d n (n - 1)).hom) :=
  ShortComplex.cyclesMapIso ((homBullet X Y).isoSc' (n + 1) n (n - 1) (by simp) (by simp)) ≪≫
    ((homBullet X Y).sc' (n + 1) n (n - 1)).abCyclesIso

/-- Isomorphism in `AddCommGrpCat` between `(homBullet X Y).cycles n` and
`AddCommGrpCat.of (X ⟶ (chainShift (-n)).obj Y)`. -/
def homBulletCyclesIsoHomShiftRight (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).cycles n ≅ AddCommGrpCat.of (X ⟶ (chainShift (-n)).obj Y) :=
  homBulletCyclesIsoKer X Y n ≪≫ (homBulletCyclesEquivHomShiftRight X Y n).toAddCommGrpIso

/-- Isomorphism in `AddCommGrpCat` between `(homBullet X Y).cycles n` and
`AddCommGrpCat.of ((chainShift n).obj X ⟶ Y)`. -/
def homBulletCyclesIsoHomShiftLeft (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).cycles n ≅ AddCommGrpCat.of ((chainShift n).obj X ⟶ Y) :=
  homBulletCyclesIsoKer X Y n ≪≫ (homBulletCyclesEquivHomShiftLeft X Y n).toAddCommGrpIso

/-- Null-homotopy preservation under `chainShiftHomEquiv`. -/
theorem nonempty_homotopy_zero_chainShiftHomEquiv_iff
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (g : (chainShift n).obj X ⟶ Y) :
    Nonempty (Homotopy g 0) ↔ Nonempty (Homotopy (chainShiftHomEquiv X Y n g) 0) := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun ⟨h⟩ ↦ ?_⟩
  · let s (k : ℤ) : X.X k ⟶ ((chainShift (-n)).obj Y).X (k + 1) :=
      n.negOnePow •
        (eqToHom (congrArg X.X (by omega)) ≫ h.hom (k + n) (k + 1 + n) ≫
          eqToHom (congrArg Y.X (by omega)))
    refine ⟨mkHomotopyChainComplexInt _ s fun k ↦ ?_⟩
    have hc := h.comm (k + 1 + n)
    have hr1 : (ComplexShape.down ℤ).Rel (k + 1 + n) (k + n) := by simp; omega
    have hr2 : (ComplexShape.down ℤ).Rel (k + 1 + 1 + n) (k + 1 + n) := by simp; omega
    rw [dNext_eq h.hom hr1, prevD_eq h.hom hr2, HomologicalComplex.zero_f, add_zero] at hc
    dsimp only [chainShiftHomEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, s,
      chainShift_obj_d] at hc ⊢
    have hxd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
        X.d a₁ b₁ ≫ eqToHom (congrArg X.X hb) =
          eqToHom (congrArg X.X ha) ≫ X.d a₂ b₂ := by rintro _ _ _ _ rfl rfl; simp
    have hyd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
        eqToHom (congrArg Y.X ha) ≫ Y.d a₂ b₂ =
          Y.d a₁ b₁ ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ _ _ rfl rfl; simp
    rw [hc]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc, Int.negOnePow_neg, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
    rw [← Category.assoc (X.d (k + 1) k),
      hxd (by omega : k + 1 = k + 1 + n - n) (by omega : k = k + n - n), Category.assoc,
      hyd (by omega : k + 1 + 1 + n = k + 1 + 1 - -n) (by omega : k + 1 + n = k + 1 - -n)]
  · let s (k : ℤ) : ((chainShift n).obj X).X k ⟶ Y.X (k + 1) :=
      n.negOnePow • (h.hom (k - n) (k - n + 1) ≫ eqToHom (congrArg Y.X (by omega)))
    refine ⟨mkHomotopyChainComplexInt _ s fun k ↦ ?_⟩
    have hc := h.comm (k + 1 - n)
    have hr1 : (ComplexShape.down ℤ).Rel (k + 1 - n) (k - n) := by simp; omega
    have hr2 : (ComplexShape.down ℤ).Rel (k + 1 - n + 1) (k + 1 - n) := by simp
    rw [dNext_eq h.hom hr1, prevD_eq h.hom hr2, HomologicalComplex.zero_f, add_zero] at hc
    have hfg : g = (chainShiftHomEquiv X Y n).symm (chainShiftHomEquiv X Y n g) :=
      ((chainShiftHomEquiv X Y n).symm_apply_apply g).symm
    have hgf : g.f (k + 1) =
        (chainShiftHomEquiv X Y n g).f (k + 1 - n) ≫ eqToHom (congrArg Y.X (by omega)) := by
      conv_lhs => rw [hfg]
      rfl
    rw [hgf, hc]
    dsimp only [s, chainShift_obj_d] at hc ⊢
    have hyd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
        eqToHom (congrArg Y.X ha) ≫ Y.d a₂ b₂ =
          Y.d a₁ b₁ ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ _ _ rfl rfl; simp
    simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc, Int.negOnePow_neg, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
    have hheq : ∀ {a b : ℤ} (hab : a = b) (hb : b - -n = k + 1),
        h.hom (k - n) a ≫ eqToHom (congrArg Y.X (by omega : a - -n = k + 1)) =
          h.hom (k - n) b ≫ eqToHom (congrArg Y.X hb) := by rintro _ _ rfl _; rfl
    rw [hheq (by omega : k + 1 - n = k - n + 1) (by omega),
      ← hyd (by omega : k + 1 - n + 1 - -n = k + 1 + 1) (by omega : k + 1 - n - -n = k + 1)]

/-- Additive equivalence between homotopy-category morphism groups
`Hom_{K(R)}(X[n], Y)` and `Hom_{K(R)}(X, Y[-n])`. -/
def chainShiftHomotopyCategoryHomEquiv (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    ((HomotopyCategory.quotient _ _).obj ((chainShift n).obj X) ⟶
        (HomotopyCategory.quotient _ _).obj Y) ≃+
      ((HomotopyCategory.quotient _ _).obj X ⟶
        (HomotopyCategory.quotient _ _).obj ((chainShift (-n)).obj Y)) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℤ)
  have hwd : ∀ {g₁ g₂ : (chainShift n).obj X ⟶ Y},
      q.map g₁ = q.map g₂ ↔
        q.map (chainShiftHomEquiv X Y n g₁) = q.map (chainShiftHomEquiv X Y n g₂) := by
    intro g₁ g₂
    rw [← sub_eq_zero, ← q.map_sub, HomotopyCategory.quotient_map_eq_zero_iff,
      nonempty_homotopy_zero_chainShiftHomEquiv_iff, map_sub,
      ← HomotopyCategory.quotient_map_eq_zero_iff, q.map_sub, sub_eq_zero]
  refine
    { toFun gbar := q.map (chainShiftHomEquiv X Y n gbar.out)
      invFun fbar := q.map ((chainShiftHomEquiv X Y n).symm fbar.out)
      left_inv gbar := by
        have h1 : q.map (q.map (chainShiftHomEquiv X Y n gbar.out)).out =
            q.map (chainShiftHomEquiv X Y n gbar.out) := HomotopyCategory.quotient_map_out _
        have h2 : q.map ((chainShiftHomEquiv X Y n).symm
            (q.map (chainShiftHomEquiv X Y n gbar.out)).out) = q.map gbar.out := by
          apply hwd.mpr
          simpa using h1
        exact h2.trans (HomotopyCategory.quotient_map_out gbar)
      right_inv fbar := by
        have h1 : q.map (q.map ((chainShiftHomEquiv X Y n).symm fbar.out)).out =
            q.map ((chainShiftHomEquiv X Y n).symm fbar.out) :=
          HomotopyCategory.quotient_map_out _
        have h2 : q.map (chainShiftHomEquiv X Y n
            (q.map ((chainShiftHomEquiv X Y n).symm fbar.out)).out) = q.map fbar.out := by
          simpa using hwd.mp h1
        exact h2.trans (HomotopyCategory.quotient_map_out fbar)
      map_add' g₁ g₂ := by
        have h1 : q.map (g₁ + g₂).out = q.map (g₁.out + g₂.out) := by
          rw [HomotopyCategory.quotient_map_out, q.map_add,
            HomotopyCategory.quotient_map_out, HomotopyCategory.quotient_map_out]
        rw [hwd.mp h1, map_add, q.map_add] }

/-- Additive equivalence between the degree-`n` homology `(homBullet X Y).homology n` and the
homotopy-category morphism group `Hom_{K(R)}(X, Y[-n])`. -/
def homBulletHomologyEquivHomotopyHomShiftRight
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).homology n ≃+
      ((HomotopyCategory.quotient _ _).obj X ⟶
        (HomotopyCategory.quotient _ _).obj ((chainShift (-n)).obj Y)) := by
  let S := (homBullet X Y).sc' (n + 1) n (n - 1)
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℤ)
  let eH : (homBullet X Y).homology n ≅
      AddCommGrpCat.of (AddMonoidHom.ker S.g.hom ⧸ AddMonoidHom.range S.abToCycles) :=
    ShortComplex.homologyMapIso ((homBullet X Y).isoSc' (n + 1) n (n - 1) (by simp) (by simp)) ≪≫
      S.abHomologyIso
  let πRight : AddMonoidHom.ker S.g.hom →+
      (q.obj X ⟶ q.obj ((chainShift (-n)).obj Y)) :=
    AddMonoidHom.mk' (fun ψ ↦ q.map (homBulletCyclesEquivHomShiftRight X Y n ψ))
      (fun ψ₁ ψ₂ ↦ by rw [map_add, q.map_add])
  have hsurj : Function.Surjective πRight := fun fbar ↦ by
    obtain ⟨f, rfl⟩ := q.map_surjective fbar
    exact ⟨(homBulletCyclesEquivHomShiftRight X Y n).symm f, by simp [πRight]⟩
  have hker : AddMonoidHom.ker πRight = AddMonoidHom.range S.abToCycles := by
    ext ψ
    change q.map (homBulletCyclesEquivHomShiftRight X Y n ψ) = 0 ↔
      ψ ∈ AddMonoidHom.range S.abToCycles
    rw [HomotopyCategory.quotient_map_eq_zero_iff,
      ← homBullet_mem_range_d_iff_homotopy_shiftRight X Y n ψ, AddMonoidHom.mem_range]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨σ, congrArg Subtype.val hσ⟩⟩
  let eQ : AddMonoidHom.ker S.g.hom ⧸ AddMonoidHom.range S.abToCycles ≃+
      (q.obj X ⟶ q.obj ((chainShift (-n)).obj Y)) :=
    hker ▸ QuotientAddGroup.quotientKerEquivOfSurjective πRight hsurj
  exact eH.addCommGroupIsoToAddEquiv.trans eQ

/-- Additive equivalence between the degree-`n` homology `(homBullet X Y).homology n` and the
homotopy-category morphism group `Hom_{K(R)}(X[n], Y)`. -/
def homBulletHomologyEquivHomotopyHomShiftLeft
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).homology n ≃+
      ((HomotopyCategory.quotient _ _).obj ((chainShift n).obj X) ⟶
        (HomotopyCategory.quotient _ _).obj Y) :=
  (homBulletHomologyEquivHomotopyHomShiftRight X Y n).trans
    (chainShiftHomotopyCategoryHomEquiv X Y n).symm

/-- Isomorphism in `AddCommGrpCat` between `(homBullet X Y).homology n` and
`AddCommGrpCat.of (Hom_{K(R)}(X, Y[-n]))`. -/
def homBulletHomologyIsoHomotopyHomShiftRight
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).homology n ≅
      AddCommGrpCat.of ((HomotopyCategory.quotient _ _).obj X ⟶
        (HomotopyCategory.quotient _ _).obj ((chainShift (-n)).obj Y)) :=
  (homBulletHomologyEquivHomotopyHomShiftRight X Y n).toAddCommGrpIso

/-- Isomorphism in `AddCommGrpCat` between `(homBullet X Y).homology n` and
`AddCommGrpCat.of (Hom_{K(R)}(X[n], Y))`. -/
def homBulletHomologyIsoHomotopyHomShiftLeft
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).homology n ≅
      AddCommGrpCat.of ((HomotopyCategory.quotient _ _).obj ((chainShift n).obj X) ⟶
        (HomotopyCategory.quotient _ _).obj Y) :=
  (homBulletHomologyEquivHomotopyHomShiftLeft X Y n).toAddCommGrpIso

/-- Covariant functorial action of `homBullet X -` on a chain map `f : Y₁ ⟶ Y₂`. -/
def homBulletMapRight (X : ChainComplex (ModuleCat.{u} R) ℤ)
    {Y₁ Y₂ : ChainComplex (ModuleCat.{u} R) ℤ} (f : Y₁ ⟶ Y₂) :
    homBullet X Y₁ ⟶ homBullet X Y₂ where
  f n := AddCommGrpCat.ofHom
    { toFun ψ i := ψ i ≫ f.f (i + n)
      map_zero' := by ext i; simp
      map_add' _ _ := by ext i; simp [Preadditive.add_comp] }
  comm' n m hnm := by
    have h1 : m + 1 = n := by simp only [ComplexShape.down_Rel] at hnm; omega
    refine AddCommGrpCat.ext fun (ψ : HomBulletTerm X Y₁ n) ↦ funext fun i ↦ ?_
    change ((homBulletD X Y₂ n m).hom fun j ↦ ψ j ≫ f.f (j + n)) i =
      ((homBulletD X Y₁ n m).hom ψ) i ≫ f.f (i + m)
    dsimp [homBulletD]
    simp only [dite_eq_left h1]
    dsimp
    have hnat : f.f (i - 1 + n) ≫ eqToHom (congrArg Y₂.X (by omega : i - 1 + n = i + m)) =
        eqToHom (congrArg Y₁.X (by omega : i - 1 + n = i + m)) ≫ f.f (i + m) :=
      eqToHom_naturality f.f (by omega)
    simp only [Category.assoc, f.comm (i + n) (i + m), hnat, Preadditive.sub_comp,
      Units.smul_def, Preadditive.zsmul_comp]

/-- The covariant graded `Hom` functor `homBulletFunctor X` ($\mathrm{Hom}^\bullet(X, -)$) from
chain complexes of `R`-modules to chain complexes of abelian groups. -/
@[simps]
def homBulletFunctor (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    ChainComplex (ModuleCat.{u} R) ℤ ⥤ ChainComplex AddCommGrpCat.{u} ℤ where
  obj Y := homBullet X Y
  map f := homBulletMapRight X f
  map_id _ := HomologicalComplex.hom_ext _ _ fun _ ↦ AddCommGrpCat.ext fun ψ ↦ funext fun i ↦
    Category.comp_id (ψ i)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n ↦ AddCommGrpCat.ext fun ψ ↦ funext fun i ↦
    Category.assoc (ψ i) (f.f (i + n)) (g.f (i + n))

/-- `homBulletFunctor X` is an additive functor. -/
instance instAdditiveHomBulletFunctor (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    (homBulletFunctor X).Additive where
  map_add {_ _ f g} :=
    HomologicalComplex.hom_ext _ _ fun n ↦ AddCommGrpCat.ext fun ψ ↦ funext fun i ↦
      Preadditive.comp_add _ _ _ (ψ i) (f.f (i + n)) (g.f (i + n))

/-- `homBulletFunctor X` preserves all limit shapes present in `ModuleCat.{u} R`. -/
instance instPreservesLimitsOfShapeHomBulletFunctor (X : ChainComplex (ModuleCat.{u} R) ℤ)
    {J : Type*} [Category* J] [HasLimitsOfShape J (ModuleCat.{u} R)] :
    PreservesLimitsOfShape J (homBulletFunctor X) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    ⟨fun {K} ↦ ⟨fun {s} hs ↦ ⟨by
      have hs_m (m : ℤ) : IsLimit ((HomologicalComplex.eval _ _ m).mapCone s) :=
        isLimitOfPreserves (HomologicalComplex.eval _ _ m) hs
      let c_xi (t : Cone (K ⋙ (homBulletFunctor X ⋙ HomologicalComplex.eval _ _ n)))
          (x : t.pt) (i : ℤ) : Cone (K ⋙ HomologicalComplex.eval _ _ (i + n)) :=
        { pt := X.X i
          π :=
            { app j := ((t.π.app j).hom x : HomBulletTerm X (K.obj j) n) i
              naturality j₁ j₂ u := by
                have hw := congrFun (ConcreteCategory.congr_hom (t.w u) x) i
                dsimp [homBulletFunctor, homBulletMapRight] at hw ⊢
                rw [Category.id_comp, ← hw]
                rfl } }
      refine
        { lift t := AddCommGrpCat.ofHom
            { toFun x i := (hs_m (i + n)).lift (c_xi t x i)
              map_zero' := funext fun i ↦ (hs_m (i + n)).hom_ext fun j ↦ by
                have hfac := (hs_m (i + n)).fac (c_xi t 0 i) j
                change _ ≫ (s.π.app j).f (i + n) = (0 : X.X i ⟶ _) ≫ (s.π.app j).f (i + n)
                rw [zero_comp]
                exact hfac.trans (by dsimp [c_xi]; rw [map_zero]; rfl)
              map_add' x y := funext fun i ↦ (hs_m (i + n)).hom_ext fun j ↦ by
                have hxy := (hs_m (i + n)).fac (c_xi t (x + y) i) j
                have hx := (hs_m (i + n)).fac (c_xi t x i) j
                have hy := (hs_m (i + n)).fac (c_xi t y i) j
                change _ ≫ (s.π.app j).f (i + n) =
                  (_ + _) ≫ (s.π.app j).f (i + n)
                rw [Preadditive.add_comp]
                have hpt : (c_xi t (x + y) i).π.app j =
                    (c_xi t x i).π.app j + (c_xi t y i).π.app j := by
                  dsimp [c_xi]; rw [map_add]; rfl
                exact hxy.trans (hpt.trans (congrArg₂ (· + ·) hx.symm hy.symm)) }
          fac t j := AddCommGrpCat.ext fun x ↦ funext fun i ↦
            (hs_m (i + n)).fac (c_xi t x i) j
          uniq t m hm := AddCommGrpCat.ext fun x ↦ funext fun i ↦
            (hs_m (i + n)).uniq (c_xi t x i) ((m.hom x : HomBulletTerm X s.pt n) i) fun j ↦
              congrFun (ConcreteCategory.congr_hom (hm j) x) i }⟩⟩⟩

/-- For every complex `X`, `homBulletFunctor X` ($\mathrm{Hom}^\bullet(X, -)$) is left exact
(preserves finite limits). -/
instance instPreservesFiniteLimitsHomBulletFunctor (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    PreservesFiniteLimits (homBulletFunctor X) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- Exactness of `homBullet X Y` at degree `n` is equivalent to every chain map
`(chainShift n).obj X ⟶ Y` being null-homotopic. -/
theorem homBullet_exactAt_iff_homotopy_shiftLeft
    (X Y : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (homBullet X Y).ExactAt n ↔
      ∀ g : (chainShift n).obj X ⟶ Y, Nonempty (Homotopy g 0) := by
  rw [homBullet_exactAt_iff_homotopy_shiftRight]
  exact ⟨fun H g ↦ (nonempty_homotopy_zero_chainShiftHomEquiv_iff X Y n g).mpr (H _),
    fun H f ↦ by
      have h := H ((chainShiftHomEquiv X Y n).symm f)
      rwa [nonempty_homotopy_zero_chainShiftHomEquiv_iff,
        AddEquiv.apply_symm_apply] at h⟩

/-- Exactness of `homBullet X Y` at degree `0` is equivalent to every chain map `f : X ⟶ Y` being
null-homotopic. -/
theorem homBullet_exactAt_zero_iff (X Y : ChainComplex (ModuleCat.{u} R) ℤ) :
    (homBullet X Y).ExactAt 0 ↔ ∀ f : X ⟶ Y, Nonempty (Homotopy f 0) := by
  rw [homBullet_exactAt_iff_homotopy_shiftLeft]
  let e0 : (chainShift 0).obj X ≅ X := (chainShiftZeroIso (R := R)).app X
  refine ⟨fun H f ↦ ?_, fun H g ↦ ?_⟩
  · obtain ⟨h⟩ := H (e0.hom ≫ f)
    exact ⟨(Homotopy.ofEq (by simp)).trans
      ((h.compLeft e0.inv).trans (Homotopy.ofEq (by simp)))⟩
  · obtain ⟨h⟩ := H (e0.inv ≫ g)
    exact ⟨(Homotopy.ofEq (by simp)).trans
      ((h.compLeft e0.hom).trans (Homotopy.ofEq (by simp)))⟩

/-- Acyclicity of `homBullet X Y` is equivalent to every shifted chain map
`(chainShift n).obj X ⟶ Y` being null-homotopic for all `n : ℤ`. -/
theorem homBullet_acyclic_iff (X Y : ChainComplex (ModuleCat.{u} R) ℤ) :
    (homBullet X Y).Acyclic ↔
      ∀ (n : ℤ) (g : (chainShift n).obj X ⟶ Y), Nonempty (Homotopy g 0) :=
  forall_congr' (homBullet_exactAt_iff_homotopy_shiftLeft X Y)

/-- The class `dgClass L` ($dg\widetilde{\mathcal{L}}$) of chain complexes `X` with `X.X n ∈ L` for
all `n : ℤ` such that `homBullet X G` is exact whenever `G ∈ exactCyclesClass (subprojDom L)`. -/
def dgClass (L : ObjectProperty (ModuleCat.{u} R)) :
    ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  fun X ↦ (∀ n : ℤ, L (X.X n)) ∧
    ∀ ⦃G : ChainComplex (ModuleCat.{u} R) ℤ⦄,
      exactCyclesClass (subprojDom L) G → (homBullet X G).Acyclic

theorem dgClass_def (L : ObjectProperty (ModuleCat.{u} R)) :
    dgClass L = fun X ↦ (∀ n : ℤ, L (X.X n)) ∧
      ∀ ⦃G : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        exactCyclesClass (subprojDom L) G → (homBullet X G).Acyclic := rfl

@[simp, grind =]
theorem dgClass_iff {L : ObjectProperty (ModuleCat.{u} R)}
    {X : ChainComplex (ModuleCat.{u} R) ℤ} :
    dgClass L X ↔ (∀ n : ℤ, L (X.X n)) ∧
      ∀ ⦃G : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        exactCyclesClass (subprojDom L) G → (homBullet X G).Acyclic := Iff.rfl

/-- Inclusion `dgClass L ≤ termwiseClass L`. -/
theorem dgClass_le_termwiseClass (L : ObjectProperty (ModuleCat.{u} R)) :
    dgClass L ≤ termwiseClass L := fun _ h ↦ h.1

end HomBulletAndDgClass

/-! ### 2. Null-Homotopy Factorization Through Module Classes -/

section NullHomotopyFactorization

/-- A morphism `f : X ⟶ Y` factors through an object property `L` if `f = β ≫ α` for some `G`
satisfying `L G`. -/
def FactorsThroughClass {A : Type*} [Category* A] (L : ObjectProperty A) {X Y : A}
    (f : X ⟶ Y) : Prop :=
  ∃ G : A, L G ∧ ∃ (β : X ⟶ G) (α : G ⟶ Y), β ≫ α = f

theorem factorsThroughClass_def {A : Type*} [Category* A] (L : ObjectProperty A) {X Y : A}
    (f : X ⟶ Y) :
    FactorsThroughClass L f = (∃ G : A, L G ∧ ∃ (β : X ⟶ G) (α : G ⟶ Y), β ≫ α = f) := rfl

@[simp, grind =]
theorem factorsThroughClass_iff {A : Type*} [Category* A] {L : ObjectProperty A} {X Y : A}
    {f : X ⟶ Y} :
    FactorsThroughClass L f ↔ ∃ G : A, L G ∧ ∃ (β : X ⟶ G) (α : G ⟶ Y), β ≫ α = f := Iff.rfl

/-- Factoring through `isProjective A` is equivalent to `FactorsThroughProjective`. -/
theorem factorsThroughClass_isProjective_iff {A : Type*} [Category* A] {X Y : A} {f : X ⟶ Y} :
    FactorsThroughClass (isProjective A) f ↔ FactorsThroughProjective f :=
  ⟨fun ⟨P, hP, β, α, h⟩ ↦ ⟨P, hP, β, α, h⟩, fun ⟨P, hP, β, α, h⟩ ↦ ⟨P, hP, β, α, h⟩⟩

private lemma FactorsThroughClass.of_zero {A : Type*} [Category* A] [HasZeroMorphisms A]
    {L : ObjectProperty A} {G₀ : A} (hG₀ : L G₀) (X Y : A) :
    FactorsThroughClass L (0 : X ⟶ Y) :=
  ⟨G₀, hG₀, 0, 0, zero_comp⟩

private lemma FactorsThroughClass.comp_left {A : Type*} [Category* A] {L : ObjectProperty A}
    {X' X Y : A} (q : X' ⟶ X) {f : X ⟶ Y} (hf : FactorsThroughClass L f) :
    FactorsThroughClass L (q ≫ f) := by
  obtain ⟨G, hG, β, α, rfl⟩ := hf
  exact ⟨G, hG, q ≫ β, α, Category.assoc q β α⟩

private lemma FactorsThroughClass.comp_right {A : Type*} [Category* A] {L : ObjectProperty A}
    {X Y Y' : A} {f : X ⟶ Y} (hf : FactorsThroughClass L f) (p : Y ⟶ Y') :
    FactorsThroughClass L (f ≫ p) := by
  obtain ⟨G, hG, β, α, rfl⟩ := hf
  exact ⟨G, hG, β, α ≫ p, (Category.assoc β α p).symm⟩

section RingHomotopyLemmas

variable {R : Type u} [Ring R]

private def castComplexHom (M N : ChainComplex (ModuleCat.{u} R) ℤ) {a₁ a₂ b₁ b₂ : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (g : M.X a₁ ⟶ N.X b₁) : M.X a₂ ⟶ N.X b₂ :=
  eqToHom (congrArg M.X ha.symm) ≫ g ≫ eqToHom (congrArg N.X hb)

private lemma castComplexHom_factorsThroughClass {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} {a₁ a₂ b₁ b₂ : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {g : M.X a₁ ⟶ N.X b₁}
    (hg : FactorsThroughClass L g) :
    FactorsThroughClass L (castComplexHom M N ha hb g) :=
  (hg.comp_right _).comp_left _

private lemma step_down_factorsThroughClass {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hM : M.Acyclic)
    (hHom : IsContravariantHomExact L M)
    (hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n), FactorsThroughClass L φ)
    (n : ℤ) (u : M.X n ⟶ N.X n) (hu : M.d (n + 1) n ≫ u = 0) :
    ∃ s' : M.X (n - 1) ⟶ N.X n, FactorsThroughClass L s' ∧ M.d n (n - 1) ≫ s' = u := by
  have : IsIso (M.opcyclesToCycles n (n - 1)) :=
    M.isIso_opcyclesToCycles (by simp) (hM n) (hM (n - 1))
  let t : M.cycles (n - 1) ⟶ N.X n :=
    inv (M.opcyclesToCycles n (n - 1)) ≫ M.descOpcycles u (n + 1) (by simp) hu
  have ht : M.toCycles n (n - 1) ≫ t = u := by
    dsimp only [t]
    rw [← M.pOpcycles_opcyclesToCycles n (n - 1), Category.assoc, IsIso.hom_inv_id_assoc,
      M.p_descOpcycles]
  obtain ⟨G, hG, β, α, hβα⟩ := hfac n t
  obtain ⟨γ, hγ⟩ := hHom.exists_ext_iCycles hM hG n β
  refine ⟨γ ≫ α, ⟨G, hG, γ, α, rfl⟩, ?_⟩
  rw [← M.toCycles_i n (n - 1), Category.assoc, ← Category.assoc (M.iCycles (n - 1)), hγ,
    hβα, ht]

private structure StateDown (L : ObjectProperty (ModuleCat.{u} R))
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N) (m : ℤ) where
  s : M.X m ⟶ N.X (m + 1)
  fac : FactorsThroughClass L s := by assumption
  cyc : M.d (m + 1) m ≫ (f.f m - s ≫ N.d (m + 1) m) = 0 := by assumption

private def nextStateDown {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hM : M.Acyclic)
    (hHom : IsContravariantHomExact L M)
    (hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n), FactorsThroughClass L φ)
    (f : M ⟶ N) {m : ℤ} (m' : ℤ) (hm : m' = m - 1) (st : StateDown L f m) :
    StateDown L f m' where
  s := castComplexHom M N hm.symm (by omega)
    (Classical.choose
      (step_down_factorsThroughClass hM hHom hfac m (f.f m - st.s ≫ N.d (m + 1) m) st.cyc))
  fac := by
    exact castComplexHom_factorsThroughClass hm.symm (by omega)
      (Classical.choose_spec
        (step_down_factorsThroughClass hM hHom hfac m (f.f m - st.s ≫ N.d (m + 1) m) st.cyc)).1
  cyc := by
    subst hm
    set w := Classical.choose
      (step_down_factorsThroughClass hM hHom hfac m (f.f m - st.s ≫ N.d (m + 1) m) st.cyc)
    have hw : M.d m (m - 1) ≫ w = f.f m - st.s ≫ N.d (m + 1) m :=
      (Classical.choose_spec
        (step_down_factorsThroughClass hM hHom hfac m (f.f m - st.s ≫ N.d (m + 1) m) st.cyc)).2
    have hcast : castComplexHom M N rfl (by omega : m = m - 1 + 1) w ≫
        N.d (m - 1 + 1) (m - 1) = w ≫ N.d m (m - 1) := by
      have hnd : ∀ {a b : ℤ} (hab : a = b),
          eqToHom (congrArg N.X hab) ≫ N.d b (m - 1) = N.d a (m - 1) := by
        rintro _ _ rfl; simp
      simp [castComplexHom, hnd (by omega : m = m - 1 + 1)]
    have hd_eq : M.d (m - 1 + 1) (m - 1) =
        eqToHom (congrArg M.X (by omega : m - 1 + 1 = m)) ≫ M.d m (m - 1) := by
      have hmd : ∀ {a b : ℤ} (hab : a = b),
          M.d a (m - 1) = eqToHom (congrArg M.X hab) ≫ M.d b (m - 1) := by
        rintro _ _ rfl; simp
      exact hmd (by omega)
    rw [hcast, hd_eq, Category.assoc, Preadditive.comp_sub, ← f.comm m (m - 1),
      ← Category.assoc (M.d m (m - 1)) w, hw, Preadditive.sub_comp, Category.assoc st.s,
      HomologicalComplex.d_comp_d, comp_zero, sub_zero, sub_self, comp_zero]

private lemma nextStateDown_comm {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hM : M.Acyclic)
    (hHom : IsContravariantHomExact L M)
    (hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n), FactorsThroughClass L φ)
    (f : M ⟶ N) {m : ℤ} (m' : ℤ) (hm : m' = m - 1) (st : StateDown L f m)
    {p : ℤ} (hp : p = m') :
    f.f (p + 1) =
      M.d (p + 1) p ≫
          castComplexHom M N hp.symm (by omega) (nextStateDown hM hHom hfac f m' hm st).s +
        castComplexHom M N (by omega) (by omega) st.s ≫ N.d (p + 1 + 1) (p + 1) := by
  subst hp hm
  dsimp only [nextStateDown]
  set w := Classical.choose
    (step_down_factorsThroughClass hM hHom hfac m (f.f m - st.s ≫ N.d (m + 1) m) st.cyc)
  have hw : M.d m (m - 1) ≫ w = f.f m - st.s ≫ N.d (m + 1) m :=
    (Classical.choose_spec
      (step_down_factorsThroughClass hM hHom hfac m (f.f m - st.s ≫ N.d (m + 1) m) st.cyc)).2
  have h1 : M.d (m - 1 + 1) (m - 1) ≫
      castComplexHom M N (rfl : m - 1 = m - 1) (rfl : m - 1 + 1 = m - 1 + 1)
        (castComplexHom M N (rfl : m - 1 = m - 1) (by omega : m = m - 1 + 1) w) =
      eqToHom (congrArg M.X (by omega : m - 1 + 1 = m)) ≫
        (M.d m (m - 1) ≫ w) ≫
        eqToHom (congrArg N.X (by omega : m = m - 1 + 1)) := by
    have hmd : ∀ {a b : ℤ} (hab : a = b),
        M.d a (m - 1) = eqToHom (congrArg M.X hab) ≫ M.d b (m - 1) := by
      rintro _ _ rfl; simp
    simp only [castComplexHom, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
    rw [hmd (by omega : m - 1 + 1 = m), Category.assoc]
  have h2 : castComplexHom M N (by omega : m = m - 1 + 1) (by omega : m + 1 = m - 1 + 1 + 1) st.s ≫
      N.d (m - 1 + 1 + 1) (m - 1 + 1) =
      eqToHom (congrArg M.X (by omega : m - 1 + 1 = m)) ≫
        (st.s ≫ N.d (m + 1) m) ≫
        eqToHom (congrArg N.X (by omega : m = m - 1 + 1)) := by
    have hnd : ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂),
        eqToHom (congrArg N.X ha) ≫ N.d a₂ b₂ =
          N.d a₁ b₁ ≫ eqToHom (congrArg N.X hb) := by rintro _ _ _ _ rfl rfl; simp
    simp [castComplexHom, Category.assoc,
      hnd (by omega : m + 1 = m - 1 + 1 + 1) (by omega : m = m - 1 + 1)]
  have hf_eq : f.f (m - 1 + 1) =
      eqToHom (congrArg M.X (by omega : m - 1 + 1 = m)) ≫ f.f m ≫
        eqToHom (congrArg N.X (by omega : m = m - 1 + 1)) := by
    have hfe : ∀ {a b : ℤ} (hab : a = b),
        f.f a = eqToHom (congrArg M.X hab) ≫ f.f b ≫ eqToHom (congrArg N.X hab.symm) := by
      rintro _ _ rfl; simp
    exact hfe (by omega)
  rw [h1, h2, hw, ← Preadditive.comp_add, ← Preadditive.add_comp,
    sub_add_cancel (f.f m) (st.s ≫ N.d (m + 1) m)]
  exact hf_eq

private def seqDown {L : ObjectProperty (ModuleCat.{u} R)} {G₀ : ModuleCat.{u} R} (hG₀ : L G₀)
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hM : M.Acyclic)
    (hHom : IsContravariantHomExact L M) {b : ℤ} (hb : ∀ n : ℤ, b < n → IsZero (N.X n))
    (hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n), FactorsThroughClass L φ)
    (f : M ⟶ N) : ∀ k : ℕ, StateDown L f (b - (k : ℤ))
  | 0 =>
    { s := 0
      fac := FactorsThroughClass.of_zero hG₀ _ _
      cyc := by
        rw [zero_comp, sub_zero, ← f.comm,
          (hb (b - ((0 : ℕ) : ℤ) + 1) (by omega)).eq_of_tgt (f.f (b - ((0 : ℕ) : ℤ) + 1)) 0,
          zero_comp] }
  | k + 1 =>
    nextStateDown hM hHom hfac f (b - ((k + 1 : ℕ) : ℤ)) (by omega)
      (seqDown hG₀ hM hHom hb hfac f k)

/-- If `M` is an exact chain complex that is `Hom_R(-, L)`-exact, `N` is bounded above, and every
morphism `M.cycles (n - 1) ⟶ N.X n` factors through `L`, then every chain map `f : M ⟶ N` is
null-homotopic via a homotopy `h` whose components `h.hom n (n + 1)` factor through `L`. -/
theorem exists_homotopy_factorsThroughClass_of_isBoundedAbove
    (L : ObjectProperty (ModuleCat.{u} R)) {M N : ChainComplex (ModuleCat.{u} R) ℤ}
    (hM : M.Acyclic) (hHom : IsContravariantHomExact L M) (hN : IsBoundedAbove N)
    (hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n), FactorsThroughClass L φ)
    (f : M ⟶ N) :
    ∃ h : Homotopy f 0, ∀ n : ℤ, FactorsThroughClass L (h.hom n (n + 1)) := by
  obtain ⟨L₀, hL₀, _, _, _⟩ := hfac 0 0
  obtain ⟨b, hb⟩ := isBoundedAbove_iff_gt.mp hN
  let s (n : ℤ) : M.X n ⟶ N.X (n + 1) :=
    if hn : n ≤ b then
      castComplexHom M N (by omega : b - ((b - n).toNat : ℤ) = n) (by omega)
        (seqDown hL₀ hM hHom hb hfac f (b - n).toNat).s
    else 0
  have hcomm (m : ℤ) :
      f.f (m + 1) = M.d (m + 1) m ≫ s m + s (m + 1) ≫ N.d (m + 1 + 1) (m + 1) := by
    by_cases hm : b ≤ m
    · exact (hb (m + 1) (by omega)).eq_of_tgt _ _
    · have hm_le : m ≤ b := by omega
      have hm1_le : m + 1 ≤ b := by omega
      let k : ℕ := (b - (m + 1)).toNat
      have hk1 : (b - m).toNat = k + 1 := by omega
      dsimp only [s]
      rw [dite_eq_left hm_le, dite_eq_left hm1_le]
      have hseq_succ : ∀ {j₁ j₂ : ℕ} (hj : j₁ = j₂ + 1)
          (ha : b - (j₁ : ℤ) = m) (hb1 : b - (j₁ : ℤ) + 1 = m + 1),
          castComplexHom M N ha hb1 (seqDown hL₀ hM hHom hb hfac f j₁).s =
            castComplexHom M N (by omega) (by omega)
              (nextStateDown hM hHom hfac f (b - ((j₂ + 1 : ℕ) : ℤ)) (by omega)
                (seqDown hL₀ hM hHom hb hfac f j₂)).s := by
        rintro _ j₂ rfl _ _; rfl
      rw [hseq_succ hk1 (by omega) (by omega)]
      exact nextStateDown_comm hM hHom hfac f (b - ((k + 1 : ℕ) : ℤ)) (by omega)
        (seqDown hL₀ hM hHom hb hfac f k) (by omega : m = b - ((k + 1 : ℕ) : ℤ))
  refine ⟨mkHomotopyChainComplexInt f s hcomm, fun n ↦ ?_⟩
  rw [mkHomotopyChainComplexInt_hom]
  dsimp only [s]
  by_cases hn : n ≤ b
  · rw [dite_eq_left hn]
    exact castComplexHom_factorsThroughClass _ _
      (seqDown hL₀ hM hHom hb hfac f (b - n).toNat).fac
  · rw [dite_eq_right hn]
    exact FactorsThroughClass.of_zero hL₀ _ _

/-- Shifted-index form of `exists_homotopy_factorsThroughClass_of_isBoundedAbove`: every component
`h.hom (n - 1) n` factors through `L`. -/
theorem exists_homotopy_factorsThroughClass_of_isBoundedAbove'
    (L : ObjectProperty (ModuleCat.{u} R)) {M N : ChainComplex (ModuleCat.{u} R) ℤ}
    (hM : M.Acyclic) (hHom : IsContravariantHomExact L M) (hN : IsBoundedAbove N)
    (hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n), FactorsThroughClass L φ)
    (f : M ⟶ N) :
    ∃ h : Homotopy f 0, ∀ n : ℤ, FactorsThroughClass L (h.hom (n - 1) n) := by
  obtain ⟨h, hh⟩ := exists_homotopy_factorsThroughClass_of_isBoundedAbove L hM hHom hN hfac f
  refine ⟨h, fun n ↦ ?_⟩
  have heq : h.hom (n - 1) n =
      h.hom (n - 1) (n - 1 + 1) ≫ eqToHom (congrArg N.X (by omega)) := by
    have haux : ∀ {a b : ℤ} (hab : a = b),
        h.hom (n - 1) b = h.hom (n - 1) a ≫ eqToHom (congrArg N.X hab) := by
      rintro _ _ rfl; simp
    exact haux (by omega)
  rw [heq]
  exact (hh (n - 1)).comp_right _

private lemma step_up_factorsThroughClass {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hN : N.Acyclic)
    (hHom : IsCovariantHomExact L N)
    (hfac : ∀ (n : ℤ) (φ : M.X n ⟶ N.cycles n), FactorsThroughClass L φ)
    (p : ℤ) (u : M.X (p + 1) ⟶ N.X (p + 1)) (hu : u ≫ N.d (p + 1) p = 0) :
    ∃ s' : M.X (p + 1) ⟶ N.X (p + 1 + 1),
      FactorsThroughClass L s' ∧ s' ≫ N.d (p + 1 + 1) (p + 1) = u := by
  let t : M.X (p + 1) ⟶ N.cycles (p + 1) := N.liftCycles u p (by simp) hu
  obtain ⟨G, hG, β, α, hβα⟩ := hfac (p + 1) t
  have : IsIso (N.opcyclesToCycles (p + 1 + 1) (p + 1)) :=
    N.isIso_opcyclesToCycles (by simp) (hN (p + 1 + 1)) (hN (p + 1))
  let α_im : G ⟶ N.opcycles (p + 1 + 1) := α ≫ inv (N.opcyclesToCycles (p + 1 + 1) (p + 1))
  have hα_d : (α_im ≫ N.fromOpcycles (p + 1 + 1) (p + 1)) ≫ N.d (p + 1) (p + 1 - 1) = 0 := by
    rw [Category.assoc, N.fromOpcycles_d, comp_zero]
  obtain ⟨γ, hγ⟩ := (isCovariantHomExact_iff_lifts.mp hHom) hG (p + 1)
    (α_im ≫ N.fromOpcycles (p + 1 + 1) (p + 1)) hα_d
  refine ⟨β ≫ γ, ⟨G, hG, β, γ, rfl⟩, ?_⟩
  have hα_eq : α_im ≫ N.fromOpcycles (p + 1 + 1) (p + 1) = α ≫ N.iCycles (p + 1) := by
    dsimp only [α_im]
    rw [← N.opcyclesToCycles_iCycles (p + 1 + 1) (p + 1), Category.assoc, IsIso.inv_hom_id_assoc]
  rw [Category.assoc, hγ, hα_eq, ← Category.assoc, hβα]
  exact N.liftCycles_i u p (by simp) hu

private structure StateUp (L : ObjectProperty (ModuleCat.{u} R))
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ N) (p : ℤ) where
  s : M.X p ⟶ N.X (p + 1)
  fac : FactorsThroughClass L s := by assumption
  cyc : (f.f (p + 1) - M.d (p + 1) p ≫ s) ≫ N.d (p + 1) p = 0 := by assumption

private def nextStateUp {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hN : N.Acyclic)
    (hHom : IsCovariantHomExact L N)
    (hfac : ∀ (n : ℤ) (φ : M.X n ⟶ N.cycles n), FactorsThroughClass L φ)
    (f : M ⟶ N) {p : ℤ} (p' : ℤ) (hp : p' = p + 1) (st : StateUp L f p) :
    StateUp L f p' where
  s := castComplexHom M N hp.symm (by omega)
    (Classical.choose
      (step_up_factorsThroughClass hN hHom hfac p
        (f.f (p + 1) - M.d (p + 1) p ≫ st.s) st.cyc))
  fac := by
    exact castComplexHom_factorsThroughClass hp.symm (by omega)
      (Classical.choose_spec
        (step_up_factorsThroughClass hN hHom hfac p
          (f.f (p + 1) - M.d (p + 1) p ≫ st.s) st.cyc)).1
  cyc := by
    subst hp
    set w := Classical.choose
      (step_up_factorsThroughClass hN hHom hfac p
        (f.f (p + 1) - M.d (p + 1) p ≫ st.s) st.cyc)
    have hw : w ≫ N.d (p + 1 + 1) (p + 1) = f.f (p + 1) - M.d (p + 1) p ≫ st.s :=
      (Classical.choose_spec
        (step_up_factorsThroughClass hN hHom hfac p
          (f.f (p + 1) - M.d (p + 1) p ≫ st.s) st.cyc)).2
    have hcast : castComplexHom M N rfl rfl w = w := by simp [castComplexHom]
    rw [hcast, Preadditive.sub_comp, f.comm (p + 1 + 1) (p + 1), Category.assoc, hw,
      Preadditive.comp_sub, HomologicalComplex.d_comp_d_assoc, zero_comp, sub_zero, sub_self]

private lemma nextStateUp_comm {L : ObjectProperty (ModuleCat.{u} R)}
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hN : N.Acyclic)
    (hHom : IsCovariantHomExact L N)
    (hfac : ∀ (n : ℤ) (φ : M.X n ⟶ N.cycles n), FactorsThroughClass L φ)
    (f : M ⟶ N) {p : ℤ} (p' : ℤ) (hp : p' = p + 1) (st : StateUp L f p)
    {m : ℤ} (hm : m = p) :
    f.f (m + 1) =
      M.d (m + 1) m ≫ castComplexHom M N hm.symm (by omega) st.s +
        castComplexHom M N (by omega) (by omega) (nextStateUp hN hHom hfac f p' hp st).s ≫
          N.d (m + 1 + 1) (m + 1) := by
  subst hm hp
  dsimp only [nextStateUp]
  set w := Classical.choose
    (step_up_factorsThroughClass hN hHom hfac m
      (f.f (m + 1) - M.d (m + 1) m ≫ st.s) st.cyc)
  have hw : w ≫ N.d (m + 1 + 1) (m + 1) = f.f (m + 1) - M.d (m + 1) m ≫ st.s :=
    (Classical.choose_spec
      (step_up_factorsThroughClass hN hHom hfac m
        (f.f (m + 1) - M.d (m + 1) m ≫ st.s) st.cyc)).2
  have hc1 : castComplexHom M N rfl rfl st.s = st.s := by simp [castComplexHom]
  have hc2 : castComplexHom M N (rfl : m + 1 = m + 1) (rfl : m + 1 + 1 = m + 1 + 1)
      (castComplexHom M N (rfl : m + 1 = m + 1) (rfl : m + 1 + 1 = m + 1 + 1) w) = w := by
    simp [castComplexHom]
  rw [hc1, hc2, hw, add_sub_cancel]

private def seqUp {L : ObjectProperty (ModuleCat.{u} R)} {G₀ : ModuleCat.{u} R} (hG₀ : L G₀)
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} {b : ℤ} (hb : ∀ n : ℤ, n < b → IsZero (M.X n))
    (hN : N.Acyclic) (hHom : IsCovariantHomExact L N)
    (hfac : ∀ (n : ℤ) (φ : M.X n ⟶ N.cycles n), FactorsThroughClass L φ)
    (f : M ⟶ N) : ∀ k : ℕ, StateUp L f (b - 1 + (k : ℤ))
  | 0 =>
    { s := 0
      fac := FactorsThroughClass.of_zero hG₀ _ _
      cyc := by
        rw [comp_zero, sub_zero, f.comm,
          (hb (b - 1 + ((0 : ℕ) : ℤ)) (by omega)).eq_of_src
            (f.f (b - 1 + ((0 : ℕ) : ℤ))) 0, comp_zero] }
  | k + 1 =>
    nextStateUp hN hHom hfac f (b - 1 + ((k + 1 : ℕ) : ℤ)) (by omega)
      (seqUp hG₀ hb hN hHom hfac f k)

/-- If `M` is bounded below, `N` is an exact chain complex that is `Hom_R(L, -)`-exact, and every
morphism `M.X n ⟶ N.cycles n` factors through `L`, then every chain map `f : M ⟶ N` is
null-homotopic via a homotopy `h` whose components `h.hom n (n + 1)` factor through `L`. -/
theorem exists_homotopy_factorsThroughClass_of_isBoundedBelow
    (L : ObjectProperty (ModuleCat.{u} R)) {M N : ChainComplex (ModuleCat.{u} R) ℤ}
    (hM : IsBoundedBelow M) (hN : N.Acyclic) (hHom : IsCovariantHomExact L N)
    (hfac : ∀ (n : ℤ) (φ : M.X n ⟶ N.cycles n), FactorsThroughClass L φ)
    (f : M ⟶ N) :
    ∃ h : Homotopy f 0, ∀ n : ℤ, FactorsThroughClass L (h.hom n (n + 1)) := by
  obtain ⟨L₀, hL₀, _, _, _⟩ := hfac 0 0
  obtain ⟨b, hb⟩ := isBoundedBelow_iff_lt.mp hM
  let s (n : ℤ) : M.X n ⟶ N.X (n + 1) :=
    if hn : b - 1 ≤ n then
      castComplexHom M N (by omega : b - 1 + ((n - (b - 1)).toNat : ℤ) = n) (by omega)
        (seqUp hL₀ hb hN hHom hfac f (n - (b - 1)).toNat).s
    else 0
  have hcomm (m : ℤ) :
      f.f (m + 1) = M.d (m + 1) m ≫ s m + s (m + 1) ≫ N.d (m + 1 + 1) (m + 1) := by
    by_cases hm : b - 1 ≤ m
    · have hm1 : b - 1 ≤ m + 1 := by omega
      let k : ℕ := (m - (b - 1)).toNat
      have hk1 : (m + 1 - (b - 1)).toNat = k + 1 := by omega
      dsimp only [s]
      rw [dite_eq_left hm, dite_eq_left hm1]
      have hseq_succ : ∀ {j₁ j₂ : ℕ} (hj : j₁ = j₂ + 1)
          (ha : b - 1 + (j₁ : ℤ) = m + 1) (hb1 : b - 1 + (j₁ : ℤ) + 1 = m + 1 + 1),
          castComplexHom M N ha hb1 (seqUp hL₀ hb hN hHom hfac f j₁).s =
            castComplexHom M N (by omega) (by omega)
              (nextStateUp hN hHom hfac f (b - 1 + ((j₂ + 1 : ℕ) : ℤ)) (by omega)
                (seqUp hL₀ hb hN hHom hfac f j₂)).s := by
        rintro _ j₂ rfl _ _; rfl
      rw [hseq_succ hk1 (by omega) (by omega)]
      exact nextStateUp_comm hN hHom hfac f (b - 1 + ((k + 1 : ℕ) : ℤ)) (by omega)
        (seqUp hL₀ hb hN hHom hfac f k) (by omega : m = b - 1 + (k : ℤ))
    · exact (hb (m + 1) (by omega)).eq_of_src _ _
  refine ⟨mkHomotopyChainComplexInt f s hcomm, fun n ↦ ?_⟩
  rw [mkHomotopyChainComplexInt_hom]
  dsimp only [s]
  by_cases hn : b - 1 ≤ n
  · rw [dite_eq_left hn]
    exact castComplexHom_factorsThroughClass _ _
      (seqUp hL₀ hb hN hHom hfac f (n - (b - 1)).toNat).fac
  · rw [dite_eq_right hn]
    exact FactorsThroughClass.of_zero hL₀ _ _

end RingHomotopyLemmas

end NullHomotopyFactorization

/-! ### 3. Flat and Finitely Presented Modules -/

section FlatAndFinitelyPresented

variable (R : Type u) [Ring R]

/-- The class of flat left `R`-modules (`Module.IsFlat R M`). -/
def flatModules : ObjectProperty (ModuleCat.{u} R) := fun M ↦ Module.IsFlat R M

theorem flatModules_def : flatModules R = fun (M : ModuleCat.{u} R) ↦ Module.IsFlat R M := rfl

variable {R} in
@[simp, grind =]
theorem flatModules_iff {M : ModuleCat.{u} R} :
    flatModules R M ↔ Module.IsFlat R M := Iff.rfl

/-- The class of finitely presented left `R`-modules (`Module.FinitePresentation R M`). -/
def fpModules : ObjectProperty (ModuleCat.{u} R) := fun M ↦ Module.FinitePresentation R M

theorem fpModules_def :
    fpModules R = fun (M : ModuleCat.{u} R) ↦ Module.FinitePresentation R M := rfl

variable {R} in
@[simp, grind =]
theorem fpModules_iff {M : ModuleCat.{u} R} :
    fpModules R M ↔ Module.FinitePresentation R M := Iff.rfl

/-- Equality of `fpModules R` with `TauCeti.finitePresentationModules R`. -/
theorem fpModules_eq_tauCeti : fpModules R = TauCeti.finitePresentationModules R := by
  ext M; simp

/-- `fpModules R` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFpModules : (fpModules R).IsClosedUnderIsomorphisms :=
  (fpModules_eq_tauCeti R).symm ▸
    inferInstanceAs (TauCeti.finitePresentationModules R).IsClosedUnderIsomorphisms

/-- The zero `R`-module `ModuleCat.of R PUnit` is finitely presented. -/
theorem zero_mem_fpModules : fpModules R (ModuleCat.of R PUnit) :=
  inferInstanceAs (Module.FinitePresentation R PUnit)

/-- The regular left `R`-module `ModuleCat.of R R` is finitely presented. -/
theorem self_mem_fpModules : fpModules R (ModuleCat.of R R) :=
  inferInstanceAs (Module.FinitePresentation R R)

/-- Over any ring `R`, the subprojectivity domain of `fpModules R` is `flatModules R`:
`${\underline{\mathfrak{Pr}}}_{R\text{-Mod}}^{-1}(\mathcal{FP}) = \mathcal{F}$`. -/
theorem subprojDom_fpModules : subprojDom (fpModules R) = flatModules R := by
  ext F
  simp only [subprojDom_iff, fpModules_iff, flatModules_iff]
  refine ⟨fun H P _ _ hP f ↦ ?_, fun hF M hM ↦ ?_⟩
  · have hsub : IsSubprojective (ModuleCat.of R P) F := H hP
    obtain ⟨Q, hQ, β, α, hβα⟩ :=
      (isSubprojective_iff_forall_factorsThroughProjective.mp hsub) (ModuleCat.ofHom f)
    have hQproj : Module.Projective R Q := ModuleCat.projective_of_module_projective Q
    have hQflat : Module.IsFlat R Q := @Module.Projective.isFlat R Q _ _ _ hQproj
    obtain ⟨k, g, h, hgh⟩ := @hQflat P _ _ hP β.hom
    refine ⟨k, g, α.hom.comp h, ?_⟩
    have hf : α.hom.comp β.hom = f := congrArg ModuleCat.Hom.hom hβα
    rw [LinearMap.comp_assoc, ← hgh, hf]
  · rw [isSubprojective_iff_forall_factorsThroughProjective]
    intro f
    obtain ⟨k, g, h, hgh⟩ := @hF M _ _ hM f.hom
    exact ⟨ModuleCat.of R (Fin k →₀ R),
      (IsProjective.iff_projective (Fin k →₀ R)).mp inferInstance,
      ModuleCat.ofHom g, ModuleCat.ofHom h, ModuleCat.hom_ext hgh.symm⟩

/-- `flatModules R` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFlatModules : (flatModules R).IsClosedUnderIsomorphisms :=
  subprojDom_fpModules R ▸ inferInstance

/-- `flatModules R` is closed under extensions. -/
instance instIsClosedUnderExtensionsFlatModules : (flatModules R).IsClosedUnderExtensions :=
  subprojDom_fpModules R ▸ inferInstance

/-- The class of flat chain complexes (`\widetilde{\mathcal{F}}`): exact chain complexes whose cycle
modules are flat left `R`-modules. -/
def flatComplexes : ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  exactCyclesClass (flatModules R)

theorem flatComplexes_def : flatComplexes R = exactCyclesClass (flatModules R) := rfl

variable {R} in
@[simp, grind =]
theorem flatComplexes_iff {F : ChainComplex (ModuleCat.{u} R) ℤ} :
    flatComplexes R F ↔ F.Acyclic ∧ ∀ n : ℤ, Module.IsFlat R (F.cycles n) := Iff.rfl

end FlatAndFinitelyPresented

end Papers.arxiv_2203_01067
