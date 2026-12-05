module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, "Quantum computing with
   anyons: an $F$-matrix and braid calculator", arXiv:2212.00831,
   https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2212_00831.AnyonSystem

import Mathlib.Tactic.Ring

/-!
# Semisimple $\mathbb{C}$-Linear Monoidal Category of an Anyon System

Given a multiplicity-free anyon system `A` on a finite label set `I`, this module constructs the
associated semisimple $\mathbb{C}$-linear monoidal category `AnyonCat A`, proves Schur's lemma and
simplicity of the label objects `simpleObj A a`, and establishes Mac Lane's pentagon and triangle
coherence axioms from the $6j$-system axioms of `A`.

## Main declarations

* `Papers.arxiv_2212_00831.AnyonCat` and `Papers.arxiv_2212_00831.AnyonHom`: the semisimple
  $\mathbb{C}$-linear category of sector-indexed multiplicity objects and block-diagonal complex
  matrix morphisms, equipped with `Category`, `Preadditive`, and `Linear ℂ` instances.
* `Papers.arxiv_2212_00831.simpleObj`, `Papers.arxiv_2212_00831.finrank_hom_simpleObj`, and
  `Papers.arxiv_2212_00831.instSimpleSimpleObj`: simple objects indexed by `I` and Schur's lemma.
* `Papers.arxiv_2212_00831.TensorIdx`, `Papers.arxiv_2212_00831.anyonTensorObj`,
  `Papers.arxiv_2212_00831.anyonTensorHom`, and `Papers.arxiv_2212_00831.anyonAssociator`:
  fusion-channel tensor product of objects and morphisms and $6j$-symbol associator isomorphisms.
* `Papers.arxiv_2212_00831.instMonoidalCategoryAnyonCat`,
  `Papers.arxiv_2212_00831.instMonoidalPreadditiveAnyonCat`, and
  `Papers.arxiv_2212_00831.instMonoidalLinearAnyonCat`: $\mathbb{C}$-linear monoidal category
  structure on `AnyonCat A`.

## Source correspondence

* `source/anyon_systems.tex` (Subsection 2.1, lines 75–270, Figures 1–4): `AnyonCat`, `simpleObj`,
  `finrank_hom_simpleObj`, `instSimpleSimpleObj`, `anyonAssociator`, and
  `instMonoidalCategoryAnyonCat`.

## Source discrepancies

* None beyond the `AnyonSystem` index conventions documented in
  `Papers.arxiv_2212_00831.AnyonSystem`.
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Matrix

universe u

/-! ### 1. The semisimple $\mathbb{C}$-linear category `AnyonCat A` -/

section CategoryStructure

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Object of the semisimple $\mathbb{C}$-linear fusion category associated to an anyon system `A`,
specified by a finite, decidable multiplicity-index family `Idx c` for each label `c : I`. -/
structure AnyonCat (A : AnyonSystem I) : Type (u + 1) where
  /-- Multiplicity index type for the simple sector `c : I`. -/
  Idx : I → Type u
  /-- Every sector multiplicity type is finite. -/
  [instFintype : ∀ c : I, Fintype (Idx c)]
  /-- Every sector multiplicity type has decidable equality. -/
  [instDecidableEq : ∀ c : I, DecidableEq (Idx c)]

instance instFintypeIdx {A : AnyonSystem I} (X : AnyonCat A) (c : I) :
    Fintype (X.Idx c) :=
  X.instFintype c

instance instDecidableEqIdx {A : AnyonSystem I} (X : AnyonCat A) (c : I) :
    DecidableEq (X.Idx c) :=
  X.instDecidableEq c

/-- Morphism between objects `X` and `Y` in `AnyonCat A`: a sector-indexed family of complex
matrices acting by left multiplication on column vectors. -/
@[ext]
structure AnyonHom {A : AnyonSystem I} (X Y : AnyonCat A) : Type u where
  /-- Matrix block in sector `c : I` with rows `Y.Idx c` and columns `X.Idx c`. -/
  mat : ∀ c : I, Matrix (Y.Idx c) (X.Idx c) ℂ

namespace AnyonHom

variable {A : AnyonSystem I} {X Y : AnyonCat A}

/-- Zero morphism in `AnyonHom X Y`. -/
instance instZero : Zero (AnyonHom X Y) := ⟨⟨0⟩⟩

/-- Pointwise sum of morphisms in `AnyonHom X Y`. -/
instance instAdd : Add (AnyonHom X Y) := ⟨fun f g ↦ ⟨f.mat + g.mat⟩⟩

/-- Pointwise negation in `AnyonHom X Y`. -/
instance instNeg : Neg (AnyonHom X Y) := ⟨fun f ↦ ⟨-f.mat⟩⟩

/-- Pointwise subtraction in `AnyonHom X Y`. -/
instance instSub : Sub (AnyonHom X Y) := ⟨fun f g ↦ ⟨f.mat - g.mat⟩⟩

/-- Natural scalar multiplication on `AnyonHom X Y`. -/
instance instSMulNat : SMul ℕ (AnyonHom X Y) := ⟨fun n f ↦ ⟨n • f.mat⟩⟩

/-- Integer scalar multiplication on `AnyonHom X Y`. -/
instance instSMulInt : SMul ℤ (AnyonHom X Y) := ⟨fun z f ↦ ⟨z • f.mat⟩⟩

/-- Complex scalar multiplication on `AnyonHom X Y`. -/
instance instSMulComplex : SMul ℂ (AnyonHom X Y) := ⟨fun r f ↦ ⟨r • f.mat⟩⟩

/-- Additive group structure on `AnyonHom X Y`. -/
instance instAddCommGroup : AddCommGroup (AnyonHom X Y) :=
  Function.Injective.addCommGroup mat (fun _ _ ↦ AnyonHom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- $\mathbb{C}$-vector space structure on `AnyonHom X Y`. -/
instance instModuleComplex : Module ℂ (AnyonHom X Y) :=
  Function.Injective.module ℂ ⟨⟨mat, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ AnyonHom.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `AnyonHom X Y` with its sectorwise matrix blocks. -/
def matLinearEquiv (X Y : AnyonCat A) :
    AnyonHom X Y ≃ₗ[ℂ] ∀ c : I, Matrix (Y.Idx c) (X.Idx c) ℂ where
  toFun := mat
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AnyonHom

/-- Category instance on `AnyonCat A` with composition `(f ≫ g).mat c = g.mat c * f.mat c`. -/
instance instCategoryAnyonCat (A : AnyonSystem I) : Category.{u} (AnyonCat A) where
  Hom X Y := AnyonHom X Y
  id X := ⟨fun _ ↦ 1⟩
  comp f g := ⟨fun c ↦ g.mat c * f.mat c⟩
  id_comp _ := by apply AnyonHom.ext; funext c; exact Matrix.mul_one _
  comp_id _ := by apply AnyonHom.ext; funext c; exact Matrix.one_mul _
  assoc _ _ _ := by apply AnyonHom.ext; funext c; exact (Matrix.mul_assoc _ _ _).symm

@[ext]
theorem hom_ext {A : AnyonSystem I} {X Y : AnyonCat A} {f g : X ⟶ Y}
    (h : ∀ (c : I) (r : Y.Idx c) (p : X.Idx c), f.mat c r p = g.mat c r p) : f = g :=
  AnyonHom.ext (funext fun c ↦ Matrix.ext (h c))

/-- Preadditive structure on `AnyonCat A`. -/
instance instPreadditiveAnyonCat (A : AnyonSystem I) : Preadditive (AnyonCat A) where
  homGroup X Y := inferInstanceAs (AddCommGroup (AnyonHom X Y))
  add_comp _ _ _ f f' g :=
    AnyonHom.ext (funext fun c ↦ Matrix.mul_add (g.mat c) (f.mat c) (f'.mat c))
  comp_add _ _ _ f g g' :=
    AnyonHom.ext (funext fun c ↦ Matrix.add_mul (g.mat c) (g'.mat c) (f.mat c))

/-- $\mathbb{C}$-linear category structure on `AnyonCat A`. -/
instance instLinearAnyonCat (A : AnyonSystem I) : Linear ℂ (AnyonCat A) where
  homModule X Y := inferInstanceAs (Module ℂ (AnyonHom X Y))
  smul_comp _ _ _ r f g :=
    AnyonHom.ext (funext fun c ↦ Matrix.mul_smul (g.mat c) r (f.mat c))
  comp_smul _ _ _ f r g :=
    AnyonHom.ext (funext fun c ↦ Matrix.smul_mul r (g.mat c) (f.mat c))

@[simp]
theorem id_mat {A : AnyonSystem I} (X : AnyonCat A) (c : I) :
    AnyonHom.mat (𝟙 X) c = 1 := (rfl)

@[simp]
theorem comp_mat {A : AnyonSystem I} {X Y Z : AnyonCat A} (f : X ⟶ Y) (g : Y ⟶ Z) (c : I) :
    (f ≫ g).mat c = g.mat c * f.mat c := (rfl)

@[simp]
theorem hom_zero_mat {A : AnyonSystem I} {X Y : AnyonCat A} (c : I) :
    (0 : X ⟶ Y).mat c = 0 := (rfl)

@[simp]
theorem hom_add_mat {A : AnyonSystem I} {X Y : AnyonCat A} (f g : X ⟶ Y) (c : I) :
    (f + g).mat c = f.mat c + g.mat c := (rfl)

@[simp]
theorem hom_neg_mat {A : AnyonSystem I} {X Y : AnyonCat A} (f : X ⟶ Y) (c : I) :
    (-f).mat c = -f.mat c := (rfl)

@[simp]
theorem hom_sub_mat {A : AnyonSystem I} {X Y : AnyonCat A} (f g : X ⟶ Y) (c : I) :
    (f - g).mat c = f.mat c - g.mat c := (rfl)

@[simp]
theorem hom_smul_mat {A : AnyonSystem I} {X Y : AnyonCat A} (r : ℂ) (f : X ⟶ Y) (c : I) :
    (r • f).mat c = r • f.mat c := (rfl)

@[simp]
theorem hom_sum_mat {A : AnyonSystem I} {X Y : AnyonCat A} {α : Type*} (s : Finset α)
    (g : α → (X ⟶ Y)) (c : I) :
    (∑ a ∈ s, g a).mat c = ∑ a ∈ s, (g a).mat c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Simple object in `AnyonCat A` corresponding to the anyon label `a : I`. -/
abbrev simpleObj (A : AnyonSystem I) (a : I) : AnyonCat A where
  Idx c := ULift.{u} (PLift (c = a))

/-- Canonical index witness in `(simpleObj A a).Idx a`. -/
def simpleIdx (A : AnyonSystem I) (a : I) : (simpleObj A a).Idx a :=
  ULift.up (PLift.up rfl)

/-- Endomorphism space `(simpleObj A a ⟶ simpleObj A a)` is 1-dimensional over `ℂ`. -/
def simpleObjEndEquiv (A : AnyonSystem I) (a : I) :
    (simpleObj A a ⟶ simpleObj A a) ≃ₗ[ℂ] ℂ where
  toFun f := f.mat a (simpleIdx A a) (simpleIdx A a)
  invFun z := z • 𝟙 (simpleObj A a)
  left_inv f := by
    ext c r p
    rcases r with ⟨⟨rfl⟩⟩
    rcases p with ⟨⟨hca⟩⟩
    cases hca
    simp [simpleIdx]
  right_inv z := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Distinct simple objects in `AnyonCat A` have zero morphisms between them. -/
theorem subsingleton_hom_simpleObj_of_ne (A : AnyonSystem I) {a b : I} (hab : a ≠ b) :
    Subsingleton (simpleObj A a ⟶ simpleObj A b) :=
  ⟨fun _ _ ↦ by
    ext c r p
    rcases r with ⟨⟨rfl⟩⟩
    rcases p with ⟨⟨hba⟩⟩
    exact absurd hba.symm hab⟩

/-- Schur's lemma on Hom-space dimensions for simple objects in `AnyonCat A`. -/
theorem finrank_hom_simpleObj (A : AnyonSystem I) (a b : I) :
    Module.finrank ℂ (simpleObj A a ⟶ simpleObj A b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [(simpleObjEndEquiv A a).finrank_eq]
  · simp only [hab, ↓reduceIte]
    have _ : Subsingleton (simpleObj A a ⟶ simpleObj A b) :=
      subsingleton_hom_simpleObj_of_ne A hab
    exact Module.finrank_zero_of_subsingleton

/-- Every label object `simpleObj A a` is a simple object of `AnyonCat A`. -/
instance instSimpleSimpleObj (A : AnyonSystem I) (a : I) : Simple (simpleObj A a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · rintro ⟨invF, _, hinv⟩ rfl
      have h10 : (1 : ℂ) = 0 := by
        simpa using congrArg (fun φ : simpleObj A a ⟶ simpleObj A a ↦
          φ.mat a (simpleIdx A a) (simpleIdx A a)) hinv.symm
      exact one_ne_zero h10
    · intro hne
      have hempty : ∀ c : I, c ≠ a → IsEmpty (Y.Idx c) := fun c hca ↦ ⟨fun y₀ ↦ by
        let g : simpleObj A c ⟶ Y :=
          ⟨fun d ↦ Matrix.of fun y _ ↦
            if h : d = c then if h ▸ y = y₀ then 1 else 0 else 0⟩
        have hgf : g ≫ f = 0 := (subsingleton_hom_simpleObj_of_ne A hca).elim _ _
        have hg0 : g = 0 := (cancel_mono f).mp (hgf.trans (Limits.zero_comp (f := f)).symm)
        have h10 : (1 : ℂ) = 0 := by
          simpa [g] using congrArg (fun φ : simpleObj A c ⟶ Y ↦
            φ.mat c y₀ (simpleIdx A c)) hg0
        exact one_ne_zero h10⟩
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y.Idx a, f.mat a (simpleIdx A a) y₀ ≠ 0 := by
        by_contra! hall
        exact hne (by ext c r y; rcases r with ⟨⟨rfl⟩⟩; exact hall y)
      have huniq : ∀ y : Y.Idx a, y = y₀ := fun y₁ ↦ by
        by_contra hy₁
        have hy₁' : y₀ ≠ y₁ := Ne.symm hy₁
        set α := f.mat a (simpleIdx A a) y₀
        set β := f.mat a (simpleIdx A a) y₁
        let g : simpleObj A a ⟶ Y :=
          ⟨fun d ↦ Matrix.of fun y _ ↦
            if h : d = a then
              if h ▸ y = y₁ then α else if h ▸ y = y₀ then -β else 0
            else 0⟩
        have hgf : g ≫ f = 0 := by
          ext d r p
          rcases r with ⟨⟨rfl⟩⟩
          rcases p with ⟨⟨hp⟩⟩
          cases hp
          simp only [comp_mat, Matrix.mul_apply, hom_zero_mat, Matrix.zero_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy₁', Finset.mem_univ y₀⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase y₁).erase y₀,
              f.mat d ⟨⟨rfl⟩⟩ x * g.mat d x ⟨⟨rfl⟩⟩ = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx0 : x ≠ y₀ := (Finset.mem_erase.mp hx).1
              have hx1 : x ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [g, hx0, hx1]
          rw [hrest, add_zero]
          have hg1 : g.mat d y₁ ⟨⟨rfl⟩⟩ = α := by simp [g]
          have hg0 : g.mat d y₀ ⟨⟨rfl⟩⟩ = -β := by simp [g, hy₁']
          rw [hg1, hg0]
          change f.mat d (simpleIdx A d) y₁ * α + f.mat d (simpleIdx A d) y₀ * (-β) = 0
          simp only [α, β]; ring
        have hg0 : g = 0 := (cancel_mono f).mp (hgf.trans (Limits.zero_comp (f := f)).symm)
        exact hy₀ (by simpa [g] using congrArg (fun φ : simpleObj A a ⟶ Y ↦
          φ.mat a y₁ (simpleIdx A a)) hg0)
      set α := f.mat a (simpleIdx A a) y₀
      let invMap : simpleObj A a ⟶ Y :=
        ⟨fun d ↦ Matrix.of fun _ _ ↦ if d = a then α⁻¹ else 0⟩
      refine ⟨⟨invMap, ?_, ?_⟩⟩
      · ext d y₁ y₂
        simp only [comp_mat, Matrix.mul_apply, id_mat, Matrix.one_apply]
        by_cases hda : d = a
        · subst hda
          rw [huniq y₁, huniq y₂, Finset.sum_eq_single (simpleIdx A d)]
          · simp [invMap, α, inv_mul_cancel₀ hy₀]
          · intro u _ hu; rcases u with ⟨⟨h⟩⟩; cases h; exact absurd rfl hu
          · intro hu; exact absurd (Finset.mem_univ _) hu
        · exact (hempty d hda).elim y₁
      · ext d r p
        rcases r with ⟨⟨rfl⟩⟩
        rcases p with ⟨⟨hp⟩⟩
        cases hp
        simp only [comp_mat, Matrix.mul_apply, id_mat, Matrix.one_apply, ↓reduceIte]
        rw [Finset.sum_eq_single y₀]
        · change f.mat d (simpleIdx A d) y₀ * invMap.mat d y₀ ⟨⟨rfl⟩⟩ = 1
          simp [invMap, α, mul_inv_cancel₀ hy₀]
        · intro y _ hy; exact absurd (huniq y) hy
        · intro hy; exact absurd (Finset.mem_univ y₀) hy

end CategoryStructure

/-! ### 2. Monoidal category structure on `AnyonCat A` -/

section MonoidalStructure

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Basis index for sector `c : I` of `X ⊗ Y` in `AnyonCat A`, pairing an admissible fusion
channel `(left, right) → c` with multiplicity indices in `X` and `Y`. -/
structure TensorIdx (A : AnyonSystem I) (X Y : AnyonCat A) (c : I) : Type u where
  /-- Left intermediate simple label. -/
  left : I
  /-- Right intermediate simple label. -/
  right : I
  /-- Admissibility `c ∈ left × right`. -/
  adm : A.AdmissibleTriple left right c
  /-- Multiplicity index in `X.Idx left`. -/
  x : X.Idx left
  /-- Multiplicity index in `Y.Idx right`. -/
  y : Y.Idx right

/-- Equivalence between `TensorIdx A X Y c` and the corresponding sigma/product type. -/
def tensorIdxSigmaEquiv (A : AnyonSystem I) (X Y : AnyonCat A) (c : I) :
    TensorIdx A X Y c ≃
      Σ p : { p : I × I // A.AdmissibleTriple p.1 p.2 c }, X.Idx p.1.1 × Y.Idx p.1.2 where
  toFun t := ⟨⟨(t.left, t.right), t.adm⟩, (t.x, t.y)⟩
  invFun s := ⟨s.1.1.1, s.1.1.2, s.1.2, s.2.1, s.2.2⟩
  left_inv t := by cases t; rfl
  right_inv s := by rcases s with ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩; rfl

/-- Decidable equality on `TensorIdx A X Y c`. -/
instance instDecidableEqTensorIdx (A : AnyonSystem I) (X Y : AnyonCat A) (c : I) :
    DecidableEq (TensorIdx A X Y c) :=
  Equiv.decidableEq (tensorIdxSigmaEquiv A X Y c)

/-- Finiteness of `TensorIdx A X Y c`. -/
instance instFintypeTensorIdx (A : AnyonSystem I) (X Y : AnyonCat A) (c : I) :
    Fintype (TensorIdx A X Y c) :=
  Fintype.ofEquiv _ (tensorIdxSigmaEquiv A X Y c).symm

/-- Summation over `TensorIdx A X Y c` decomposes into sums over admissible labels `(a, b)` and
sector indices `X.Idx a`, `Y.Idx b`. -/
theorem sum_tensorIdx {M : Type*} [AddCommMonoid M] (A : AnyonSystem I)
    (X Y : AnyonCat A) (c : I) (g : TensorIdx A X Y c → M) :
    (∑ t : TensorIdx A X Y c, g t) =
      ∑ a : I, ∑ b : I,
        if h : A.AdmissibleTriple a b c then
          ∑ x : X.Idx a, ∑ y : Y.Idx b, g ⟨a, b, h, x, y⟩
        else 0 := by
  rw [← (tensorIdxSigmaEquiv A X Y c).symm.sum_comp g, Fintype.sum_sigma]
  let emb := Function.Embedding.subtype fun p : I × I ↦ A.AdmissibleTriple p.1 p.2 c
  have hmap : Finset.univ.map emb =
      Finset.univ.filter (fun p : I × I ↦ A.AdmissibleTriple p.1 p.2 c) := by
    ext p; simp [emb]
  let F : (I × I) → M := fun p ↦
    if h : A.AdmissibleTriple p.1 p.2 c then
      ∑ x : X.Idx p.1, ∑ y : Y.Idx p.2, g ⟨p.1, p.2, h, x, y⟩
    else 0
  have hsub : (∑ p : { p : I × I // A.AdmissibleTriple p.1 p.2 c },
      ∑ xy : X.Idx p.1.1 × Y.Idx p.1.2,
        g ((tensorIdxSigmaEquiv A X Y c).symm ⟨p, xy⟩)) =
      ∑ p : { p : I × I // A.AdmissibleTriple p.1 p.2 c }, F p.1 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [F, p.2, ↓reduceDIte]
    exact Fintype.sum_prod_type _
  rw [hsub]
  calc (∑ p : { p : I × I // A.AdmissibleTriple p.1 p.2 c }, F p.1)
      = ∑ p ∈ Finset.univ.map emb, F p := (Finset.sum_map Finset.univ emb F).symm
    _ = ∑ p : I × I, if A.AdmissibleTriple p.1 p.2 c then F p else 0 := by
        rw [hmap, Finset.sum_filter]
    _ = ∑ p : I × I, F p := Finset.sum_congr rfl fun p _ ↦ by
        by_cases hp : A.AdmissibleTriple p.1 p.2 c <;> simp [F, hp]
    _ = _ := Fintype.sum_prod_type F

/-- Tensor product of objects in `AnyonCat A`. -/
abbrev anyonTensorObj {A : AnyonSystem I} (X Y : AnyonCat A) : AnyonCat A where
  Idx := TensorIdx A X Y

/-- Block-diagonal Kronecker tensor product of morphisms in `AnyonCat A`. -/
def anyonTensorHom {A : AnyonSystem I} {X₁ Y₁ X₂ Y₂ : AnyonCat A}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : anyonTensorObj X₁ X₂ ⟶ anyonTensorObj Y₁ Y₂ where
  mat _ := Matrix.of fun q p ↦
    if hL : p.left = q.left then
      if hR : p.right = q.right then
        f.mat q.left q.x (hL ▸ p.x) * g.mat q.right q.y (hR ▸ p.y)
      else 0
    else 0

private def permMatrix {α β : Type u} [DecidableEq β] (e : α ≃ β) : Matrix β α ℂ :=
  Matrix.of fun j i ↦ if e i = j then 1 else 0

private theorem permMatrix_mul_symm {α β : Type u} [Fintype α]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    permMatrix e * permMatrix e.symm = 1 := by
  ext j₁ j₂
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm j₂)]
  · simp [eq_comm]
  · intro i _ hi; simp [hi.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMatrix_symm_mul {α β : Type u} [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    permMatrix e.symm * permMatrix e = 1 := by
  simpa using permMatrix_mul_symm e.symm

/-- Sector index equivalence for the left unitor `𝟙_ ⊗ X ≅ X`. -/
def leftUnitIdxEquiv (A : AnyonSystem I) (X : AnyonCat A) (c : I) :
    TensorIdx A (simpleObj A A.one) X c ≃ X.Idx c where
  toFun p := (A.admissibleTriple_one_left.mp (p.x.down.down ▸ p.adm)) ▸ p.y
  invFun x := ⟨A.one, c, by simp, simpleIdx A A.one, x⟩
  left_inv p := by
    rcases p with ⟨a, b, hadm, ⟨⟨rfl⟩⟩, y⟩
    cases A.admissibleTriple_one_left.mp hadm
    rfl
  right_inv _ := rfl

/-- Sector index equivalence for the right unitor `X ⊗ 𝟙_ ≅ X`. -/
def rightUnitIdxEquiv (A : AnyonSystem I) (X : AnyonCat A) (c : I) :
    TensorIdx A X (simpleObj A A.one) c ≃ X.Idx c where
  toFun p := (A.admissibleTriple_one_right.mp (p.y.down.down ▸ p.adm)) ▸ p.x
  invFun x := ⟨c, A.one, by simp, x, simpleIdx A A.one⟩
  left_inv p := by
    rcases p with ⟨a, b, hadm, x, ⟨⟨rfl⟩⟩⟩
    cases A.admissibleTriple_one_right.mp hadm
    rfl
  right_inv _ := rfl

/-- Left unitor isomorphism `simpleObj A A.one ⊗ X ≅ X` in `AnyonCat A`. -/
def anyonLeftUnitor {A : AnyonSystem I} (X : AnyonCat A) :
    anyonTensorObj (simpleObj A A.one) X ≅ X where
  hom := ⟨fun c ↦ permMatrix (leftUnitIdxEquiv A X c)⟩
  inv := ⟨fun c ↦ permMatrix (leftUnitIdxEquiv A X c).symm⟩
  hom_inv_id := AnyonHom.ext (funext fun c ↦ permMatrix_symm_mul (leftUnitIdxEquiv A X c))
  inv_hom_id := AnyonHom.ext (funext fun c ↦ permMatrix_mul_symm (leftUnitIdxEquiv A X c))

/-- Right unitor isomorphism `X ⊗ simpleObj A A.one ≅ X` in `AnyonCat A`. -/
def anyonRightUnitor {A : AnyonSystem I} (X : AnyonCat A) :
    anyonTensorObj X (simpleObj A A.one) ≅ X where
  hom := ⟨fun c ↦ permMatrix (rightUnitIdxEquiv A X c)⟩
  inv := ⟨fun c ↦ permMatrix (rightUnitIdxEquiv A X c).symm⟩
  hom_inv_id := AnyonHom.ext (funext fun c ↦ permMatrix_symm_mul (rightUnitIdxEquiv A X c))
  inv_hom_id := AnyonHom.ext (funext fun c ↦ permMatrix_mul_symm (rightUnitIdxEquiv A X c))

/-- Forward associator morphism `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` with `fInv` entries. -/
def anyonAssociatorHom {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    anyonTensorObj (anyonTensorObj X Y) Z ⟶ anyonTensorObj X (anyonTensorObj Y Z) where
  mat d := Matrix.of fun q p ↦
    if ha : p.x.left = q.left then
      if hb : p.x.right = q.y.left then
        if hc : p.right = q.y.right then
          if (ha ▸ p.x.x = q.x) ∧ (hb ▸ p.x.y = q.y.x) ∧ (hc ▸ p.y = q.y.y) then
            A.fInv q.left q.y.left q.y.right d q.right p.left
          else 0
        else 0
      else 0
    else 0

/-- Inverse associator morphism `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` with `F` entries. -/
def anyonAssociatorInv {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    anyonTensorObj X (anyonTensorObj Y Z) ⟶ anyonTensorObj (anyonTensorObj X Y) Z where
  mat d := Matrix.of fun p q ↦
    if ha : q.left = p.x.left then
      if hb : q.y.left = p.x.right then
        if hc : q.y.right = p.right then
          if (ha ▸ q.x = p.x.x) ∧ (hb ▸ q.y.x = p.x.y) ∧ (hc ▸ q.y.y = p.y) then
            A.F p.x.left p.x.right p.right d p.left q.right
          else 0
        else 0
      else 0
    else 0

/-- Right multiplication of a matrix `M` by `(anyonAssociatorHom X Y Z).mat d`. -/
theorem mul_anyonAssociatorHom_apply {A : AnyonSystem I} {X Y Z : AnyonCat A}
    {R : Type*} {d : I} (M : Matrix R (TensorIdx A X (anyonTensorObj Y Z) d) ℂ) (r : R)
    {a b c e : I} (habe : A.AdmissibleTriple a b e) (hecd : A.AdmissibleTriple e c d)
    (x : X.Idx a) (y : Y.Idx b) (z : Z.Idx c) :
    (M * (anyonAssociatorHom X Y Z).mat d) r ⟨e, c, hecd, ⟨a, b, habe, x, y⟩, z⟩ =
      ∑ f : I,
        if hf : A.AdmissibleTriple b c f ∧ A.AdmissibleTriple a f d then
          M r ⟨a, f, hf.2, x, ⟨b, c, hf.1, y, z⟩⟩ * A.fInv a b c d f e
        else 0 := by
  rw [Matrix.mul_apply, sum_tensorIdx A X (anyonTensorObj Y Z) d]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hafd : A.AdmissibleTriple a f d
    · simp only [hafd, ↓reduceDIte]
      rw [Finset.sum_eq_single x]
      · rw [sum_tensorIdx A Y Z f, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single c]
          · by_cases hbcf : A.AdmissibleTriple b c f
            · simp only [hbcf, and_true, ↓reduceDIte]
              rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single z]
                · simp [anyonAssociatorHom]
                · intro z' _ hz'; simp [anyonAssociatorHom, hz'.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' _ hy'
                exact Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorHom, hy'.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hbcf]
          · intro c' _ hc'
            split_ifs with h
            · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [anyonAssociatorHom, hc'.symm]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun _ _ ↦ ?_
          split_ifs with h
          · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [anyonAssociatorHom, hb'.symm]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorHom, hx'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hafd]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [anyonAssociatorHom, ha'.symm]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right multiplication of a matrix `M` by `(anyonAssociatorInv X Y Z).mat d`. -/
theorem mul_anyonAssociatorInv_apply {A : AnyonSystem I} {X Y Z : AnyonCat A}
    {R : Type*} {d : I} (M : Matrix R (TensorIdx A (anyonTensorObj X Y) Z d) ℂ) (r : R)
    {a b c f : I} (hbcf : A.AdmissibleTriple b c f) (hafd : A.AdmissibleTriple a f d)
    (x : X.Idx a) (y : Y.Idx b) (z : Z.Idx c) :
    (M * (anyonAssociatorInv X Y Z).mat d) r ⟨a, f, hafd, x, ⟨b, c, hbcf, y, z⟩⟩ =
      ∑ e : I,
        if he : A.AdmissibleTriple a b e ∧ A.AdmissibleTriple e c d then
          M r ⟨e, c, he.2, ⟨a, b, he.1, x, y⟩, z⟩ * A.F a b c d e f
        else 0 := by
  rw [Matrix.mul_apply, sum_tensorIdx A (anyonTensorObj X Y) Z d]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · by_cases hecd : A.AdmissibleTriple e c d
    · simp only [hecd, ↓reduceDIte, sum_tensorIdx A X Y e]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · by_cases habe : A.AdmissibleTriple a b e
          · simp only [habe, and_true, ↓reduceDIte]
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single z]
                · simp [anyonAssociatorInv]
                · intro z' _ hz'; simp [anyonAssociatorInv, hz'.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' _ hy'
                exact Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorInv, hy'.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'
              exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [anyonAssociatorInv, hx'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [habe]
        · intro b' _ hb'
          split_ifs with h
          · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorInv, hb'.symm]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        split_ifs with h
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorInv, ha'.symm]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hecd]
  · intro c' _ hc'
    split_ifs with h
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [anyonAssociatorInv, hc'.symm]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right multiplication of a matrix `M` by `(anyonTensorHom (𝟙 X) f).mat c`. -/
theorem mul_whiskerLeft_id_apply {A : AnyonSystem I} {X Y Z : AnyonCat A}
    {R : Type*} {c : I} (M : Matrix R (TensorIdx A X Z c) ℂ) (f : Y ⟶ Z) (r : R)
    {a b : I} (habc : A.AdmissibleTriple a b c) (x : X.Idx a) (y : Y.Idx b) :
    (M * (anyonTensorHom (𝟙 X) f).mat c) r ⟨a, b, habc, x, y⟩ =
      ∑ y' : Z.Idx b, M r ⟨a, b, habc, x, y'⟩ * f.mat b y' y := by
  rw [Matrix.mul_apply, sum_tensorIdx A X Z c, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [habc, ↓reduceDIte]
      rw [Finset.sum_eq_single x]
      · simp [anyonTensorHom]
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [anyonTensorHom, hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'
      split_ifs with h
      · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonTensorHom, hb'.symm]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [anyonTensorHom, ha'.symm]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right multiplication of a matrix `M` by `(anyonTensorHom f (𝟙 Y)).mat c`. -/
theorem mul_whiskerRight_id_apply {A : AnyonSystem I} {X Y Z : AnyonCat A}
    {R : Type*} {c : I} (M : Matrix R (TensorIdx A Z Y c) ℂ) (f : X ⟶ Z) (r : R)
    {a b : I} (habc : A.AdmissibleTriple a b c) (x : X.Idx a) (y : Y.Idx b) :
    (M * (anyonTensorHom f (𝟙 Y)).mat c) r ⟨a, b, habc, x, y⟩ =
      ∑ x' : Z.Idx a, M r ⟨a, b, habc, x', y⟩ * f.mat a x' x := by
  rw [Matrix.mul_apply, sum_tensorIdx A Z Y c, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [habc, ↓reduceDIte]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [anyonTensorHom]
      · intro y' _ hy'; simp [anyonTensorHom, hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'
      split_ifs with h
      · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonTensorHom, hb'.symm]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [anyonTensorHom, ha'.symm]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` in `AnyonCat A`. -/
def anyonAssociator {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    anyonTensorObj (anyonTensorObj X Y) Z ≅ anyonTensorObj X (anyonTensorObj Y Z) where
  hom := anyonAssociatorHom X Y Z
  inv := anyonAssociatorInv X Y Z
  hom_inv_id := by
    ext d p' p
    simp only [comp_mat, id_mat, Matrix.one_apply]
    rcases p' with ⟨e', c', he'cd, ⟨a', b', ha'b'e', x', y'⟩, z'⟩
    rcases p with ⟨e, c, hecd, ⟨a, b, habe, x, y⟩, z⟩
    rw [mul_anyonAssociatorHom_apply _ _ habe hecd x y z]
    by_cases h : a = a' ∧ b = b' ∧ c = c'
    · rcases h with ⟨rfl, rfl, rfl⟩
      by_cases hxyz : x = x' ∧ y = y' ∧ z = z'
      · rcases hxyz with ⟨rfl, rfl, rfl⟩
        have hsum : (∑ f : I,
            if hf : A.AdmissibleTriple b c f ∧ A.AdmissibleTriple a f d then
              (anyonAssociatorInv X Y Z).mat d
                ⟨e', c, he'cd, ⟨a, b, ha'b'e', x, y⟩, z⟩
                ⟨a, f, hf.2, x, ⟨b, c, hf.1, y, z⟩⟩ * A.fInv a b c d f e
            else 0) = ∑ f : I, A.F a b c d e' f * A.fInv a b c d f e :=
          Finset.sum_congr rfl fun f _ ↦ by
            by_cases hf : A.AdmissibleTriple b c f ∧ A.AdmissibleTriple a f d
            · simp [hf, anyonAssociatorInv]
            · simp [hf, A.sixJ.admissible_zero a b c d e' f (fun hs ↦
                hf ⟨(admissibleSextuple_iff.mp hs).2.2.1, (admissibleSextuple_iff.mp hs).2.2.2⟩)]
        rw [hsum, A.sixJ.mul_fInv ha'b'e' he'cd habe hecd]
        by_cases hee : e' = e
        · subst hee; simp
        · have hne : (⟨e', c, he'cd, ⟨a, b, ha'b'e', x, y⟩, z⟩ :
              TensorIdx A (anyonTensorObj X Y) Z d) ≠ ⟨e, c, hecd, ⟨a, b, habe, x, y⟩, z⟩ :=
            fun heq ↦ hee (congrArg TensorIdx.left heq)
          simp [hee, hne]
      · have hne : (⟨e', c, he'cd, ⟨a, b, ha'b'e', x', y'⟩, z'⟩ :
            TensorIdx A (anyonTensorObj X Y) Z d) ≠ ⟨e, c, hecd, ⟨a, b, habe, x, y⟩, z⟩ :=
          fun heq ↦ hxyz (by cases heq; exact ⟨rfl, rfl, rfl⟩)
        simp only [hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun f _ ↦ by split_ifs <;> simp [anyonAssociatorInv, hxyz]
    · have hne : (⟨e', c', he'cd, ⟨a', b', ha'b'e', x', y'⟩, z'⟩ :
          TensorIdx A (anyonTensorObj X Y) Z d) ≠ ⟨e, c, hecd, ⟨a, b, habe, x, y⟩, z⟩ :=
        fun heq ↦ h (by cases heq; exact ⟨rfl, rfl, rfl⟩)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      split_ifs with hf
      · simp only [anyonAssociatorInv, Matrix.of_apply]
        split_ifs with ha hb hc
        · exact absurd ⟨ha, hb, hc⟩ h
        all_goals simp
      · rfl
  inv_hom_id := by
    ext d q' q
    simp only [comp_mat, id_mat, Matrix.one_apply]
    rcases q' with ⟨a', f', ha'f'd, x', ⟨b', c', hb'c'f', y', z'⟩⟩
    rcases q with ⟨a, f, hafd, x, ⟨b, c, hbcf, y, z⟩⟩
    rw [mul_anyonAssociatorInv_apply _ _ hbcf hafd x y z]
    by_cases h : a = a' ∧ b = b' ∧ c = c'
    · rcases h with ⟨rfl, rfl, rfl⟩
      by_cases hxyz : x = x' ∧ y = y' ∧ z = z'
      · rcases hxyz with ⟨rfl, rfl, rfl⟩
        have hsum : (∑ e : I,
            if he : A.AdmissibleTriple a b e ∧ A.AdmissibleTriple e c d then
              (anyonAssociatorHom X Y Z).mat d
                ⟨a, f', ha'f'd, x, ⟨b, c, hb'c'f', y, z⟩⟩
                ⟨e, c, he.2, ⟨a, b, he.1, x, y⟩, z⟩ * A.F a b c d e f
            else 0) = ∑ e : I, A.fInv a b c d f' e * A.F a b c d e f :=
          Finset.sum_congr rfl fun e _ ↦ by
            by_cases he : A.AdmissibleTriple a b e ∧ A.AdmissibleTriple e c d
            · simp [he, anyonAssociatorHom]
            · simp [he, A.sixJ.admissible_zero a b c d e f (fun hs ↦
                he ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩)]
        rw [hsum, A.sixJ.fInv_mul hb'c'f' ha'f'd hbcf hafd]
        by_cases hff : f' = f
        · subst hff; simp
        · have hne : (⟨a, f', ha'f'd, x, ⟨b, c, hb'c'f', y, z⟩⟩ :
              TensorIdx A X (anyonTensorObj Y Z) d) ≠ ⟨a, f, hafd, x, ⟨b, c, hbcf, y, z⟩⟩ :=
            fun heq ↦ hff (congrArg TensorIdx.right heq)
          simp [hff, hne]
      · have hne : (⟨a, f', ha'f'd, x', ⟨b, c, hb'c'f', y', z'⟩⟩ :
            TensorIdx A X (anyonTensorObj Y Z) d) ≠ ⟨a, f, hafd, x, ⟨b, c, hbcf, y, z⟩⟩ :=
          fun heq ↦ hxyz (by cases heq; exact ⟨rfl, rfl, rfl⟩)
        simp only [hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun e _ ↦ by split_ifs <;> simp [anyonAssociatorHom, hxyz]
    · have hne : (⟨a', f', ha'f'd, x', ⟨b', c', hb'c'f', y', z'⟩⟩ :
          TensorIdx A X (anyonTensorObj Y Z) d) ≠ ⟨a, f, hafd, x, ⟨b, c, hbcf, y, z⟩⟩ :=
        fun heq ↦ h (by cases heq; exact ⟨rfl, rfl, rfl⟩)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs with he
      · simp only [anyonAssociatorHom, Matrix.of_apply]
        split_ifs with ha hb hc
        · exact absurd ⟨ha, hb, hc⟩ h
        all_goals simp
      · rfl

private theorem anyon_id_tensorHom_id {A : AnyonSystem I} (X₁ X₂ : AnyonCat A) :
    anyonTensorHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (anyonTensorObj X₁ X₂) := by
  ext c q p
  simp only [anyonTensorHom, id_mat, Matrix.of_apply, Matrix.one_apply]
  rcases q with ⟨a₂, b₂, hadm₂, x₂, y₂⟩
  rcases p with ⟨a₁, b₁, hadm₁, x₁, y₁⟩
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceDIte]
      by_cases hx : x₂ = x₁ <;> by_cases hy : y₂ = y₁
      · subst hx hy; simp
      · simp [hx, hy]
      · subst hy; simp [hx]
      · simp [hx, hy]
    · simp only [hb, ↓reduceDIte]; split_ifs with h
      · exact absurd (congrArg TensorIdx.right h.symm) hb
      · rfl
  · simp only [ha, ↓reduceDIte]; split_ifs with h
    · exact absurd (congrArg TensorIdx.left h.symm) ha
    · rfl

private theorem anyon_tensorHom_comp_tensorHom {A : AnyonSystem I}
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : AnyonCat A}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    anyonTensorHom f₁ f₂ ≫ anyonTensorHom g₁ g₂ =
      anyonTensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  ext c r p
  rcases r with ⟨a₃, b₃, hadm₃, x₃, y₃⟩
  rcases p with ⟨a₁, b₁, hadm₁, x₁, y₁⟩
  simp only [comp_mat, Matrix.mul_apply, anyonTensorHom, Matrix.of_apply]
  rw [sum_tensorIdx A Y₁ Y₂ c]
  by_cases ha : a₁ = a₃
  · subst ha
    by_cases hb : b₁ = b₃
    · subst hb
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · simp only [hadm₃, ↓reduceDIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · intro b₂ _ hb₂
          by_cases h : A.AdmissibleTriple a₁ b₂ c
          · simp only [h, ↓reduceDIte]
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb₂]
          · simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₂ _ ha₂
        refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
        by_cases h : A.AdmissibleTriple a₂ b₂ c
        · simp only [h, ↓reduceDIte]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha₂]
        · simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [↓reduceDIte, hb]
      refine Finset.sum_eq_zero fun a₂ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
      by_cases h : A.AdmissibleTriple a₂ b₂ c
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        by_cases hb₂ : b₂ = b₃
        · subst hb₂; simp [hb]
        · simp [hb₂]
      · simp [h]
  · simp only [ha, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a₂ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
    by_cases h : A.AdmissibleTriple a₂ b₂ c
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases ha₂ : a₂ = a₃
      · subst ha₂; simp [ha]
      · simp [ha₂]
    · simp [h]

private theorem anyon_associator_naturality {A : AnyonSystem I}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : AnyonCat A}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    anyonTensorHom (anyonTensorHom f₁ f₂) f₃ ≫ (anyonAssociator Y₁ Y₂ Y₃).hom =
      (anyonAssociator X₁ X₂ X₃).hom ≫ anyonTensorHom f₁ (anyonTensorHom f₂ f₃) := by
  ext d q p
  simp only [comp_mat, anyonAssociator]
  rcases q with ⟨a₂, f, hafd, x₂, ⟨b₂, c₂, hbcf, y₂, z₂⟩⟩
  rcases p with ⟨e, c₁, hecd, ⟨a₁, b₁, habe, x₁, y₁⟩, z₁⟩
  rw [mul_anyonAssociatorHom_apply _ _ habe hecd x₁ y₁ z₁]
  by_cases hmatch : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂
  · rcases hmatch with ⟨rfl, rfl, rfl⟩
    have hrhs : (∑ f' : I,
        if hf : A.AdmissibleTriple b₁ c₁ f' ∧ A.AdmissibleTriple a₁ f' d then
          (anyonTensorHom f₁ (anyonTensorHom f₂ f₃)).mat d
            ⟨a₁, f, hafd, x₂, ⟨b₁, c₁, hbcf, y₂, z₂⟩⟩
            ⟨a₁, f', hf.2, x₁, ⟨b₁, c₁, hf.1, y₁, z₁⟩⟩ * A.fInv a₁ b₁ c₁ d f' e
        else 0) =
        (f₁.mat a₁ x₂ x₁ * (f₂.mat b₁ y₂ y₁ * f₃.mat c₁ z₂ z₁)) * A.fInv a₁ b₁ c₁ d f e := by
      rw [Finset.sum_eq_single f]
      · simp [hbcf, hafd, anyonTensorHom]
      · intro f' _ hf'; split_ifs <;> simp [anyonTensorHom, hf']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs, Matrix.mul_apply, sum_tensorIdx A (anyonTensorObj Y₁ Y₂) Y₃ d]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single c₁]
      · simp only [hecd, ↓reduceDIte, sum_tensorIdx A Y₁ Y₂ e]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · simp only [habe, ↓reduceDIte]
            rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single y₂]
              · rw [Finset.sum_eq_single z₂]
                · simp only [anyonAssociatorHom, anyonTensorHom, Matrix.of_apply,
                    ↓reduceDIte, ↓reduceIte, and_self]; ring
                · intro z' _ hz'; simp [anyonAssociatorHom, hz']
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' _ hy'
                exact Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorHom, hy']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'
              exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [anyonAssociatorHom, hx']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb'
            split_ifs with h
            · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorHom, hb']
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun _ _ ↦ ?_
          split_ifs with h
          · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [anyonAssociatorHom, ha']
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c' _ hc'
        split_ifs with h
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [anyonAssociatorHom, hc']
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro e' _ he'
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with h
      · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonTensorHom, he'.symm]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (∑ f' : I,
        if hf : A.AdmissibleTriple b₁ c₁ f' ∧ A.AdmissibleTriple a₁ f' d then
          (anyonTensorHom f₁ (anyonTensorHom f₂ f₃)).mat d
            ⟨a₂, f, hafd, x₂, ⟨b₂, c₂, hbcf, y₂, z₂⟩⟩
            ⟨a₁, f', hf.2, x₁, ⟨b₁, c₁, hf.1, y₁, z₁⟩⟩ * A.fInv a₁ b₁ c₁ d f' e
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun f' _ ↦ ?_
      split_ifs with hf
      · simp only [anyonTensorHom, Matrix.of_apply]
        split_ifs with ha hf' hb hc
        · cases hf'; exact absurd ⟨ha, hb, hc⟩ hmatch
        all_goals simp
      · rfl
    rw [hrhs, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    rcases p' with ⟨e', c', he'cd, ⟨a', b', ha'b'e', x', y'⟩, z'⟩
    simp only [anyonAssociatorHom, anyonTensorHom, Matrix.of_apply]
    split_ifs with ha hb hc _ he1 hc1 ha1 hb1
    · cases he1; exact absurd ⟨ha1.trans ha, hb1.trans hb, hc1.trans hc⟩ hmatch
    all_goals simp

private theorem anyon_leftUnitor_naturality {A : AnyonSystem I} {X Y : AnyonCat A} (f : X ⟶ Y) :
    anyonTensorHom (𝟙 (simpleObj A A.one)) f ≫ (anyonLeftUnitor Y).hom =
      (anyonLeftUnitor X).hom ≫ f := by
  ext c y p
  simp only [comp_mat, Matrix.mul_apply, anyonLeftUnitor]
  rcases p with ⟨a, b, hadm, ⟨⟨rfl⟩⟩, x⟩
  cases A.admissibleTriple_one_left.mp hadm
  rw [Finset.sum_eq_single ((leftUnitIdxEquiv A Y c).symm y)]
  · rw [Finset.sum_eq_single x]
    · simp [permMatrix, leftUnitIdxEquiv, anyonTensorHom, simpleIdx]
    · intro x' _ hx'; simp [permMatrix, leftUnitIdxEquiv, hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have hne : leftUnitIdxEquiv A Y c q ≠ y := fun heq ↦
      hq (by rw [← heq, Equiv.symm_apply_apply])
    simp [permMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem anyon_rightUnitor_naturality {A : AnyonSystem I} {X Y : AnyonCat A} (f : X ⟶ Y) :
    anyonTensorHom f (𝟙 (simpleObj A A.one)) ≫ (anyonRightUnitor Y).hom =
      (anyonRightUnitor X).hom ≫ f := by
  ext c y p
  simp only [comp_mat, Matrix.mul_apply, anyonRightUnitor]
  rcases p with ⟨a, b, hadm, x, ⟨⟨rfl⟩⟩⟩
  cases A.admissibleTriple_one_right.mp hadm
  rw [Finset.sum_eq_single ((rightUnitIdxEquiv A Y c).symm y)]
  · rw [Finset.sum_eq_single x]
    · simp [permMatrix, rightUnitIdxEquiv, anyonTensorHom, simpleIdx]
    · intro x' _ hx'; simp [permMatrix, rightUnitIdxEquiv, hx'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have hne : rightUnitIdxEquiv A Y c q ≠ y := fun heq ↦
      hq (by rw [← heq, Equiv.symm_apply_apply])
    simp [permMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem anyon_pentagon_inv {A : AnyonSystem I} (W X Y Z : AnyonCat A) :
    (anyonAssociator W X (anyonTensorObj Y Z)).inv ≫
        (anyonAssociator (anyonTensorObj W X) Y Z).inv =
      anyonTensorHom (𝟙 W) (anyonAssociator X Y Z).inv ≫
        (anyonAssociator W (anyonTensorObj X Y) Z).inv ≫
        anyonTensorHom (anyonAssociator W X Y).inv (𝟙 Z) := by
  ext e p q
  simp only [comp_mat, anyonAssociator]
  rcases p with ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
  rcases q with ⟨a₂, k, hak, w₂, ⟨b₂, l, hblk, x₂, ⟨c₂, d₂, hcdl, y₂, z₂⟩⟩⟩
  rw [mul_anyonAssociatorInv_apply (X := W) (Y := X) (Z := anyonTensorObj Y Z)
    _ _ hblk hak w₂ x₂ ⟨c₂, d₂, hcdl, y₂, z₂⟩]
  rw [mul_whiskerLeft_id_apply (X := W) (Y := anyonTensorObj X (anyonTensorObj Y Z))
    (Z := anyonTensorObj (anyonTensorObj X Y) Z)
    _ _ _ hak w₂ ⟨b₂, l, hblk, x₂, ⟨c₂, d₂, hcdl, y₂, z₂⟩⟩]
  set M₂ := (anyonTensorHom (anyonAssociatorInv W X Y) (𝟙 Z)).mat e *
    (anyonAssociatorInv W (anyonTensorObj X Y) Z).mat e
  let N : Matrix Unit (TensorIdx A (anyonTensorObj X Y) Z k) ℂ :=
    Matrix.of fun _ t ↦ M₂ ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
      ⟨a₂, k, hak, w₂, t⟩
  have hN : (∑ y' : TensorIdx A (anyonTensorObj X Y) Z k,
      M₂ ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩ ⟨a₂, k, hak, w₂, y'⟩ *
        (anyonAssociatorInv X Y Z).mat k y' ⟨b₂, l, hblk, x₂, ⟨c₂, d₂, hcdl, y₂, z₂⟩⟩) =
      (N * (anyonAssociatorInv X Y Z).mat k) () ⟨b₂, l, hblk, x₂, ⟨c₂, d₂, hcdl, y₂, z₂⟩⟩ := by
    simp [N, Matrix.mul_apply]
  rw [hN, mul_anyonAssociatorInv_apply _ _ hcdl hblk x₂ y₂ z₂]
  by_cases hmatch : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂
  · rcases hmatch with ⟨rfl, rfl, rfl, rfl⟩
    by_cases hwxyz : w₁ = w₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂
    · rcases hwxyz with ⟨rfl, rfl, rfl, rfl⟩
      have hlhs : (∑ f' : I,
          if hf' : A.AdmissibleTriple a₁ b₁ f' ∧ A.AdmissibleTriple f' l e then
            (anyonAssociatorInv (anyonTensorObj W X) Y Z).mat e
              ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
              ⟨f', l, hf'.2, ⟨a₁, b₁, hf'.1, w₁, x₁⟩, ⟨c₁, d₁, hcdl, y₁, z₁⟩⟩ *
              A.F a₁ b₁ l e f' k
          else 0) = A.F f c₁ d₁ e g l * A.F a₁ b₁ l e f k := by
        rw [Finset.sum_eq_single f]
        · by_cases hfle : A.AdmissibleTriple f l e
          · simp [habf, hfle, anyonAssociatorInv]
          · simp [hfle, A.sixJ.admissible_zero f c₁ d₁ e g l
              (fun hs ↦ hfle (admissibleSextuple_iff.mp hs).2.2.2)]
        · intro f' _ hf'
          split_ifs with h
          · simp [anyonAssociatorInv, hf']
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrhs : (∑ h : I,
          if hh : A.AdmissibleTriple b₁ c₁ h ∧ A.AdmissibleTriple h d₁ k then
            N () ⟨h, d₁, hh.2, ⟨b₁, c₁, hh.1, x₁, y₁⟩, z₁⟩ * A.F b₁ c₁ d₁ k h l
          else 0) = ∑ h : I, A.F a₁ b₁ c₁ g f h * A.F a₁ h d₁ e g k * A.F b₁ c₁ d₁ k h l := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hh : A.AdmissibleTriple b₁ c₁ h ∧ A.AdmissibleTriple h d₁ k
        · simp only [hh, and_self, ↓reduceDIte, N, Matrix.of_apply, M₂]
          rw [mul_anyonAssociatorInv_apply (X := W) (Y := anyonTensorObj X Y) (Z := Z)
            _ _ hh.2 hak w₁ ⟨b₁, c₁, hh.1, x₁, y₁⟩ z₁]
          rw [Finset.sum_eq_single g]
          · by_cases hahg : A.AdmissibleTriple a₁ h g
            · simp [hahg, hgd, anyonTensorHom, anyonAssociatorInv, mul_assoc]
            · simp [hahg, A.sixJ.admissible_zero a₁ b₁ c₁ g f h
                (fun hs ↦ hahg (admissibleSextuple_iff.mp hs).2.2.2)]
          · intro g' _ hg'
            split_ifs with hg2
            · simp only [anyonTensorHom, Matrix.of_apply]
              split_ifs with hL
              · exact absurd hL hg'
              · exact zero_mul _
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hh, ↓reduceDIte]
          have h0 : A.F b₁ c₁ d₁ k h l = 0 :=
            A.sixJ.admissible_zero b₁ c₁ d₁ k h l (fun hs ↦
              hh ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩)
          rw [h0, mul_zero]
      rw [hlhs, hrhs]
      exact A.sixJ.pentagon a₁ b₁ c₁ d₁ e f g k l
    · have hlhs0 : (∑ f' : I,
          if hf' : A.AdmissibleTriple a₁ b₁ f' ∧ A.AdmissibleTriple f' l e then
            (anyonAssociatorInv (anyonTensorObj W X) Y Z).mat e
              ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
              ⟨f', l, hf'.2, ⟨a₁, b₁, hf'.1, w₂, x₂⟩, ⟨c₁, d₁, hcdl, y₂, z₂⟩⟩ *
              A.F a₁ b₁ l e f' k
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun f' _ ↦ ?_
        split_ifs with hf'
        · by_cases hff : f' = f
          · subst hff
            simp only [anyonAssociatorInv, Matrix.of_apply, ↓reduceDIte]
            split_ifs with h4
            · rcases h4 with ⟨heqw, rfl, rfl⟩
              exact absurd ⟨by cases heqw; rfl, by cases heqw; rfl, rfl, rfl⟩ hwxyz
            · simp
          · simp [anyonAssociatorInv, hff]
        · rfl
      rw [hlhs0]
      symm
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      split_ifs with hh
      · simp only [N, Matrix.of_apply, M₂]
        rw [mul_anyonAssociatorInv_apply (X := W) (Y := anyonTensorObj X Y) (Z := Z)
          _ _ hh.2 hak w₂ ⟨b₁, c₁, hh.1, x₂, y₂⟩ z₂]
        have hsum0 : (∑ g' : I,
            if hg' : A.AdmissibleTriple a₁ h g' ∧ A.AdmissibleTriple g' d₁ e then
              (anyonTensorHom (anyonAssociatorInv W X Y) (𝟙 Z)).mat e
                ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
                ⟨g', d₁, hg'.2, ⟨a₁, h, hg'.1, w₂, ⟨b₁, c₁, hh.1, x₂, y₂⟩⟩, z₂⟩ *
                A.F a₁ h d₁ e g' k
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun g' _ ↦ ?_
          split_ifs with hg'
          · by_cases hgg : g' = g
            · subst hgg
              by_cases hz : z₂ = z₁
              · subst hz
                simp only [anyonTensorHom, anyonAssociatorInv, id_mat, Matrix.of_apply,
                  Matrix.one_apply, ↓reduceDIte, ↓reduceIte, mul_one]
                split_ifs with hidx
                · rcases hidx with ⟨hw, hx, hy⟩
                  exact absurd ⟨hw.symm, hx.symm, hy.symm, rfl⟩ hwxyz
                · exact zero_mul _
              · have hz' : z₁ ≠ z₂ := Ne.symm hz
                simp [anyonTensorHom, hz']
            · simp [anyonTensorHom, hgg]
          · rfl
        rw [hsum0, zero_mul]
      · rfl
  · have hlhs0 : (∑ f' : I,
        if hf' : A.AdmissibleTriple a₂ b₂ f' ∧ A.AdmissibleTriple f' l e then
          (anyonAssociatorInv (anyonTensorObj W X) Y Z).mat e
            ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
            ⟨f', l, hf'.2, ⟨a₂, b₂, hf'.1, w₂, x₂⟩, ⟨c₂, d₂, hcdl, y₂, z₂⟩⟩ *
            A.F a₂ b₂ l e f' k
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun f' _ ↦ ?_
      split_ifs with hf'
      · simp only [anyonAssociatorInv, Matrix.of_apply]
        split_ifs with h1 h2 h3 h4
        · cases h1; cases h2; cases h3
          rcases h4 with ⟨heqwx, _, _⟩
          exact absurd ⟨by cases heqwx; rfl, by cases heqwx; rfl, rfl, rfl⟩ hmatch
        all_goals simp
      · rfl
    rw [hlhs0]
    symm
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    split_ifs with hh
    · simp only [N, Matrix.of_apply, M₂]
      rw [mul_anyonAssociatorInv_apply (X := W) (Y := anyonTensorObj X Y) (Z := Z)
        _ _ hh.2 hak w₂ ⟨b₂, c₂, hh.1, x₂, y₂⟩ z₂]
      have hsum0 : (∑ g' : I,
          if hg' : A.AdmissibleTriple a₂ h g' ∧ A.AdmissibleTriple g' d₂ e then
            (anyonTensorHom (anyonAssociatorInv W X Y) (𝟙 Z)).mat e
              ⟨g, d₁, hgd, ⟨f, c₁, hfcg, ⟨a₁, b₁, habf, w₁, x₁⟩, y₁⟩, z₁⟩
              ⟨g', d₂, hg'.2, ⟨a₂, h, hg'.1, w₂, ⟨b₂, c₂, hh.1, x₂, y₂⟩⟩, z₂⟩ *
              A.F a₂ h d₂ e g' k
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun g' _ ↦ ?_
        split_ifs with hg'
        · by_cases hgg : g' = g
          · subst hgg
            by_cases hdd : d₂ = d₁
            · subst hdd
              simp only [anyonTensorHom, id_mat, Matrix.of_apply, Matrix.one_apply, ↓reduceDIte]
              by_cases hz : z₂ = z₁
              · subst hz
                simp only [↓reduceIte, mul_one, anyonAssociatorInv, Matrix.of_apply]
                split_ifs with ha hb hc
                · exact absurd ⟨ha.symm, hb.symm, hc.symm, rfl⟩ hmatch
                all_goals simp
              · have hz' : z₁ ≠ z₂ := Ne.symm hz
                simp [hz']
            · simp [anyonTensorHom, hdd]
          · simp [anyonTensorHom, hgg]
        · rfl
      rw [hsum0, zero_mul]
    · rfl

private def anyonWhiskerLeftIso {A : AnyonSystem I} (W : AnyonCat A) {X Y : AnyonCat A}
    (e : X ≅ Y) : anyonTensorObj W X ≅ anyonTensorObj W Y where
  hom := anyonTensorHom (𝟙 W) e.hom
  inv := anyonTensorHom (𝟙 W) e.inv
  hom_inv_id := by
    rw [anyon_tensorHom_comp_tensorHom, Category.id_comp, e.hom_inv_id, anyon_id_tensorHom_id]
  inv_hom_id := by
    rw [anyon_tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id, anyon_id_tensorHom_id]

private def anyonWhiskerRightIso {A : AnyonSystem I} {X Y : AnyonCat A}
    (e : X ≅ Y) (Z : AnyonCat A) : anyonTensorObj X Z ≅ anyonTensorObj Y Z where
  hom := anyonTensorHom e.hom (𝟙 Z)
  inv := anyonTensorHom e.inv (𝟙 Z)
  hom_inv_id := by
    rw [anyon_tensorHom_comp_tensorHom, Category.id_comp, e.hom_inv_id, anyon_id_tensorHom_id]
  inv_hom_id := by
    rw [anyon_tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id, anyon_id_tensorHom_id]

private theorem anyon_pentagon {A : AnyonSystem I} (W X Y Z : AnyonCat A) :
    anyonTensorHom (anyonAssociator W X Y).hom (𝟙 Z) ≫
        (anyonAssociator W (anyonTensorObj X Y) Z).hom ≫
        anyonTensorHom (𝟙 W) (anyonAssociator X Y Z).hom =
      (anyonAssociator (anyonTensorObj W X) Y Z).hom ≫
        (anyonAssociator W X (anyonTensorObj Y Z)).hom := by
  let lhsIso := anyonWhiskerRightIso (anyonAssociator W X Y) Z ≪≫
    anyonAssociator W (anyonTensorObj X Y) Z ≪≫
    anyonWhiskerLeftIso W (anyonAssociator X Y Z)
  let rhsIso := anyonAssociator (anyonTensorObj W X) Y Z ≪≫
    anyonAssociator W X (anyonTensorObj Y Z)
  have hinv : lhsIso.symm.hom = rhsIso.symm.hom := by
    simpa [lhsIso, rhsIso, anyonWhiskerLeftIso, anyonWhiskerRightIso, Category.assoc] using
      (anyon_pentagon_inv W X Y Z).symm
  exact congrArg Iso.inv (Iso.ext hinv)

private theorem anyon_triangle {A : AnyonSystem I} (X Y : AnyonCat A) :
    (anyonAssociator X (simpleObj A A.one) Y).hom ≫
        anyonTensorHom (𝟙 X) (anyonLeftUnitor Y).hom =
      anyonTensorHom (anyonRightUnitor X).hom (𝟙 Y) := by
  ext d q p
  rcases q with ⟨a₂, c₂, ha₂c₂, x₂, y₂⟩
  rcases p with ⟨e, c₁, hec₁, ⟨a₁, u, ha₁u, x₁, ⟨⟨rfl⟩⟩⟩, y₁⟩
  cases A.admissibleTriple_one_right.mp ha₁u
  change ((anyonTensorHom (𝟙 X) (anyonLeftUnitor Y).hom).mat d *
      (anyonAssociatorHom X (simpleObj A A.one) Y).mat d)
      ⟨a₂, c₂, ha₂c₂, x₂, y₂⟩
      ⟨e, c₁, hec₁, ⟨e, A.one, ha₁u, x₁, simpleIdx A A.one⟩, y₁⟩ =
    (anyonTensorHom (anyonRightUnitor X).hom (𝟙 Y)).mat d
      ⟨a₂, c₂, ha₂c₂, x₂, y₂⟩
      ⟨e, c₁, hec₁, ⟨e, A.one, ha₁u, x₁, simpleIdx A A.one⟩, y₁⟩
  rw [mul_anyonAssociatorHom_apply _ _ ha₁u hec₁ x₁ (simpleIdx A A.one) y₁]
  by_cases hmatch : e = a₂ ∧ c₁ = c₂
  · rcases hmatch with ⟨rfl, rfl⟩
    have hadm : A.AdmissibleTriple A.one c₁ c₁ ∧ A.AdmissibleTriple e c₁ d := ⟨by simp, hec₁⟩
    rw [Finset.sum_eq_single c₁]
    · simp only [hadm, and_self, ↓reduceDIte, A.sixJ.fInv_triangle_mid, ↓reduceIte, mul_one]
      by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂
      · subst hx hy
        simp [anyonTensorHom, anyonLeftUnitor, anyonRightUnitor, permMatrix,
          leftUnitIdxEquiv, rightUnitIdxEquiv]
      all_goals
        simp [anyonTensorHom, anyonLeftUnitor, anyonRightUnitor, permMatrix,
          leftUnitIdxEquiv, rightUnitIdxEquiv, hx, hy, Ne.symm]
    · intro f _ hf
      split_ifs with hfadm
      · simp [A.sixJ.fInv_triangle_mid, hf]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hrhs0 : (anyonTensorHom (anyonRightUnitor X).hom (𝟙 Y)).mat d
        ⟨a₂, c₂, ha₂c₂, x₂, y₂⟩
        ⟨e, c₁, hec₁, ⟨e, A.one, ha₁u, x₁, simpleIdx A A.one⟩, y₁⟩ = 0 := by
      simp only [anyonTensorHom, Matrix.of_apply]
      split_ifs with hL hR
      · exact absurd ⟨hL, hR⟩ hmatch
      all_goals rfl
    rw [hrhs0]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    split_ifs with hfadm
    · by_cases hfc : f = c₁
      · subst hfc
        simp only [anyonTensorHom, Matrix.of_apply]
        split_ifs with hL hR
        · exact absurd ⟨hL, hR⟩ hmatch
        all_goals simp
      · simp [A.sixJ.fInv_triangle_mid, hfc]
    · rfl

/-- Underlying `MonoidalCategoryStruct` on `AnyonCat A`. -/
instance instMonoidalCategoryStructAnyonCat (A : AnyonSystem I) :
    MonoidalCategoryStruct (AnyonCat A) where
  tensorObj := anyonTensorObj
  whiskerLeft X _ _ f := anyonTensorHom (𝟙 X) f
  whiskerRight f Y := anyonTensorHom f (𝟙 Y)
  tensorHom := anyonTensorHom
  tensorUnit := simpleObj A A.one
  associator := anyonAssociator
  leftUnitor := anyonLeftUnitor
  rightUnitor := anyonRightUnitor

/-- Monoidal category structure on `AnyonCat A`, whose coherence comes from the $6j$-system
pentagon and triangle axioms of `A`. -/
instance instMonoidalCategoryAnyonCat (A : AnyonSystem I) :
    MonoidalCategory (AnyonCat A) where
  tensorHom_def f g := by
    change anyonTensorHom f g = anyonTensorHom f (𝟙 _) ≫ anyonTensorHom (𝟙 _) g
    rw [anyon_tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  id_tensorHom_id := by exact anyon_id_tensorHom_id
  tensorHom_comp_tensorHom := by exact anyon_tensorHom_comp_tensorHom
  whiskerLeft_id X Y := by exact anyon_id_tensorHom_id X Y
  id_whiskerRight X Y := by exact anyon_id_tensorHom_id X Y
  associator_naturality := by exact anyon_associator_naturality
  leftUnitor_naturality := by exact anyon_leftUnitor_naturality
  rightUnitor_naturality := by exact anyon_rightUnitor_naturality
  pentagon := by exact anyon_pentagon
  triangle := by exact anyon_triangle

/-- Additive compatibility of tensor whiskering in `AnyonCat A`. -/
instance instMonoidalPreadditiveAnyonCat (A : AnyonSystem I) :
    MonoidalPreadditive (AnyonCat A) where
  whiskerLeft_zero {X Y Z} := by
    ext c q p
    change (anyonTensorHom (𝟙 X) (0 : Y ⟶ Z)).mat c q p = 0
    simp only [anyonTensorHom, Matrix.of_apply, hom_zero_mat, Matrix.zero_apply]
    split_ifs <;> simp
  zero_whiskerRight {X Y Z} := by
    ext c q p
    change (anyonTensorHom (0 : Y ⟶ Z) (𝟙 X)).mat c q p = 0
    simp only [anyonTensorHom, Matrix.of_apply, hom_zero_mat, Matrix.zero_apply]
    split_ifs <;> simp
  whiskerLeft_add {X Y Z} f g := by
    ext c q p
    change (anyonTensorHom (𝟙 X) (f + g)).mat c q p =
      (anyonTensorHom (𝟙 X) f).mat c q p + (anyonTensorHom (𝟙 X) g).mat c q p
    simp only [anyonTensorHom, Matrix.of_apply, hom_add_mat, Matrix.add_apply]
    split_ifs <;> ring
  add_whiskerRight {X Y Z} f g := by
    ext c q p
    change (anyonTensorHom (f + g) (𝟙 X)).mat c q p =
      (anyonTensorHom f (𝟙 X)).mat c q p + (anyonTensorHom g (𝟙 X)).mat c q p
    simp only [anyonTensorHom, Matrix.of_apply, hom_add_mat, Matrix.add_apply]
    split_ifs <;> ring

/-- $\mathbb{C}$-linearity of tensor whiskering in `AnyonCat A`. -/
instance instMonoidalLinearAnyonCat (A : AnyonSystem I) :
    MonoidalLinear ℂ (AnyonCat A) where
  whiskerLeft_smul X {_ _} r f := by
    ext c q p
    change (anyonTensorHom (𝟙 X) (r • f)).mat c q p =
      r * (anyonTensorHom (𝟙 X) f).mat c q p
    simp only [anyonTensorHom, Matrix.of_apply, hom_smul_mat, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  smul_whiskerRight r {_ _} f X := by
    ext c q p
    change (anyonTensorHom (r • f) (𝟙 X)).mat c q p =
      r * (anyonTensorHom f (𝟙 X)).mat c q p
    simp only [anyonTensorHom, Matrix.of_apply, hom_smul_mat, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp]
theorem anyonTensorHom_mat_apply {A : AnyonSystem I} {X₁ Y₁ X₂ Y₂ : AnyonCat A}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (c : I) (q : TensorIdx A Y₁ Y₂ c) (p : TensorIdx A X₁ X₂ c) :
    (anyonTensorHom f g).mat c q p =
      if hL : p.left = q.left then
        if hR : p.right = q.right then
          f.mat q.left q.x (hL ▸ p.x) * g.mat q.right q.y (hR ▸ p.y)
        else 0
      else 0 := (rfl)

@[simp]
theorem tensorHom_eq_anyonTensorHom {A : AnyonSystem I} {X₁ Y₁ X₂ Y₂ : AnyonCat A}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) = anyonTensorHom f g := (rfl)

@[simp]
theorem whiskerLeft_eq_anyonTensorHom {A : AnyonSystem I} (X : AnyonCat A) {Y₁ Y₂ : AnyonCat A}
    (f : Y₁ ⟶ Y₂) :
    (X ◁ f) = anyonTensorHom (𝟙 X) f := (rfl)

@[simp]
theorem whiskerRight_eq_anyonTensorHom {A : AnyonSystem I} {X₁ X₂ : AnyonCat A}
    (f : X₁ ⟶ X₂) (Y : AnyonCat A) :
    (f ▷ Y) = anyonTensorHom f (𝟙 Y) := (rfl)

@[simp]
theorem associator_hom_eq {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (α_ X Y Z).hom = anyonAssociatorHom X Y Z := (rfl)

@[simp]
theorem associator_inv_eq {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (α_ X Y Z).inv = anyonAssociatorInv X Y Z := (rfl)

@[simp]
theorem leftUnitor_hom_eq {A : AnyonSystem I} (X : AnyonCat A) :
    (λ_ X).hom = (anyonLeftUnitor X).hom := (rfl)

@[simp]
theorem leftUnitor_inv_eq {A : AnyonSystem I} (X : AnyonCat A) :
    (λ_ X).inv = (anyonLeftUnitor X).inv := (rfl)

@[simp]
theorem rightUnitor_hom_eq {A : AnyonSystem I} (X : AnyonCat A) :
    (ρ_ X).hom = (anyonRightUnitor X).hom := (rfl)

@[simp]
theorem rightUnitor_inv_eq {A : AnyonSystem I} (X : AnyonCat A) :
    (ρ_ X).inv = (anyonRightUnitor X).inv := (rfl)

@[simp]
theorem anyonAssociator_hom {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (anyonAssociator X Y Z).hom = anyonAssociatorHom X Y Z := (rfl)

@[simp]
theorem anyonAssociator_inv {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (anyonAssociator X Y Z).inv = anyonAssociatorInv X Y Z := (rfl)

@[simp]
theorem anyonAssociatorHom_mat_apply {A : AnyonSystem I} (X Y Z : AnyonCat A) (d : I)
    (q : TensorIdx A X (anyonTensorObj Y Z) d) (p : TensorIdx A (anyonTensorObj X Y) Z d) :
    (anyonAssociatorHom X Y Z).mat d q p =
      if ha : p.x.left = q.left then
        if hb : p.x.right = q.y.left then
          if hc : p.right = q.y.right then
            if (ha ▸ p.x.x = q.x) ∧ (hb ▸ p.x.y = q.y.x) ∧ (hc ▸ p.y = q.y.y) then
              A.fInv q.left q.y.left q.y.right d q.right p.left
            else 0
          else 0
        else 0
      else 0 := (rfl)

@[simp]
theorem anyonAssociatorInv_mat_apply {A : AnyonSystem I} (X Y Z : AnyonCat A) (d : I)
    (p : TensorIdx A (anyonTensorObj X Y) Z d) (q : TensorIdx A X (anyonTensorObj Y Z) d) :
    (anyonAssociatorInv X Y Z).mat d p q =
      if ha : q.left = p.x.left then
        if hb : q.y.left = p.x.right then
          if hc : q.y.right = p.right then
            if (ha ▸ q.x = p.x.x) ∧ (hb ▸ q.y.x = p.x.y) ∧ (hc ▸ q.y.y = p.y) then
              A.F p.x.left p.x.right p.right d p.left q.right
            else 0
          else 0
        else 0
      else 0 := (rfl)

@[simp]
theorem anyonLeftUnitor_hom_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (y : X.Idx c) (p : TensorIdx A (simpleObj A A.one) X c) :
    (anyonLeftUnitor X).hom.mat c y p = if leftUnitIdxEquiv A X c p = y then 1 else 0 := (rfl)

@[simp]
theorem anyonLeftUnitor_inv_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (p : TensorIdx A (simpleObj A A.one) X c) (y : X.Idx c) :
    (anyonLeftUnitor X).inv.mat c p y =
      if (leftUnitIdxEquiv A X c).symm y = p then 1 else 0 := (rfl)

@[simp]
theorem anyonRightUnitor_hom_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (x : X.Idx c) (p : TensorIdx A X (simpleObj A A.one) c) :
    (anyonRightUnitor X).hom.mat c x p = if rightUnitIdxEquiv A X c p = x then 1 else 0 := (rfl)

@[simp]
theorem anyonRightUnitor_inv_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (p : TensorIdx A X (simpleObj A A.one) c) (x : X.Idx c) :
    (anyonRightUnitor X).inv.mat c p x =
      if (rightUnitIdxEquiv A X c).symm x = p then 1 else 0 := (rfl)

end MonoidalStructure

end

end Papers.arxiv_2212_00831
