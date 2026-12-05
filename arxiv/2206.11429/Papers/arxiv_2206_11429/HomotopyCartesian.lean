module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing He, Chenbei Xie, Panyue Zhou,
   "Homotopy cartesian squares in extriangulated categories", arXiv:2206.11429 (v1),
   https://arxiv.org/abs/2206.11429. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Extriangulated.Defs
public import PaperLib.CategoryTheory.Extriangulated.ExactSequence
public import PaperLib.CategoryTheory.Extriangulated.ExactStructureBridge
public import PaperLib.CategoryTheory.Extriangulated.Triangulated
public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Exact.Bicartesian

/-!
# Homotopy Cartesian Squares in Extriangulated Categories

Formalization of abelian square characterizations, homotopy cartesian squares, model-category
identifications, extriangulated triangle morphisms, the dual octahedral conflation composition
lemma, and the repaired extension-lifting lemma for Jing He, Chenbei Xie, and Panyue Zhou,
*Homotopy cartesian squares in extriangulated categories* (`arXiv:2206.11429v1`).

## Main declarations

- `Papers.arxiv_2206_11429.isPullback_iff_mono_and_exact`,
  `Papers.arxiv_2206_11429.isPushout_iff_exact_and_epi`,
  `Papers.arxiv_2206_11429.bicartesianSq_iff_shortExact`:
  abelian left-exact, right-exact, and short-exact characterizations of pullback, pushout, and
  bicartesian squares.
- `Papers.arxiv_2206_11429.IsHomotopyCartesianWith`,
  `Papers.arxiv_2206_11429.IsHomotopyCartesian`, isomorphism invariance (`_of_iso`), and
  transpose negation (`isHomotopyCartesianWith_flip_iff`, `IsHomotopyCartesianWith.flip`,
  `isHomotopyCartesian_flip_iff`).
- `Papers.arxiv_2206_11429.isHomotopyCartesian_ofAbelian_iff_bicartesianSq`,
  `Papers.arxiv_2206_11429.isHomotopyCartesian_ofExactStructure_iff_conflation`,
  `Papers.arxiv_2206_11429.isHomotopyCartesian_ofExactStructure_iff_isPullback_of_isDeflation`,
  `Papers.arxiv_2206_11429.isHomotopyCartesian_ofExactStructure_iff_bicartesianSq_of_isDeflation`,
  `Papers.arxiv_2206_11429.isHomotopyCartesianWith_ofTriangulated_iff`,
  `Papers.arxiv_2206_11429.isHomotopyCartesian_ofTriangulated_iff`:
  characterizations of homotopy cartesian squares in abelian, Quillen exact, and triangulated
  categories.
- `Papers.arxiv_2206_11429.isConflation_iff_realizes`,
  `Papers.arxiv_2206_11429.isInflation_iff_conflation`,
  `Papers.arxiv_2206_11429.isDeflation_iff_conflation`,
  `Papers.arxiv_2206_11429.isExtMorphism_iff_etriangleHom`:
  terminology bridges for conflations, inflations, deflations, and $\mathbb{E}$-triangle morphisms.
- `Papers.arxiv_2206_11429.exists_noether_comp_dual`:
  dual of Nakaoka–Palu Proposition 3.17.
- `Papers.arxiv_2206_11429.exists_etriangleMorphism_id_of_homotopyCartesianWith`,
  `Papers.arxiv_2206_11429.exists_etriangleMorphism_neg_id_of_homotopyCartesianWith`,
  `Papers.arxiv_2206_11429.lemma3_1_unnegated_counterexample`:
  sharp repairs of Lemma 3.1 and a compiling `ModuleCat.{0} ℤ` counterexample to
  the unnegated sign claim.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.11429v1`):
- Section 1 (`main.tex:131-192`): `isPullback_iff_mono_and_exact`, `isPushout_iff_exact_and_epi`,
  `bicartesianSq_iff_shortExact`, `isHomotopyCartesianWith_ofTriangulated_iff`,
  `isHomotopyCartesian_ofTriangulated_iff`.
- Definition 1.1 (`main.tex:198-216`): `IsHomotopyCartesianWith`,
  `IsHomotopyCartesian`, and model characterizations in `ofAbelian`, `ofExactStructure`, and
  `ofTriangulated`.
- Definition 2.2 (`main.tex:271-287`): `isConflation_iff_realizes`,
  `isInflation_iff_conflation`, `isDeflation_iff_conflation`, `isExtMorphism_iff_etriangleHom`.
- Dual of `[NP, Prop. 3.17]` (`main.tex:319`): `exists_noether_comp_dual`.
- Lemma 3.1 (`main.tex:293-355`):
  `exists_etriangleMorphism_id_of_homotopyCartesianWith`,
  `exists_etriangleMorphism_neg_id_of_homotopyCartesianWith`,
  `lemma3_1_unnegated_counterexample`.

## Formalization notes

In `arXiv:2206.11429v1` (`main.tex:293-355`, Lemma 3.1), the statement asserts
$\theta = (y')^{\ast}\delta$ for the $\mathbb{E}$-triangle morphism $(a, b, \mathrm{id}_{C'})$ with
$y = y' \circ b$, whereas the exact identity for $(a, b, \mathrm{id}_{C'})$ is
$\theta = -(y')^{\ast}\delta$ (and $\theta = (y')^{\ast}\delta$ holds for
$(a, b, -\mathrm{id}_{C'})$ with $-y' \circ b$). See `README.md`
(`## Formalization Notes`) and `lemma3_1_unnegated_counterexample`. All proofs use standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2206_11429

open CategoryTheory CategoryTheory.Limits CategoryTheory.ExtriangulatedStructure
open CategoryTheory.Pretriangulated ZeroObject

universe w v u

section AbelianSquares

variable {C : Type u} [Category.{v} C]

/-- In an abelian category, `(a, x, x', b)` is a pullback square iff `0 ⟶ A ⟶ A' ⊞ B ⟶ B'`
is left exact (`biprod.lift a x` is monic and the complex is exact). -/
theorem isPullback_iff_mono_and_exact [Abelian C]
    {A B A' B' : C} (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsPullback a x x' b ↔ ∃ h : biprod.lift a x ≫ biprod.desc x' (-b) = 0,
      (ShortComplex.mk (biprod.lift a x) (biprod.desc x' (-b)) h).Exact ∧
        Mono (biprod.lift a x) :=
  ⟨fun hp ↦ ⟨(PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff
      a x x' b).mpr hp.w,
      (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
        ⟨PaperLib.CategoryTheory.Preabelian.IsPullback.isLimitKernelFork hp⟩⟩,
    fun ⟨_, hex, hmono⟩ ↦ PaperLib.CategoryTheory.Preabelian.isPullback_of_isLimit_kernelFork
      ((ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mp ⟨hex, hmono⟩).some⟩

/-- In an abelian category, `(a, x, x', b)` is a pushout square iff `A ⟶ A' ⊞ B ⟶ B' ⟶ 0`
is right exact (exact and `biprod.desc x' (-b)` is epic). -/
theorem isPushout_iff_exact_and_epi [Abelian C]
    {A B A' B' : C} (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsPushout a x x' b ↔ ∃ h : biprod.lift a x ≫ biprod.desc x' (-b) = 0,
      (ShortComplex.mk (biprod.lift a x) (biprod.desc x' (-b)) h).Exact ∧
        Epi (biprod.desc x' (-b)) :=
  ⟨fun hp ↦ ⟨(PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff
      a x x' b).mpr hp.w,
      (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).mpr
        ⟨PaperLib.CategoryTheory.Preabelian.IsPushout.isColimitCokernelCofork hp⟩⟩,
    fun ⟨_, hex, hepi⟩ ↦ PaperLib.CategoryTheory.Preabelian.isPushout_of_isColimit_cokernelCofork
      ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).mp ⟨hex, hepi⟩).some⟩

/-- In an abelian category, `(a, x, x', b)` is bicartesian iff
`0 ⟶ A ⟶[a, x] A' ⊞ B ⟶[x', -b] B' ⟶ 0` is short exact. -/
theorem bicartesianSq_iff_shortExact [Abelian C]
    {A B A' B' : C} (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    BicartesianSq a x x' b ↔ ∃ h : biprod.lift a x ≫ biprod.desc x' (-b) = 0,
      (ShortComplex.mk (biprod.lift a x) (biprod.desc x' (-b)) h).ShortExact :=
  ⟨fun hbc ↦ let ⟨h, hex, hmono⟩ := (isPullback_iff_mono_and_exact a x x' b).mp hbc.toIsPullback
      let ⟨_, _, hepi⟩ := (isPushout_iff_exact_and_epi a x x' b).mp hbc.toIsPushout
      ⟨h, ShortComplex.ShortExact.mk' hex hmono hepi⟩,
    fun ⟨h, hs⟩ ↦ have := hs.mono_f; have := hs.epi_g
      BicartesianSq.of_isPullback_isPushout
        ((isPullback_iff_mono_and_exact a x x' b).mpr ⟨h, hs.exact, inferInstance⟩)
        ((isPushout_iff_exact_and_epi a x x' b).mpr ⟨h, hs.exact, inferInstance⟩)⟩

end AbelianSquares

section HomotopyCartesianDefs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A square `(a, x, x', b)` is homotopy cartesian with differential `θ ∈ E(B', A)` if
`A ⟶[a, x] A' ⊞ B ⟶[x', -b] B'` realizes `θ` in `S`. -/
def IsHomotopyCartesianWith (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B')
    (θ : (S.E.obj (Opposite.op B')).obj A) : Prop :=
  S.Realizes θ ⟨A' ⊞ B, biprod.lift a x, biprod.desc x' (-b)⟩

/-- Definitional characterization of `IsHomotopyCartesianWith`. -/
theorem isHomotopyCartesianWith_def (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B')
    (θ : (S.E.obj (Opposite.op B')).obj A) : IsHomotopyCartesianWith S a x x' b θ ↔
      S.Realizes θ ⟨A' ⊞ B, biprod.lift a x, biprod.desc x' (-b)⟩ := Iff.rfl

/-- Simp characterization of `IsHomotopyCartesianWith`. -/
@[simp] theorem isHomotopyCartesianWith_iff (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B')
    (θ : (S.E.obj (Opposite.op B')).obj A) : IsHomotopyCartesianWith S a x x' b θ ↔
      S.Realizes θ ⟨A' ⊞ B, biprod.lift a x, biprod.desc x' (-b)⟩ := Iff.rfl

/-- A square `(a, x, x', b)` is homotopy cartesian in `S` if `A ⟶[a, x] A' ⊞ B ⟶[x', -b] B'`
is an $\mathbb{E}$-conflation in `S`. -/
def IsHomotopyCartesian (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') : Prop :=
  S.IsConflation (biprod.lift a x) (biprod.desc x' (-b))

/-- Definitional characterization of `IsHomotopyCartesian`. -/
theorem isHomotopyCartesian_def (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') : IsHomotopyCartesian S a x x' b ↔
      S.IsConflation (biprod.lift a x) (biprod.desc x' (-b)) := Iff.rfl

/-- Simp characterization of `IsHomotopyCartesian`. -/
@[simp] theorem isHomotopyCartesian_iff (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') : IsHomotopyCartesian S a x x' b ↔
      S.IsConflation (biprod.lift a x) (biprod.desc x' (-b)) := Iff.rfl

/-- A square is homotopy cartesian iff it admits some differential `θ`. -/
theorem isHomotopyCartesian_iff_exists_differential (S : ExtriangulatedStructure.{w} C)
    {A B A' B' : C} (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsHomotopyCartesian S a x x' b ↔
      ∃ θ : (S.E.obj (Opposite.op B')).obj A, IsHomotopyCartesianWith S a x x' b θ := Iff.rfl

/-- Any differential witness certifies that the square is homotopy cartesian. -/
theorem IsHomotopyCartesianWith.isHomotopyCartesian {S : ExtriangulatedStructure.{w} C}
    {A B A' B' : C} {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'}
    {θ : (S.E.obj (Opposite.op B')).obj A} (h : IsHomotopyCartesianWith S a x x' b θ) :
    IsHomotopyCartesian S a x x' b := ⟨θ, h⟩

/-- Any square homotopy cartesian with differential `θ` commutes (`a ≫ x' = x ≫ b`). -/
theorem IsHomotopyCartesianWith.commSq {S : ExtriangulatedStructure.{w} C} {A B A' B' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} {θ : (S.E.obj (Opposite.op B')).obj A}
    (h : IsHomotopyCartesianWith S a x x' b θ) : CommSq a x x' b :=
  ⟨(PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff a x x' b).mp
    (S.comp_eq_zero_of_realizes h)⟩

/-- Commutativity `a ≫ x' = x ≫ b` extracted from `IsHomotopyCartesianWith`. -/
theorem IsHomotopyCartesianWith.comm {S : ExtriangulatedStructure.{w} C} {A B A' B' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} {θ : (S.E.obj (Opposite.op B')).obj A}
    (h : IsHomotopyCartesianWith S a x x' b θ) : a ≫ x' = x ≫ b := h.commSq.w

/-- Any homotopy cartesian square automatically commutes (`a ≫ x' = x ≫ b`). -/
theorem IsHomotopyCartesian.commSq {S : ExtriangulatedStructure.{w} C} {A B A' B' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} (h : IsHomotopyCartesian S a x x' b) :
    CommSq a x x' b :=
  let ⟨_, hθ⟩ := (isHomotopyCartesian_iff_exists_differential S a x x' b).mp h; hθ.commSq

/-- Commutativity `a ≫ x' = x ≫ b` extracted from `IsHomotopyCartesian`. -/
theorem IsHomotopyCartesian.comm {S : ExtriangulatedStructure.{w} C} {A B A' B' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} (h : IsHomotopyCartesian S a x x' b) :
    a ≫ x' = x ≫ b := h.commSq.w

/-- Isomorphism invariance of `IsHomotopyCartesianWith` along corner isomorphisms. -/
theorem isHomotopyCartesianWith_of_iso {S : ExtriangulatedStructure.{w} C}
    {A B A' B' A₀ B₀ A'₀ B'₀ : C} {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'}
    {a₀ : A₀ ⟶ A'₀} {x₀ : A₀ ⟶ B₀} {x'₀ : A'₀ ⟶ B'₀} {b₀ : B₀ ⟶ B'₀}
    (e₁ : A ≅ A₀) (e₂ : B ≅ B₀) (e₃ : A' ≅ A'₀) (e₄ : B' ≅ B'₀)
    (ha : a ≫ e₃.hom = e₁.hom ≫ a₀) (hx : x ≫ e₂.hom = e₁.hom ≫ x₀)
    (hx' : e₃.hom ≫ x'₀ = x' ≫ e₄.hom) (hb : e₂.hom ≫ b₀ = b ≫ e₄.hom)
    {θ : (S.E.obj (Opposite.op B')).obj A} (h : IsHomotopyCartesianWith S a x x' b θ) :
    IsHomotopyCartesianWith S a₀ x₀ x'₀ b₀ (S.pushforward e₁.hom (S.pullback e₄.inv θ)) :=
  S.realizes_of_iso e₁ (biprod.mapIso e₃ e₂) e₄
    (by dsimp; apply biprod.hom_ext <;> simp [ha, hx])
    (by dsimp; apply biprod.hom_ext' <;> simp [hx', hb])
    (by simp only [isExtMorphism_iff, extPushforward_extPullback, ← extPullback_comp,
      e₄.hom_inv_id, extPullback_id]) h

/-- Isomorphism invariance of `IsHomotopyCartesian` along corner isomorphisms. -/
theorem isHomotopyCartesian_of_iso {S : ExtriangulatedStructure.{w} C}
    {A B A' B' A₀ B₀ A'₀ B'₀ : C} {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'}
    {a₀ : A₀ ⟶ A'₀} {x₀ : A₀ ⟶ B₀} {x'₀ : A'₀ ⟶ B'₀} {b₀ : B₀ ⟶ B'₀}
    (e₁ : A ≅ A₀) (e₂ : B ≅ B₀) (e₃ : A' ≅ A'₀) (e₄ : B' ≅ B'₀)
    (ha : a ≫ e₃.hom = e₁.hom ≫ a₀) (hx : x ≫ e₂.hom = e₁.hom ≫ x₀)
    (hx' : e₃.hom ≫ x'₀ = x' ≫ e₄.hom) (hb : e₂.hom ≫ b₀ = b ≫ e₄.hom)
    (h : IsHomotopyCartesian S a x x' b) : IsHomotopyCartesian S a₀ x₀ x'₀ b₀ :=
  let ⟨_, hθ⟩ := (isHomotopyCartesian_iff_exists_differential S a x x' b).mp h
  ⟨_, isHomotopyCartesianWith_of_iso e₁ e₂ e₃ e₄ ha hx hx' hb hθ⟩

private def negReflIso (X : C) : X ≅ X := ⟨-𝟙 X, -𝟙 X, by simp, by simp⟩

private lemma flip_aux (S : ExtriangulatedStructure.{w} C) {A X Y B' : C}
    (f₁ : A ⟶ X) (f₂ : A ⟶ Y) (g₁ : X ⟶ B') (g₂ : Y ⟶ B')
    {θ : (S.E.obj (Opposite.op B')).obj A} (h : IsHomotopyCartesianWith S f₁ f₂ g₁ g₂ θ) :
    IsHomotopyCartesianWith S f₂ f₁ g₂ g₁ (-θ) :=
  S.realizes_of_iso (T := ⟨X ⊞ Y, biprod.lift f₁ f₂, biprod.desc g₁ (-g₂)⟩)
    (T' := ⟨Y ⊞ X, biprod.lift f₂ f₁, biprod.desc g₂ (-g₁)⟩) (δ' := -θ)
    (Iso.refl A) (biprod.braiding X Y) (negReflIso B')
    (by dsimp; apply biprod.hom_ext <;> simp)
    (by dsimp; apply biprod.hom_ext' <;> simp [negReflIso])
    (by simp [isExtMorphism_iff, negReflIso]) h

/-- Transposing a homotopy cartesian square across its diagonal negates the differential:
`(a, x, x', b)` has differential `θ` iff `(x, a, b, x')` has differential `-θ`. -/
theorem isHomotopyCartesianWith_flip_iff (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B')
    (θ : (S.E.obj (Opposite.op B')).obj A) :
    IsHomotopyCartesianWith S x a b x' (-θ) ↔ IsHomotopyCartesianWith S a x x' b θ :=
  ⟨fun h ↦ by simpa using flip_aux S x a b x' h, flip_aux S a x x' b⟩

/-- Transposing `(a, x, x', b)` with differential `θ` yields `(x, a, b, x')` with `-θ`. -/
theorem IsHomotopyCartesianWith.flip {S : ExtriangulatedStructure.{w} C} {A B A' B' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} {θ : (S.E.obj (Opposite.op B')).obj A}
    (h : IsHomotopyCartesianWith S a x x' b θ) : IsHomotopyCartesianWith S x a b x' (-θ) :=
  flip_aux S a x x' b h

/-- Transposing a homotopy cartesian square preserves `IsHomotopyCartesian`. -/
theorem isHomotopyCartesian_flip_iff (S : ExtriangulatedStructure.{w} C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsHomotopyCartesian S x a b x' ↔ IsHomotopyCartesian S a x x' b :=
  ⟨fun ⟨θ, hθ⟩ ↦ ⟨-θ, (isHomotopyCartesianWith_flip_iff S a x x' b (-θ)).mp (by simpa using hθ)⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨-θ, flip_aux S a x x' b hθ⟩⟩

end HomotopyCartesianDefs

section ModelCharacterizations

/-- In `ofAbelian C`, a square is homotopy cartesian iff it is bicartesian. -/
theorem isHomotopyCartesian_ofAbelian_iff_bicartesianSq {C : Type u} [Category.{v} C] [Abelian C]
    {A B A' B' : C} (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsHomotopyCartesian (ofAbelian C) a x x' b ↔ BicartesianSq a x x' b := by
  rw [isHomotopyCartesian_iff, ofAbelian_isConflation_iff, bicartesianSq_iff_shortExact]

/-- In `ofExactStructure E`, a square is homotopy cartesian iff its biproduct short complex is an
`E`-conflation. -/
theorem isHomotopyCartesian_ofExactStructure_iff_conflation
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsHomotopyCartesian (ofExactStructure E) a x x' b ↔
      ∃ h : biprod.lift a x ≫ biprod.desc x' (-b) = 0,
        E.Conflation (ShortComplex.mk (biprod.lift a x) (biprod.desc x' (-b)) h) := by
  rw [isHomotopyCartesian_iff, ofExactStructure_isConflation_iff]

/-- In `ofExactStructure E`, a commutative square whose bottom map `x'` is a deflation is
homotopy cartesian iff it is a pullback square. -/
theorem isHomotopyCartesian_ofExactStructure_iff_isPullback_of_isDeflation
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) {A B A' B' : C} {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'}
    {b : B ⟶ B'} (sq : CommSq a x x' b) (hx' : E.IsDeflation x') :
    IsHomotopyCartesian (ofExactStructure E) a x x' b ↔ IsPullback a x x' b := by
  rw [isHomotopyCartesian_iff, ofExactStructure_isConflation_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ (E.conflation_shortComplex'_iff_isPullback sq hx').mp hc,
    fun hp ↦ ⟨sq.shortComplex'.zero, (E.conflation_shortComplex'_iff_isPullback sq hx').mpr hp⟩⟩

/-- In `ofExactStructure E`, a commutative square whose bottom map `x'` is a deflation is
homotopy cartesian iff it is bicartesian. -/
theorem isHomotopyCartesian_ofExactStructure_iff_bicartesianSq_of_isDeflation
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : TauCeti.ExactStructure C) {A B A' B' : C} {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'}
    {b : B ⟶ B'} (sq : CommSq a x x' b) (hx' : E.IsDeflation x') :
    IsHomotopyCartesian (ofExactStructure E) a x x' b ↔ BicartesianSq a x x' b := by
  rw [isHomotopyCartesian_ofExactStructure_iff_isPullback_of_isDeflation E sq hx']
  exact ⟨E.bicartesianSq_of_isPullback_of_isDeflation hx', fun hbc ↦ hbc.toIsPullback⟩

/-- In `ofTriangulated C`, `(a, x, x', b)` is homotopy cartesian with differential `θ` iff
`A ⟶[a, x] A' ⊞ B ⟶[x', -b] B' ⟶[θ] A[1]` is distinguished (Neeman's characterization). -/
theorem isHomotopyCartesianWith_ofTriangulated_iff
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A B A' B' : C}
    (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') (θ : B' ⟶ A⟦(1 : ℤ)⟧) :
    IsHomotopyCartesianWith (ofTriangulated C) a x x' b θ ↔
      Triangle.mk (biprod.lift a x) (biprod.desc x' (-b)) θ ∈ distTriang C := by
  change (ofTriangulated C).Realizes θ ⟨A' ⊞ B, biprod.lift a x, biprod.desc x' (-b)⟩ ↔ _
  rw [ofTriangulated_realizes_iff]

/-- In `ofTriangulated C`, `(a, x, x', b)` is homotopy cartesian iff
`A ⟶[a, x] A' ⊞ B ⟶[x', -b] B'` extends to a distinguished triangle in `C`. -/
theorem isHomotopyCartesian_ofTriangulated_iff
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A B A' B' : C} (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') :
    IsHomotopyCartesian (ofTriangulated C) a x x' b ↔ ∃ θ : B' ⟶ A⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift a x) (biprod.desc x' (-b)) θ ∈ distTriang C := by
  rw [isHomotopyCartesian_iff, ofTriangulated_isConflation_iff]

end ModelCharacterizations

section ExtriangulatedTerminology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (S : ExtriangulatedStructure.{w} C)

/-- `A ⟶[x] B ⟶[y] C₀` is a conflation iff it realizes some extension `δ`. -/
theorem isConflation_iff_realizes {A B C₀ : C} (x : A ⟶ B) (y : B ⟶ C₀) : S.IsConflation x y ↔
    ∃ δ : (S.E.obj (Opposite.op C₀)).obj A, S.Realizes δ ⟨B, x, y⟩ := S.isConflation_iff x y

/-- `x : A ⟶ B` is an inflation iff it extends to a conflation `A ⟶ B ⟶ C₀`. -/
theorem isInflation_iff_conflation {A B : C} (x : A ⟶ B) :
    S.IsInflation x ↔ ∃ (C₀ : C) (y : B ⟶ C₀), S.IsConflation x y := S.isInflation_iff x

/-- `y : B ⟶ C₀` is a deflation iff it extends to a conflation `A ⟶ B ⟶ C₀`. -/
theorem isDeflation_iff_conflation {B C₀ : C} (y : B ⟶ C₀) :
    S.IsDeflation y ↔ ∃ (A : C) (x : A ⟶ B), S.IsConflation x y := S.isDeflation_iff y

/-- `(a, b, c)` is a morphism of $\mathbb{E}$-triangles `T ⟶ T'` iff the left and right squares
commute and `a_* T.ext = c^* T'.ext`. -/
theorem isExtMorphism_iff_etriangleHom {T T' : S.ETriangle}
    (a : T.obj₁ ⟶ T'.obj₁) (b : T.obj₂ ⟶ T'.obj₂) (c : T.obj₃ ⟶ T'.obj₃) :
    (∃ φ : T ⟶ T', φ.hom₁ = a ∧ φ.hom₂ = b ∧ φ.hom₃ = c) ↔
      T.hom₁ ≫ b = a ≫ T'.hom₁ ∧ b ≫ T'.hom₂ = T.hom₂ ≫ c ∧
        S.IsExtMorphism T.ext T'.ext a c :=
  ⟨fun ⟨φ, h₁, h₂, h₃⟩ ↦ ⟨h₁ ▸ h₂ ▸ φ.comm₁₂, h₂ ▸ h₃ ▸ φ.comm₂₃, h₁ ▸ h₃ ▸ φ.isExtMorphism⟩,
    fun ⟨h₁₂, h₂₃, hext⟩ ↦ ⟨⟨a, b, c, h₁₂, h₂₃, hext⟩, rfl, rfl, rfl⟩⟩

end ExtriangulatedTerminology

section DualNoetherAndLemma31

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Dual octahedral conflation composition lemma (dual of Nakaoka–Palu): given conflations
`C₀ ⟶[f'] B ⟶[f] A`, `F ⟶[g'] D ⟶[g] A`, and `D ⟶[h'] B ⟶[h] E` with `h' ≫ f = g`, there
exist `y : F ⟶ C₀` and `δ ∈ E(E, F)` realizing `F ⟶[y] C₀ ⟶[f' ≫ h] E` such that
`y ≫ f' = g' ≫ h'`, `g'_* δ = δh`, and `y_* δg = δf`. -/
theorem exists_noether_comp_dual (S : ExtriangulatedStructure.{w} C) {A B C₀ D E F : C}
    {f : B ⟶ A} {f' : C₀ ⟶ B} {g : D ⟶ A} {g' : F ⟶ D} {h : B ⟶ E} {h' : D ⟶ B}
    {δf : (S.E.obj (Opposite.op A)).obj C₀} {δg : (S.E.obj (Opposite.op A)).obj F}
    {δh : (S.E.obj (Opposite.op E)).obj D}
    (hf : S.Realizes δf ⟨B, f', f⟩) (hg : S.Realizes δg ⟨D, g', g⟩)
    (hh : S.Realizes δh ⟨B, h', h⟩) (hcomp : h' ≫ f = g) :
    ∃ (y : F ⟶ C₀) (δ : (S.E.obj (Opposite.op E)).obj F),
      S.Realizes δ ⟨C₀, y, f' ≫ h⟩ ∧
      y ≫ f' = g' ≫ h' ∧ S.pushforward g' δ = δh ∧ S.pushforward y δg = δf := by
  obtain ⟨yop, δ, hδ, hycomp, hδh, hδf⟩ := S.op.exists_noether_comp
    ((S.op_realizes_op_iff δf ⟨B, f', f⟩).mpr hf)
    ((S.op_realizes_op_iff δg ⟨D, g', g⟩).mpr hg)
    ((S.op_realizes_op_iff δh ⟨B, h', h⟩).mpr hh) (Quiver.Hom.unop_inj hcomp)
  have hseq : (⟨C₀, yop.unop, f' ≫ h⟩ : ThreeTermSeq C F E).op =
      ⟨Opposite.op C₀, h.op ≫ f'.op, yop⟩ := by ext <;> simp
  exact ⟨yop.unop, δ, (S.op_realizes_op_iff δ ⟨C₀, yop.unop, f' ≫ h⟩).mp (hseq ▸ hδ),
    Quiver.Hom.op_inj (by simpa using hycomp), hδh, hδf⟩

private lemma exists_neg_id_aux (S : ExtriangulatedStructure.{w} C) {A B A' B' C' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} {y' : B' ⟶ C'}
    {θ : (S.E.obj (Opposite.op B')).obj A} {δ' : (S.E.obj (Opposite.op C')).obj A'}
    (hsq : IsHomotopyCartesianWith S a x x' b θ) (hbot : S.Realizes δ' ⟨B', x', y'⟩) :
    ∃ δ₀ : (S.E.obj (Opposite.op C')).obj A,
      S.Realizes δ₀ ⟨B, x, -(b ≫ y')⟩ ∧ S.pushforward a δ₀ = -δ' ∧ S.pullback y' δ₀ = θ := by
  obtain ⟨E₀, h₀, d₀, e₀, δ'', hδ'', he₀x', hd₀h, hd₀e₀, he₀δ'', hy'δ''⟩ := S.et4Op hbot hsq
  have hx'_pull : S.pullback x' θ = 0 := by
    rw [show x' = (biprod.inl : A' ⟶ A' ⊞ B) ≫ biprod.desc x' (-b) by simp,
      extPullback_comp, S.pullback_hom₂_ext hsq, map_zero]
  rw [hx'_pull] at hd₀e₀
  obtain ⟨b₀, hb₀₁, hb₀₂⟩ := S.realizes_lift
    (show S.IsExtMorphism (0 : (S.E.obj (Opposite.op A')).obj A) 0 (𝟙 A) (𝟙 A') by simp)
    (S.split_realizes A A') hd₀e₀
  have hb₀_iso : IsIso b₀ :=
    let φ0 : S.ETriangle := ⟨A, A ⊞ A', A', biprod.inl, biprod.snd, 0, S.split_realizes A A'⟩
    let m0 : φ0 ⟶ ⟨A, E₀, A', d₀, e₀, 0, hd₀e₀⟩ := ⟨𝟙 A, b₀, 𝟙 A', hb₀₁, hb₀₂, by simp [φ0]⟩
    have : IsIso m0.hom₁ := inferInstanceAs (IsIso (𝟙 A))
    have : IsIso m0.hom₃ := inferInstanceAs (IsIso (𝟙 A'))
    m0.isIso_hom₂_of_isIso_hom₁_hom₃
  let h₁ : A ⊞ A' ⟶ A' ⊞ B := b₀ ≫ h₀
  have hb₀d₀ : biprod.inl ≫ b₀ = d₀ := by simpa using hb₀₁
  have hb₀e₀ : b₀ ≫ e₀ = biprod.snd := by simpa using hb₀₂
  have h₁_inl : biprod.inl ≫ h₁ = biprod.lift a x := by rw [← Category.assoc, hb₀d₀, hd₀h]
  have hdiff : (biprod.inr ≫ h₁ - biprod.inl) ≫ biprod.desc x' (-b) = 0 := by
    have hc : (biprod.inr ≫ (b₀ ≫ h₀)) ≫ biprod.desc x' (-b) = x' := by
      rw [Category.assoc, Category.assoc, ← he₀x', ← Category.assoc b₀, hb₀e₀]; simp
    rw [Preadditive.sub_comp, hc, biprod.inl_desc, sub_self]
  obtain ⟨r, hr⟩ := S.exists_comp_hom₁_eq_of_comp_hom₂_eq_zero hsq hdiff
  let α : A ⊞ A' ≅ A ⊞ A' :=
    { hom := biprod.desc biprod.inl (biprod.inr - r ≫ biprod.inl)
      inv := biprod.desc biprod.inl (biprod.inr + r ≫ biprod.inl)
      hom_inv_id := by
        apply biprod.hom_ext' <;> simp only [← Category.assoc, biprod.inl_desc, biprod.inr_desc]
        · rw [Category.comp_id]
        · rw [Preadditive.sub_comp, biprod.inr_desc, Category.assoc, biprod.inl_desc]
          abel_nf; exact (Category.comp_id _).symm
      inv_hom_id := by
        apply biprod.hom_ext' <;> simp only [← Category.assoc, biprod.inl_desc, biprod.inr_desc]
        · rw [Category.comp_id]
        · rw [Preadditive.add_comp, biprod.inr_desc, Category.assoc, biprod.inl_desc]
          abel_nf; exact (Category.comp_id _).symm }
  let h₂ : A ⊞ A' ⟶ A' ⊞ B := α.hom ≫ h₁
  have h₂_inl : biprod.inl ≫ h₂ = biprod.lift a x := by
    rw [← Category.assoc, show biprod.inl ≫ α.hom = biprod.inl by simp [α], h₁_inl]
  have h₂_inr : biprod.inr ≫ h₂ = biprod.inl := by
    rw [← Category.assoc, show biprod.inr ≫ α.hom = biprod.inr - r ≫ biprod.inl by simp [α],
      Preadditive.sub_comp, Category.assoc, h₁_inl, hr]; abel
  let eαb₀ : A ⊞ A' ≅ E₀ := α.trans (asIso b₀)
  let δ₂ : (S.E.obj (Opposite.op C')).obj (A ⊞ A') := S.pushforward eαb₀.inv δ''
  have hδ₂ : S.Realizes δ₂ ⟨A' ⊞ B, h₂, biprod.desc x' (-b) ≫ y'⟩ := by
    refine S.realizes_of_iso eαb₀.symm (Iso.refl (A' ⊞ B)) (Iso.refl C') ?_ (by simp)
      (by simp [δ₂, isExtMorphism_iff]) hδ''
    dsimp [h₂, h₁, eαb₀]; rw [Category.assoc, ← Category.assoc α.inv, Iso.inv_hom_id,
      Category.id_comp, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
  have hδ₂_snd : S.pushforward biprod.snd δ₂ = δ' := by
    have hinv : eαb₀.inv ≫ biprod.snd = e₀ := by
      rw [Iso.inv_comp_eq]; dsimp [eαb₀]; rw [Category.assoc, hb₀e₀]
      apply biprod.hom_ext' <;> simp [α]
    dsimp [δ₂]; rw [← extPushforward_comp, hinv, he₀δ'']
  have hδ₂_fst_y' : S.pullback y' (S.pushforward biprod.fst δ₂) = θ := by
    have hd₀_inv : d₀ ≫ eαb₀.inv = biprod.inl := by
      rw [Iso.comp_inv_eq]; dsimp [eαb₀]
      rw [← Category.assoc, show biprod.inl ≫ α.hom = biprod.inl by simp [α]]; exact hb₀d₀.symm
    rw [extPullback_extPushforward, show S.pullback y' δ₂ = S.pushforward biprod.inl θ by
      dsimp [δ₂]; rw [extPullback_extPushforward, hy'δ'', ← extPushforward_comp, hd₀_inv],
      ← extPushforward_comp, biprod.inl_fst, extPushforward_id]
  obtain ⟨C₁, k₁, d₁, e₁, δ''₁, hδ''₁, hfd₁, hk₁e₁, hd₁e₁, _, _⟩ :=
    S.et4 (δ' := δ₂) (S.split_swap_realizes A' A) hδ₂
  have hδ''₁_inl : S.Realizes δ''₁ ⟨A' ⊞ B, biprod.inl, k₁⟩ := by
    change S.realization δ''₁ = ThreeTermSeqClass.mk ⟨A' ⊞ B, biprod.inr ≫ h₂, k₁⟩ at hδ''₁
    rwa [h₂_inr] at hδ''₁
  obtain ⟨u, huext, huk₁⟩ :=
    S.realizes_et3 hδ''₁_inl (S.split_realizes A' B) (a := 𝟙 A') (b := 𝟙 (A' ⊞ B)) (by simp)
  dsimp at huk₁; rw [Category.id_comp] at huk₁
  have hu_iso : IsIso u :=
    let φ0 : S.ETriangle := ⟨A', A' ⊞ B, C₁, biprod.inl, k₁, δ''₁, hδ''₁_inl⟩
    let m0 : φ0 ⟶ ⟨A', A' ⊞ B, B, biprod.inl, biprod.snd, 0, S.split_realizes A' B⟩ :=
      ⟨𝟙 A', 𝟙 (A' ⊞ B), u, by simp [φ0], by dsimp [φ0]; rw [huk₁, Category.id_comp], huext⟩
    have : IsIso m0.hom₁ := inferInstanceAs (IsIso (𝟙 A'))
    have : IsIso m0.hom₂ := inferInstanceAs (IsIso (𝟙 (A' ⊞ B)))
    m0.isIso_hom₃_of_isIso_hom₁_hom₂
  let δ₀ : (S.E.obj (Opposite.op C')).obj A := S.pushforward biprod.fst δ₂
  have hδ₀_real : S.Realizes δ₀ ⟨B, x, -(b ≫ y')⟩ := by
    refine S.realizes_of_iso (T := ⟨C₁, d₁, e₁⟩) (Iso.refl A) (asIso u) (Iso.refl C') ?_ ?_
      (by simp [δ₀]) hd₁e₁
    · have hd₁ := congrArg (fun m : A ⊞ A' ⟶ C₁ ↦ biprod.inl ≫ m) hfd₁
      rw [← Category.assoc, biprod.inl_fst, Category.id_comp, ← Category.assoc, h₂_inl] at hd₁
      dsimp [asIso]; rw [Category.id_comp, hd₁, Category.assoc, huk₁, biprod.lift_snd]
    · dsimp [asIso]; rw [Category.comp_id, ← IsIso.eq_inv_comp]; symm
      calc inv u ≫ e₁ = (biprod.inr ≫ biprod.snd) ≫ (inv u ≫ e₁) := by simp
        _ = biprod.inr ≫ (k₁ ≫ u) ≫ (inv u ≫ e₁) := by rw [← huk₁, Category.assoc]
        _ = -(b ≫ y') := by simp [Category.assoc, hk₁e₁, Preadditive.neg_comp]
  have hpush_a : S.pushforward a δ₀ = -δ' := eq_neg_of_add_eq_zero_left (by
    have hdesc : biprod.desc a (𝟙 A') = h₂ ≫ biprod.fst := by
      apply biprod.hom_ext' <;> simp [← Category.assoc, h₂_inl, h₂_inr]
    calc S.pushforward a δ₀ + δ'
        = S.pushforward (biprod.fst ≫ a + biprod.snd ≫ 𝟙 A') δ₂ := by
            rw [extPushforward_add, extPushforward_comp, extPushforward_comp, hδ₂_snd,
              extPushforward_id]
      _ = S.pushforward (biprod.desc a (𝟙 A')) δ₂ := by
            rw [show biprod.fst ≫ a + biprod.snd ≫ 𝟙 A' = biprod.desc a (𝟙 A') by
              apply biprod.hom_ext' <;> simp]
      _ = 0 := by rw [hdesc, extPushforward_comp, S.pushforward_hom₁_ext hδ₂, map_zero])
  exact ⟨δ₀, hδ₀_real, hpush_a, hδ₂_fst_y'⟩

/-- Sharp extension lemma (`(a, b, 𝟙 C')` form): given a homotopy cartesian square
`(a, x, x', b)` with differential `θ` and an $\mathbb{E}$-triangle
`A' ⟶[x'] B' ⟶[y'] C' ⟶[δ']`, the square extends along `y = b ≫ y'` to a morphism `(a, b, 𝟙 C')`
of $\mathbb{E}$-triangles satisfying `θ = -(y')^* δ`. -/
theorem exists_etriangleMorphism_id_of_homotopyCartesianWith
    (S : ExtriangulatedStructure.{w} C) {A B A' B' C' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} {y' : B' ⟶ C'}
    {θ : (S.E.obj (Opposite.op B')).obj A} {δ' : (S.E.obj (Opposite.op C')).obj A'}
    (hsq : IsHomotopyCartesianWith S a x x' b θ) (hbot : S.Realizes δ' ⟨B', x', y'⟩) :
    ∃ δ : (S.E.obj (Opposite.op C')).obj A,
      S.Realizes δ ⟨B, x, b ≫ y'⟩ ∧ S.IsExtMorphism δ δ' a (𝟙 C') ∧ θ = -(S.pullback y' δ) := by
  obtain ⟨δ₀, hδ₀, hpush, hpull⟩ := exists_neg_id_aux S hsq hbot
  exact ⟨-δ₀, S.realizes_of_iso (Iso.refl A) (Iso.refl B) (negReflIso C')
    (by simp) (by simp [negReflIso]) (by simp [isExtMorphism_iff, negReflIso]) hδ₀,
    by simp [isExtMorphism_iff, hpush], by simp [hpull]⟩

/-- Sign-adjusted extension lemma (`(a, b, -𝟙 C')` form): extending with second map
`y = -(b ≫ y')` gives a morphism `(a, b, -𝟙 C')` of $\mathbb{E}$-triangles satisfying
`θ = (y')^* δ`. -/
theorem exists_etriangleMorphism_neg_id_of_homotopyCartesianWith
    (S : ExtriangulatedStructure.{w} C) {A B A' B' C' : C}
    {a : A ⟶ A'} {x : A ⟶ B} {x' : A' ⟶ B'} {b : B ⟶ B'} {y' : B' ⟶ C'}
    {θ : (S.E.obj (Opposite.op B')).obj A} {δ' : (S.E.obj (Opposite.op C')).obj A'}
    (hsq : IsHomotopyCartesianWith S a x x' b θ) (hbot : S.Realizes δ' ⟨B', x', y'⟩) :
    ∃ δ : (S.E.obj (Opposite.op C')).obj A,
      S.Realizes δ ⟨B, x, -(b ≫ y')⟩ ∧ S.IsExtMorphism δ δ' a (-𝟙 C') ∧ θ = S.pullback y' δ := by
  obtain ⟨δ₀, hδ₀, hpush, hpull⟩ := exists_neg_id_aux S hsq hbot
  exact ⟨δ₀, hδ₀, by simp [isExtMorphism_iff, hpush], hpull.symm⟩

end DualNoetherAndLemma31

section Lemma31Counterexample

private abbrev ceA : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev ceB : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev ceA' : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 3)
private abbrev ceB' : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 9)
private abbrev ceC' : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 3)

private def ceX'Hom : ZMod 3 →+ ZMod 9 := ZMod.lift 3
  ⟨(3 : ℤ) • Int.castAddHom (ZMod 9), by change (3 : ℤ) • ((3 : ℕ) : ZMod 9) = 0; decide⟩

private def ceY'Hom : ZMod 9 →+ ZMod 3 :=
  ZMod.lift 9 ⟨Int.castAddHom (ZMod 3), by change ((9 : ℕ) : ZMod 3) = 0; decide⟩

private noncomputable def ceX : ceA ⟶ ceB := (3 : ℤ) • 𝟙 ceA
private noncomputable def ceAmap : ceA ⟶ ceA' :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap
private noncomputable def ceBmap : ceB ⟶ ceB' :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 9)).toIntLinearMap
private noncomputable def ceX' : ceA' ⟶ ceB' := ModuleCat.ofHom ceX'Hom.toIntLinearMap
private noncomputable def ceY' : ceB' ⟶ ceC' := ModuleCat.ofHom ceY'Hom.toIntLinearMap
private noncomputable def ceInl : ceA' ⟶ ceA' ⊞ ceB := biprod.inl
private noncomputable def ceInr : ceB ⟶ ceA' ⊞ ceB := biprod.inr
private noncomputable def ceFst : ceA' ⊞ ceB ⟶ ceA' := biprod.fst
private noncomputable def ceSnd : ceA' ⊞ ceB ⟶ ceB := biprod.snd

private lemma ceX'_coe (n : ℤ) : ceX' (n : ZMod 3) = ((3 * n : ℤ) : ZMod 9) := by
  change ceX'Hom (n : ZMod 3) = _; dsimp [ceX'Hom]; rw [ZMod.lift_coe]
  change (3 : ℤ) • (n : ZMod 9) = _; push_cast; ring

private lemma ceY'_coe (n : ℤ) : ceY' (n : ZMod 9) = (n : ZMod 3) := by
  change ceY'Hom (n : ZMod 9) = _; dsimp [ceY'Hom]; rw [ZMod.lift_coe]; rfl

private lemma ceLift_apply (n : ℤ) :
    (biprod.lift ceAmap ceX) n = ceInl (n : ZMod 3) + ceInr (3 * n) :=
  congrArg (fun φ : ceA ⟶ ceA' ⊞ ceB ↦ φ n)
    (show biprod.lift ceAmap ceX = ceAmap ≫ ceInl + ceX ≫ ceInr by
      apply biprod.hom_ext <;> simp [ceInl, ceInr])

private lemma ce_sq_comm : ceAmap ≫ ceX' = ceX ≫ ceBmap :=
  ModuleCat.hom_ext (LinearMap.ext fun n ↦ ceX'_coe n)

private lemma ce_bot_comp : ceX' ≫ ceY' = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun u ↦ ?_)
  obtain ⟨n, rfl⟩ := @ZMod.intCast_surjective 3 u; change ceY' (ceX' (n : ZMod 3)) = 0
  rw [ceX'_coe, ceY'_coe, Int.cast_mul, Int.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul]

private lemma ce_sq_comp : biprod.lift ceAmap ceX ≫ biprod.desc ceX' (-ceBmap) = 0 :=
  (PaperLib.CategoryTheory.Preabelian.biprod_lift_desc_neg_eq_zero_iff
    ceAmap ceX ceX' ceBmap).mpr ce_sq_comm

private lemma ce_shortExact_sq :
    (ShortComplex.mk (biprod.lift ceAmap ceX)
      (biprod.desc ceX' (-ceBmap)) ce_sq_comp).ShortExact := by
  have hmx : Mono ceX := (ModuleCat.mono_iff_injective ceX).mpr fun u v h ↦
    Int.eq_of_mul_eq_mul_left (by decide) h
  have heb : Epi ceBmap := (ModuleCat.epi_iff_surjective ceBmap).mpr (@ZMod.intCast_surjective 9)
  have : Epi (-ceBmap) := ⟨fun u v h ↦
    heb.left_cancellation u v (neg_inj.mp (by simpa [Preadditive.neg_comp] using h))⟩
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr fun w hw ↦ ?_)
    (mono_of_mono_fac (biprod.lift_snd ceAmap ceX))
    (epi_of_epi_fac (biprod.inr_desc ceX' (-ceBmap)))
  have htot : w = ceInl (ceFst w) + ceInr (ceSnd w) :=
    (congrArg (fun φ : ceA' ⊞ ceB ⟶ ceA' ⊞ ceB ↦ φ w) (biprod.total (X := ceA'))).symm
  have hdiff : ceX' (ceFst w) = ceBmap (ceSnd w) := by
    have hL : (biprod.desc ceX' (-ceBmap)) (ceInl (ceFst w)) = ceX' (ceFst w) :=
      congrArg (fun φ : ceA' ⟶ ceB' ↦ φ (ceFst w)) (biprod.inl_desc ceX' (-ceBmap))
    have hR : (biprod.desc ceX' (-ceBmap)) (ceInr (ceSnd w)) = -ceBmap (ceSnd w) :=
      congrArg (fun φ : ceB ⟶ ceB' ↦ φ (ceSnd w)) (biprod.inr_desc ceX' (-ceBmap))
    change (biprod.desc ceX' (-ceBmap)) w = 0 at hw
    rw [htot, map_add, hL, hR, ← sub_eq_add_neg] at hw; exact sub_eq_zero.mp hw
  obtain ⟨m, hm⟩ := @ZMod.intCast_surjective 3 (ceFst w); rw [← hm, ceX'_coe] at hdiff
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * m - ceSnd w) 9).mp
    (by change _ = (ceSnd w : ZMod 9) at hdiff; rw [Int.cast_sub, sub_eq_zero]; exact hdiff)
  simp only [Nat.cast_ofNat] at ht
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ ceSnd w := ⟨m - 3 * t, by omega⟩
  refine ⟨k, ?_⟩
  rw [ceLift_apply, show (k : ZMod 3) = ceFst w by
    rw [← hm, ← sub_eq_zero]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (k - m) 3).mpr ⟨-t, by omega⟩, ← hk, ← htot]

private lemma ce_shortExact_bot : (ShortComplex.mk ceX' ceY' ce_bot_comp).ShortExact := by
  have hmx : Mono ceX' := (ModuleCat.mono_iff_injective ceX').mpr fun u v h ↦ by
    obtain ⟨m, rfl⟩ := @ZMod.intCast_surjective 3 u
    obtain ⟨n, rfl⟩ := @ZMod.intCast_surjective 3 v; rw [ceX'_coe, ceX'_coe] at h
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * (m - n)) 9).mp
      (by rw [mul_sub, Int.cast_sub, sub_eq_zero]; exact h)
    simp only [Nat.cast_ofNat] at ht; rw [← sub_eq_zero]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (m - n) 3).mpr ⟨t, by omega⟩
  have hey : Epi ceY' := (ModuleCat.epi_iff_surjective ceY').mpr fun z ↦
    let ⟨n, hn⟩ := @ZMod.intCast_surjective 3 z; ⟨(n : ZMod 9), by rw [← hn, ceY'_coe]⟩
  refine ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff _).mpr fun z hz ↦ ?_) hmx hey
  obtain ⟨n, rfl⟩ := @ZMod.intCast_surjective 9 z; rw [ceY'_coe] at hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hz
  simp only [Nat.cast_ofNat] at hk; exact ⟨(k : ZMod 3), by rw [ceX'_coe, ← hk]⟩

private lemma ce_ext_mod9_invariant
    {e₁ e₂ : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).Extension ceB' ceA}
    (hrel : e₁.Rel e₂)
    {z₁ : e₁.obj} (hz₁ : e₁.g z₁ = (1 : ZMod 9)) {n₁ : ℤ} (hn₁ : e₁.f n₁ = (9 : ℤ) • z₁)
    {z₂ : e₂.obj} (hz₂ : e₂.g z₂ = (1 : ZMod 9)) {n₂ : ℤ} (hn₂ : e₂.f n₂ = (9 : ℤ) • z₂) :
    (n₁ : ZMod 9) = (n₂ : ZMod 9) := by
  rw [TauCeti.ExactStructure.Extension.rel_def] at hrel; obtain ⟨φ, hφ₁, hφ₂⟩ := hrel
  have hg : e₂.g (φ z₁ - z₂) = 0 := by
    rw [map_sub, show e₂.g (φ z₁) = e₁.g z₁ from congrArg (fun ψ : e₁.obj ⟶ ceB' ↦ ψ z₁) hφ₂,
      hz₁, hz₂, sub_self]
  obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).mp e₂.shortExact.exact (φ z₁ - z₂) hg
  have hf_eq : e₂.f n₁ = e₂.f (n₂ + 9 * m) := by
    have h1 : e₂.f n₁ = φ (e₁.f n₁) := (congrArg (fun ψ : ceA ⟶ e₂.obj ↦ ψ n₁) hφ₁).symm
    calc e₂.f n₁ = φ ((9 : ℤ) • z₁) := by rw [h1, hn₁]
      _ = (9 : ℤ) • φ z₁ := map_zsmul φ.hom 9 z₁
      _ = (9 : ℤ) • z₂ + (9 : ℤ) • e₂.f m := by rw [eq_add_of_sub_eq' hm.symm]; abel
      _ = e₂.f (n₂ + 9 * m) := by rw [← hn₂, ← map_zsmul e₂.f.hom, ← map_add]; rfl
  have hn : n₁ = n₂ + 9 * m := (ModuleCat.mono_iff_injective e₂.f).mp e₂.shortExact.mono_f hf_eq
  rw [hn, Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (9 : ZMod 9) = 0 by decide]; simp

/-- Genuine-carrier counterexample in `ofAbelian (ModuleCat.{0} ℤ)` disproving the unnegated
identity `θ = (y')^* δ` under `(a, b, 𝟙 C')`:
with `A = ℤ`, `B = ℤ`, `A' = ℤ/3ℤ`, `B' = ℤ/9ℤ`, `C' = ℤ/3ℤ`, both `θ ≠ 0` and `δ' ≠ 0`,
yet every extension `δ` realizing `⟨B, x, y⟩` with `y ≫ 𝟙 C' = b ≫ y'` satisfies
`θ ≠ (ofAbelian (ModuleCat.{0} ℤ)).pullback y' δ`. -/
theorem lemma3_1_unnegated_counterexample :
    ∃ (A B A' B' C' : ModuleCat.{0} ℤ)
      (a : A ⟶ A') (x : A ⟶ B) (x' : A' ⟶ B') (b : B ⟶ B') (y' : B' ⟶ C')
      (θ : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj (Opposite.op B')).obj A)
      (δ' : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj (Opposite.op C')).obj A'),
      Nontrivial A ∧ Nontrivial B ∧ Nontrivial A' ∧ Nontrivial B' ∧ Nontrivial C' ∧
      IsHomotopyCartesianWith (ofAbelian (ModuleCat.{0} ℤ)) a x x' b θ ∧
      (ofAbelian (ModuleCat.{0} ℤ)).Realizes δ' ⟨B', x', y'⟩ ∧ θ ≠ 0 ∧ δ' ≠ 0 ∧
      (∀ (δ : ((ofAbelian (ModuleCat.{0} ℤ)).E.obj (Opposite.op C')).obj A) (y : B ⟶ C'),
        y ≫ 𝟙 C' = b ≫ y' → (ofAbelian (ModuleCat.{0} ℤ)).Realizes δ ⟨B, x, y⟩ →
        θ ≠ (ofAbelian (ModuleCat.{0} ℤ)).pullback y' δ) := by
  let S := ofAbelian (ModuleCat.{0} ℤ)
  let E := TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)
  let eθ : E.Extension ceB' ceA := ⟨ceA' ⊞ ceB, biprod.lift ceAmap ceX,
    biprod.desc ceX' (-ceBmap), ce_sq_comp,
    (TauCeti.ExactStructure.abelian_conflation _).mpr ce_shortExact_sq⟩
  let eδ' : E.Extension ceC' ceA' := ⟨ceB', ceX', ceY', ce_bot_comp,
    (TauCeti.ExactStructure.abelian_conflation _).mpr ce_shortExact_bot⟩
  let θ : E.Ext1 ceB' ceA := TauCeti.ExactStructure.Ext1.mk eθ
  let δ' : E.Ext1 ceC' ceA' := TauCeti.ExactStructure.Ext1.mk eδ'
  have hθ_ne : θ ≠ 0 := by
    intro hz
    obtain ⟨r, hr⟩ := (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono eθ).mp hz
    have h1 : (r ((biprod.lift ceAmap ceX) (1 : ℤ)) : ℤ) = 1 :=
      congrArg (fun φ : ceA ⟶ ceA ↦ φ (1 : ℤ)) hr
    have hinl0 : (r (ceInl (1 : ZMod 3)) : ℤ) = 0 := (mul_eq_zero.mp (by
      change (3 : ℤ) • r (ceInl (1 : ZMod 3)) = 0
      rw [← map_zsmul r.hom, ← map_zsmul ceInl.hom,
        show (3 : ℤ) • (1 : ZMod 3) = 0 by decide, map_zero, map_zero])).resolve_left (by decide)
    have h3r : (r (ceInr (3 : ℤ)) : ℤ) = 3 * (r (ceInr (1 : ℤ)) : ℤ) := by
      change r (ceInr ((3 : ℤ) • (1 : ℤ))) = (3 : ℤ) • r (ceInr (1 : ℤ))
      rw [map_zsmul ceInr.hom, map_zsmul r.hom]
    rw [ceLift_apply, Int.cast_one, mul_one, map_add, hinl0, zero_add, h3r] at h1
    exact (by decide : ¬(3 : ℤ) ∣ 1) ⟨r (ceInr (1 : ℤ)), h1.symm⟩
  have hδ'_ne : δ' ≠ 0 := by
    intro hz
    obtain ⟨r, hr⟩ := (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitMono eδ').mp hz
    have h1 : r (ceX' ((1 : ℤ) : ZMod 3)) = (1 : ZMod 3) :=
      congrArg (fun φ : ceA' ⟶ ceA' ↦ φ (1 : ZMod 3)) hr
    rw [ceX'_coe, show ((3 * 1 : ℤ) : ZMod 9) = (3 : ℤ) • (1 : ZMod 9) by decide,
      map_zsmul r.hom] at h1
    exact (by decide : ∀ z : ZMod 3, (3 : ℤ) • z ≠ 1) _ h1
  refine ⟨ceA, ceB, ceA', ceB', ceC', ceAmap, ceX, ceX', ceBmap, ceY', θ, δ',
    ⟨⟨0, 1, zero_ne_one⟩⟩, ⟨⟨0, 1, zero_ne_one⟩⟩, ⟨⟨0, 1, by decide⟩⟩,
    ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩,
    (ofAbelian_realizes_iff θ _ _).mpr ⟨ce_sq_comp, ce_shortExact_sq, rfl⟩,
    (ofAbelian_realizes_iff δ' ceX' ceY').mpr ⟨ce_bot_comp, ce_shortExact_bot, rfl⟩,
    hθ_ne, hδ'_ne, ?_⟩
  intro δ y hy hreal heq; rw [Category.comp_id] at hy
  obtain ⟨hxy, hs, rfl⟩ := (ofAbelian_realizes_iff δ ceX y).mp hreal
  let eδ : E.Extension ceC' ceA :=
    ⟨ceB, ceX, y, hxy, (TauCeti.ExactStructure.abelian_conflation _).mpr hs⟩
  change TauCeti.ExactStructure.Ext1.mk eθ = _ at heq
  rw [ofAbelian_pullback_apply, TauCeti.ExactStructure.Ext1.pullback_mk,
    TauCeti.ExactStructure.Ext1.mk_eq_mk_iff] at heq
  let z₁ : eθ.obj := ceInr (-1 : ℤ)
  have hz₁ : eθ.g z₁ = (1 : ZMod 9) := by
    have h := congrArg (fun φ : ceB ⟶ ceB' ↦ φ (-1 : ℤ)) (biprod.inr_desc ceX' (-ceBmap))
    change eθ.g z₁ = -((-1 : ℤ) : ZMod 9) at h; rw [h]; decide
  have hn₁ : eθ.f (-3 : ℤ) = (9 : ℤ) • z₁ := by
    change (biprod.lift ceAmap ceX) (-3 : ℤ) = (9 : ℤ) • ceInr (-1 : ℤ)
    rw [ceLift_apply, show ((-3 : ℤ) : ZMod 3) = 0 by decide, map_zero, zero_add,
      ← map_zsmul ceInr.hom]; rfl
  let s : ceB ⟶ (eδ.pullback ceY').obj :=
    (eδ.isPullback ceY').lift (𝟙 ceB) ceBmap (by simp [eδ, hy])
  let z₂ : (eδ.pullback ceY').obj := s (1 : ℤ)
  have hz₂ : (eδ.pullback ceY').g z₂ = (1 : ZMod 9) := by
    change (s ≫ (eδ.pullback ceY').g) (1 : ℤ) = _; rw [(eδ.isPullback ceY').lift_snd]; decide
  have hs_eq : ((3 : ℤ) • 𝟙 ceA) ≫ (eδ.pullback ceY').f = (9 : ℤ) • s := by
    apply (eδ.isPullback ceY').hom_ext
    · rw [Category.assoc, eδ.pullback_f_pullbackFst ceY', Preadditive.zsmul_comp,
        Category.id_comp, Preadditive.zsmul_comp, (eδ.isPullback ceY').lift_fst]
      exact ModuleCat.hom_ext (LinearMap.ext fun n ↦ by change 3 * (3 * n) = 9 * n; ring)
    · rw [Category.assoc, (eδ.pullback ceY').zero, comp_zero, Preadditive.zsmul_comp,
        (eδ.isPullback ceY').lift_snd]
      exact ModuleCat.hom_ext (LinearMap.ext fun n ↦ by
        change (0 : ZMod 9) = (9 : ℤ) • (n : ZMod 9)
        rw [zsmul_eq_mul, show ((9 : ℤ) : ZMod 9) = 0 by decide, zero_mul])
  have hn₂ : (eδ.pullback ceY').f (3 : ℤ) = (9 : ℤ) • z₂ := by
    have h1 := congrArg (fun φ : ceA ⟶ (eδ.pullback ceY').obj ↦ φ (1 : ℤ)) hs_eq
    change (eδ.pullback ceY').f ((3 : ℤ) • (1 : ℤ)) = ((9 : ℤ) • s) (1 : ℤ) at h1
    simpa [z₂] using h1
  exact (by decide : ((-3 : ℤ) : ZMod 9) ≠ ((3 : ℤ) : ZMod 9))
    (ce_ext_mod9_invariant heq hz₁ hn₁ hz₂ hn₂)

end Lemma31Counterexample

end Papers.arxiv_2206_11429
