module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zeuner, Anders Mörtberg, "A Univalent
   Formalization of Constructive Affine Schemes", arXiv:2212.02902,
   https://arxiv.org/abs/2212.02902, DOI: https://doi.org/10.4230/LIPIcs.TYPES.2022.14. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.LatticeSheaf
public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Basic
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2212_02902.UniversalPresheaf

import Mathlib.RingTheory.Ideal.Span
import Papers.arxiv_2212_02902.KanExtension
import Papers.arxiv_2212_02902.Localizations
import Papers.arxiv_2212_02902.ZariskiSpectrum

/-!
# Sheaf Property of the Structure Sheaf on the Zariski Lattice

Formalization of the second half of Section 5 ("The structure sheaf") of *A Univalent Formalization
of Constructive Affine Schemes* (`arXiv:2212.02902`,
`structuresheaf.tex`), proving the unit-ideal covering limit lemma
(`oneIdealToLimLemma`), the sheaf property of $\mathcal{O}^B$ on basic opens (`mainThm`) via
general diagram isomorphism transfer in `Under (CommRingCat.of R)` using subsingleton hom-types
between localizations, and the main corollary that the right Kan extension $\mathcal{O}$ is a
lattice sheaf on `RingTheory.ZariskiLattice R`, together with concrete gluing witnesses over `ℤ`.

## Main declarations

- `Papers.arxiv_2212_02902.awaySheafDiagUnder`, `Papers.arxiv_2212_02902.awaySheafDiag`,
  `Papers.arxiv_2212_02902.awaySheafConeUnder`, `Papers.arxiv_2212_02902.awaySheafCone`:
  diagrams and cones of localizations $A \to A_{f_i} \to A_{f_i f_j}$.
- `Papers.arxiv_2212_02902.oneIdealToLimLemma`: `oneIdealToLimLemma`
  (`structuresheaf.tex`, Lemma 7), proving that any ring `A` covered by
  `f : Fin n → A` with `1 ∈ Ideal.span (Set.range f)` is the limit of `A_{f_i} → A_{f_i f_j}`.
- `Papers.arxiv_2212_02902.structureBasisPresheaf_isBasisSheaf`: `mainThm`
  (`structuresheaf.tex`, Theorem 2), proving `Order.IsBasisSheaf` for $\mathcal{O}^B$.
- `Papers.arxiv_2212_02902.structureSheaf_isLatticeSheaf`: Corollary 2
  (`structuresheaf.tex`, lines 316–318), proving `Order.IsLatticeSheaf (structureSheaf R)`.
- `Papers.arxiv_2212_02902.intSectionsInvTwoRingEquiv`,
  `Papers.arxiv_2212_02902.intGlobalSectionsRingEquiv`,
  `Papers.arxiv_2212_02902.int_glue_two_three`: concrete non-vacuity checks over `ℤ`.

## Source correspondence

- `structuresheaf.tex`, Section 5:
  - Lemma 7 (`oneIdealToLimLemma`, lines 188–202).
  - Theorem 2 (`mainThm`) and general diagram transfer (lines 211–329).
  - Corollary 2 (lattice-sheaf corollary, lines 316–318).

## Formalization Notes

- In `structureBasisPresheaf_isBasisSheaf` (`Theorem 2`), dependent `PathP` transport along
  localization squares is formalized via `isLimitOfUnderConeIso` in `Under (CommRingCat.of R)`
  using subsingleton hom-types between localizations, proved uniformly for arbitrary finite covers
  `Fin n`.
-/

public section

universe u

namespace Papers.arxiv_2212_02902

open CategoryTheory CategoryTheory.Limits Opposite RingTheory

section OneIdealLimit

variable {A : Type u} [CommRing A]

private noncomputable def awayLiftAlgHom {x y : A}
    (hx : IsUnit (algebraMap A (Localization.Away y) x)) :
    Localization.Away x →ₐ[A] Localization.Away y :=
  IsLocalization.Away.liftAlgHom (A := A) (R := A) (S := Localization.Away x)
    (P := Localization.Away y) x (f := Algebra.ofId A (Localization.Away y)) hx

private noncomputable def awayLiftUnder {x y : A}
    (hx : IsUnit (algebraMap A (Localization.Away y) x)) :
    CommRingCat.mkUnder (CommRingCat.of A) (Localization.Away x) ⟶
      CommRingCat.mkUnder (CommRingCat.of A) (Localization.Away y) :=
  (awayLiftAlgHom hx).toUnder

private lemma isUnit_away_mul_left (x y : A) :
    IsUnit (algebraMap A (Localization.Away (x * y)) x) :=
  isUnit_of_mul_isUnit_left (by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (x * y))

private lemma isUnit_away_mul_right (x y : A) :
    IsUnit (algebraMap A (Localization.Away (x * y)) y) :=
  isUnit_of_mul_isUnit_right (by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (x * y))

/-- Diagram `Order.SheafDiagOb n ⥤ Under (CommRingCat.of A)` assigning `A_{f_i}` and
`A_{f_i f_j}` to a finite tuple `f : Fin n → A`. -/
noncomputable abbrev awaySheafDiagUnder {n : ℕ} (f : Fin n → A) :
    Order.SheafDiagOb n ⥤ Under (CommRingCat.of A) where
  obj
    | .sing i => CommRingCat.mkUnder (CommRingCat.of A) (Localization.Away (f i))
    | .pair i j _ => CommRingCat.mkUnder (CommRingCat.of A) (Localization.Away (f i * f j))
  map
    | .id _ => 𝟙 _
    | @Order.SheafDiagHom.singPairLeft _ i j _ =>
        (IsLocalization.Away.liftAlgHom (A := A) (R := A)
          (S := Localization.Away (f i)) (P := Localization.Away (f i * f j))
          (f i) (f := Algebra.ofId A (Localization.Away (f i * f j)))
          (isUnit_of_mul_isUnit_left
            (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
              IsLocalization.Away.algebraMap_isUnit (f i * f j)))).toUnder
    | @Order.SheafDiagHom.singPairRight _ i j _ =>
        (IsLocalization.Away.liftAlgHom (A := A) (R := A)
          (S := Localization.Away (f j)) (P := Localization.Away (f i * f j))
          (f j) (f := Algebra.ofId A (Localization.Away (f i * f j)))
          (isUnit_of_mul_isUnit_right
            (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
              IsLocalization.Away.algebraMap_isUnit (f i * f j)))).toUnder
  map_id _ := rfl
  map_comp {x y z} g h := by
    cases g with
    | id => rfl
    | singPairLeft => cases h with | id => rfl
    | singPairRight => cases h with | id => rfl

/-- Underlying `CommRingCat` diagram `A_{f_i} → A_{f_i f_j} ← A_{f_j}` for `oneIdealToLimLemma`. -/
noncomputable abbrev awaySheafDiag {n : ℕ} (f : Fin n → A) :
    Order.SheafDiagOb n ⥤ CommRingCat.{u} :=
  awaySheafDiagUnder f ⋙ Under.forget (CommRingCat.of A)

/-- Canonical `Under (CommRingCat.of A)` cone with vertex `A` over `awaySheafDiagUnder f`. -/
noncomputable abbrev awaySheafConeUnder {n : ℕ} (f : Fin n → A) :
    Cone (awaySheafDiagUnder f) where
  pt := CommRingCat.mkUnder (CommRingCat.of A) A
  π :=
    { app
        | .sing i => (Algebra.ofId A (Localization.Away (f i))).toUnder
        | .pair i j _ => (Algebra.ofId A (Localization.Away (f i * f j))).toUnder
      naturality := by
        intro x y g
        cases g with
        | id =>
            change 𝟙 _ ≫ _ = _ ≫ (awaySheafDiagUnder f).map (𝟙 x)
            rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
        | singPairLeft =>
            rename_i i j _
            apply CommRingCat.mkUnder_ext
            intro a
            exact ((IsLocalization.Away.liftAlgHom (A := A) (R := A)
              (S := Localization.Away (f i)) (P := Localization.Away (f i * f j))
              (f i) (f := Algebra.ofId A (Localization.Away (f i * f j)))
              (isUnit_of_mul_isUnit_left
                (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
                  IsLocalization.Away.algebraMap_isUnit (f i * f j)))).commutes a).symm
        | singPairRight =>
            rename_i i j _
            apply CommRingCat.mkUnder_ext
            intro a
            exact ((IsLocalization.Away.liftAlgHom (A := A) (R := A)
              (S := Localization.Away (f j)) (P := Localization.Away (f i * f j))
              (f j) (f := Algebra.ofId A (Localization.Away (f i * f j)))
              (isUnit_of_mul_isUnit_right
                (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
                  IsLocalization.Away.algebraMap_isUnit (f i * f j)))).commutes a).symm }

/-- Canonical `CommRingCat` cone with vertex `A` over `awaySheafDiag f`. -/
noncomputable abbrev awaySheafCone {n : ℕ} (f : Fin n → A) : Cone (awaySheafDiag f) :=
  (Under.forget (CommRingCat.of A)).mapCone (awaySheafConeUnder f)

/-- Value of `awaySheafDiagUnder f` on singleton object `.sing i`. -/
lemma awaySheafDiagUnder_obj_sing {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (awaySheafDiagUnder f).obj (.sing i) =
      CommRingCat.mkUnder (CommRingCat.of A) (Localization.Away (f i)) := by
  rfl

/-- Value of `awaySheafDiagUnder f` on ordered pair object `.pair i j hlt`. -/
lemma awaySheafDiagUnder_obj_pair {n : ℕ} (f : Fin n → A) (i j : Fin n) (hlt : i < j) :
    (awaySheafDiagUnder f).obj (.pair i j hlt) =
      CommRingCat.mkUnder (CommRingCat.of A) (Localization.Away (f i * f j)) := by
  rfl

/-- Action of `awaySheafDiagUnder f` on `.singPairLeft hlt`. -/
lemma awaySheafDiagUnder_map_singPairLeft {n : ℕ} (f : Fin n → A)
    {i j : Fin n} (hlt : i < j) :
    (awaySheafDiagUnder f).map (Order.SheafDiagHom.singPairLeft hlt) =
      (IsLocalization.Away.liftAlgHom (A := A) (R := A)
        (S := Localization.Away (f i)) (P := Localization.Away (f i * f j))
        (f i) (f := Algebra.ofId A (Localization.Away (f i * f j)))
        (isUnit_of_mul_isUnit_left
          (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
            IsLocalization.Away.algebraMap_isUnit (f i * f j)))).toUnder := by
  rfl

/-- Action of `awaySheafDiagUnder f` on `.singPairRight hlt`. -/
lemma awaySheafDiagUnder_map_singPairRight {n : ℕ} (f : Fin n → A)
    {i j : Fin n} (hlt : i < j) :
    (awaySheafDiagUnder f).map (Order.SheafDiagHom.singPairRight hlt) =
      (IsLocalization.Away.liftAlgHom (A := A) (R := A)
        (S := Localization.Away (f j)) (P := Localization.Away (f i * f j))
        (f j) (f := Algebra.ofId A (Localization.Away (f i * f j)))
        (isUnit_of_mul_isUnit_right
          (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
            IsLocalization.Away.algebraMap_isUnit (f i * f j)))).toUnder := by
  rfl

/-- Definitional unfolding of `awaySheafDiag`. -/
lemma awaySheafDiag_def {n : ℕ} (f : Fin n → A) :
    awaySheafDiag f = awaySheafDiagUnder f ⋙ Under.forget (CommRingCat.of A) := by
  rfl

/-- Value of `awaySheafDiag f` on singleton object `.sing i`. -/
lemma awaySheafDiag_obj_sing {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (awaySheafDiag f).obj (.sing i) = CommRingCat.of (Localization.Away (f i)) := by
  rfl

/-- Value of `awaySheafDiag f` on ordered pair object `.pair i j hlt`. -/
lemma awaySheafDiag_obj_pair {n : ℕ} (f : Fin n → A) (i j : Fin n) (hlt : i < j) :
    (awaySheafDiag f).obj (.pair i j hlt) = CommRingCat.of (Localization.Away (f i * f j)) := by
  rfl

/-- Action of `awaySheafDiag f` on `.singPairLeft hlt`. -/
lemma awaySheafDiag_map_singPairLeft {n : ℕ} (f : Fin n → A)
    {i j : Fin n} (hlt : i < j) :
    (awaySheafDiag f).map (Order.SheafDiagHom.singPairLeft hlt) =
      CommRingCat.ofHom
        (IsLocalization.Away.liftAlgHom (A := A) (R := A)
          (S := Localization.Away (f i)) (P := Localization.Away (f i * f j))
          (f i) (f := Algebra.ofId A (Localization.Away (f i * f j)))
          (isUnit_of_mul_isUnit_left
            (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
              IsLocalization.Away.algebraMap_isUnit (f i * f j)))).toRingHom := by
  rfl

/-- Action of `awaySheafDiag f` on `.singPairRight hlt`. -/
lemma awaySheafDiag_map_singPairRight {n : ℕ} (f : Fin n → A)
    {i j : Fin n} (hlt : i < j) :
    (awaySheafDiag f).map (Order.SheafDiagHom.singPairRight hlt) =
      CommRingCat.ofHom
        (IsLocalization.Away.liftAlgHom (A := A) (R := A)
          (S := Localization.Away (f j)) (P := Localization.Away (f i * f j))
          (f j) (f := Algebra.ofId A (Localization.Away (f i * f j)))
          (isUnit_of_mul_isUnit_right
            (map_mul (algebraMap A (Localization.Away (f i * f j))) (f i) (f j) ▸
              IsLocalization.Away.algebraMap_isUnit (f i * f j)))).toRingHom := by
  rfl

/-- Vertex of `awaySheafConeUnder f`. -/
lemma awaySheafConeUnder_pt {n : ℕ} (f : Fin n → A) :
    (awaySheafConeUnder f).pt = CommRingCat.mkUnder (CommRingCat.of A) A := by
  rfl

/-- Singleton leg of `awaySheafConeUnder f`. -/
lemma awaySheafConeUnder_π_sing {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (awaySheafConeUnder f).π.app (.sing i) =
      (Algebra.ofId A (Localization.Away (f i))).toUnder := by
  rfl

/-- Pairwise-product leg of `awaySheafConeUnder f`. -/
lemma awaySheafConeUnder_π_pair {n : ℕ} (f : Fin n → A) (i j : Fin n) (hlt : i < j) :
    (awaySheafConeUnder f).π.app (.pair i j hlt) =
      (Algebra.ofId A (Localization.Away (f i * f j))).toUnder := by
  rfl

/-- Definitional unfolding of `awaySheafCone`. -/
lemma awaySheafCone_def {n : ℕ} (f : Fin n → A) :
    awaySheafCone f = (Under.forget (CommRingCat.of A)).mapCone (awaySheafConeUnder f) := by
  rfl

/-- Vertex of `awaySheafCone f`. -/
lemma awaySheafCone_pt {n : ℕ} (f : Fin n → A) :
    (awaySheafCone f).pt = CommRingCat.of A := by
  rfl

/-- Singleton leg of `awaySheafCone f`. -/
lemma awaySheafCone_π_sing {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (awaySheafCone f).π.app (.sing i) =
      CommRingCat.ofHom (algebraMap A (Localization.Away (f i))) := by
  rfl

/-- Pairwise-product leg of `awaySheafCone f`. -/
lemma awaySheafCone_π_pair {n : ℕ} (f : Fin n → A) (i j : Fin n) (hlt : i < j) :
    (awaySheafCone f).π.app (.pair i j hlt) =
      CommRingCat.ofHom (algebraMap A (Localization.Away (f i * f j))) := by
  rfl

private lemma exists_coeff_pow_sum_eq_one {n : ℕ} {f : Fin n → A}
    (hunit : (1 : A) ∈ Ideal.span (Set.range f)) (m : Fin n → ℕ) :
    ∃ d : Fin n → A, (∑ i : Fin n, d i * f i ^ m i) = 1 := by
  classical
  let I : Ideal A := Ideal.span (Set.range fun i : Fin n ↦ f i ^ m i)
  have hle : Ideal.span (Set.range f) ≤ I.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨m i, Ideal.subset_span ⟨i, rfl⟩⟩
  have hone_rad : (1 : A) ∈ I.radical := hle hunit
  obtain ⟨k, hk⟩ := hone_rad
  rw [one_pow, Ideal.mem_span_range_iff_exists_fun] at hk
  obtain ⟨d, hd⟩ := hk
  exact ⟨d, by simpa [smul_eq_mul] using hd⟩

private lemma injective_away_pi {n : ℕ} {f : Fin n → A}
    (hunit : (1 : A) ∈ Ideal.span (Set.range f)) {a₁ a₂ : A}
    (h : ∀ i : Fin n,
      algebraMap A (Localization.Away (f i)) a₁ =
        algebraMap A (Localization.Away (f i)) a₂) :
    a₁ = a₂ := by
  have hex : ∀ i : Fin n, ∃ m : ℕ, f i ^ m * a₁ = f i ^ m * a₂ := fun i ↦
    IsLocalization.Away.exists_of_eq (f i) (h i)
  choose m hm using hex
  obtain ⟨d, hd⟩ := exists_coeff_pow_sum_eq_one hunit m
  calc
    a₁ = (∑ i : Fin n, d i * f i ^ m i) * a₁ := by rw [hd, one_mul]
    _ = ∑ i : Fin n, d i * (f i ^ m i * a₁) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i : Fin n, d i * (f i ^ m i * a₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hm i]
    _ = (∑ i : Fin n, d i * f i ^ m i) * a₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = a₂ := by rw [hd, one_mul]

private lemma away_compat_all {n : ℕ} {f : Fin n → A}
    {B : Type u} [CommRing B] (φ : ∀ i : Fin n, B →+* Localization.Away (f i))
    (hcompat : ∀ {i j : Fin n} (_hlt : i < j),
      (awayLiftUnder (isUnit_away_mul_left (f i) (f j))).right.hom.comp (φ i) =
      (awayLiftUnder (isUnit_away_mul_right (f i) (f j))).right.hom.comp (φ j))
    (b : B) (i j : Fin n) :
    (awayLiftUnder (isUnit_away_mul_left (f i) (f j))).right.hom (φ i b) =
    (awayLiftUnder (isUnit_away_mul_right (f i) (f j))).right.hom (φ j b) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact DFunLike.congr_fun (hcompat hij) b
  · have hss : Subsingleton (Localization.Away (f i) →ₐ[A] Localization.Away (f i * f i)) :=
      IsLocalization.algHom_subsingleton (Submonoid.powers (f i))
    have heq : awayLiftAlgHom (isUnit_away_mul_left (f i) (f i)) =
        awayLiftAlgHom (isUnit_away_mul_right (f i) (f i)) := @Subsingleton.elim _ hss _ _
    exact DFunLike.congr_fun (congrArg AlgHom.toRingHom heq) (φ i b)
  · have hji := DFunLike.congr_fun (hcompat hij) b
    let e : Localization.Away (f j * f i) ≃ₐ[A] Localization.Away (f i * f j) :=
      locAwayBiInvEquiv
        (R := A) (f := f j * f i) (g := f i * f j)
        (by
          rw [mul_comm (f j) (f i)]
          exact IsLocalization.Away.algebraMap_isUnit (f i * f j))
        (by
          rw [mul_comm (f i) (f j)]
          exact IsLocalization.Away.algebraMap_isUnit (f j * f i))
    have h1 :
        e.toRingHom.comp (awayLiftAlgHom (isUnit_away_mul_left (f j) (f i))).toRingHom =
        (awayLiftAlgHom (isUnit_away_mul_right (f i) (f j))).toRingHom := by
      have hss : Subsingleton (Localization.Away (f j) →ₐ[A] Localization.Away (f i * f j)) :=
        IsLocalization.algHom_subsingleton (Submonoid.powers (f j))
      let lhs : Localization.Away (f j) →ₐ[A] Localization.Away (f i * f j) :=
        e.toAlgHom.comp (awayLiftAlgHom (isUnit_away_mul_left (f j) (f i)))
      let rhs : Localization.Away (f j) →ₐ[A] Localization.Away (f i * f j) :=
        awayLiftAlgHom (isUnit_away_mul_right (f i) (f j))
      exact congrArg AlgHom.toRingHom (@Subsingleton.elim _ hss lhs rhs)
    have h2 :
        e.toRingHom.comp (awayLiftAlgHom (isUnit_away_mul_right (f j) (f i))).toRingHom =
        (awayLiftAlgHom (isUnit_away_mul_left (f i) (f j))).toRingHom := by
      have hss : Subsingleton (Localization.Away (f i) →ₐ[A] Localization.Away (f i * f j)) :=
        IsLocalization.algHom_subsingleton (Submonoid.powers (f i))
      let lhs : Localization.Away (f i) →ₐ[A] Localization.Away (f i * f j) :=
        e.toAlgHom.comp (awayLiftAlgHom (isUnit_away_mul_right (f j) (f i)))
      let rhs : Localization.Away (f i) →ₐ[A] Localization.Away (f i * f j) :=
        awayLiftAlgHom (isUnit_away_mul_left (f i) (f j))
      exact congrArg AlgHom.toRingHom (@Subsingleton.elim _ hss lhs rhs)
    have hji' : awayLiftAlgHom (isUnit_away_mul_left (f j) (f i)) (φ j b) =
        awayLiftAlgHom (isUnit_away_mul_right (f j) (f i)) (φ i b) := hji
    change awayLiftAlgHom (isUnit_away_mul_left (f i) (f j)) (φ i b) =
      awayLiftAlgHom (isUnit_away_mul_right (f i) (f j)) (φ j b)
    calc
      awayLiftAlgHom (isUnit_away_mul_left (f i) (f j)) (φ i b)
        = e (awayLiftAlgHom (isUnit_away_mul_right (f j) (f i)) (φ i b)) :=
            (DFunLike.congr_fun h2 (φ i b)).symm
      _ = e (awayLiftAlgHom (isUnit_away_mul_left (f j) (f i)) (φ j b)) := by rw [hji']
      _ = awayLiftAlgHom (isUnit_away_mul_right (f i) (f j)) (φ j b) :=
            DFunLike.congr_fun h1 (φ j b)

private lemma glue_away_sections {n : ℕ} {f : Fin n → A}
    (hunit : (1 : A) ∈ Ideal.span (Set.range f))
    (x : ∀ i : Fin n, Localization.Away (f i))
    (hcompat : ∀ i j : Fin n,
      (awayLiftUnder (isUnit_away_mul_left (f i) (f j))).right.hom (x i) =
      (awayLiftUnder (isUnit_away_mul_right (f i) (f j))).right.hom (x j)) :
    ∃ a : A, ∀ i : Fin n, algebraMap A (Localization.Away (f i)) a = x i := by
  have hsurj : ∀ i : Fin n, ∃ (k : ℕ) (r : A),
      x i * algebraMap A (Localization.Away (f i)) (f i) ^ k =
        algebraMap A (Localization.Away (f i)) r :=
    fun i ↦ IsLocalization.Away.surj (f i) (x i)
  choose k r hr using hsurj
  let K : ℕ := Finset.univ.sup k
  let a' : Fin n → A := fun i ↦ r i * f i ^ (K - k i)
  have ha' : ∀ i : Fin n,
      x i * algebraMap A (Localization.Away (f i)) (f i ^ K) =
        algebraMap A (Localization.Away (f i)) (a' i) := by
    intro i
    have hik : k i + (K - k i) = K := Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))
    calc
      x i * algebraMap A (Localization.Away (f i)) (f i ^ K)
        = (x i * algebraMap A (Localization.Away (f i)) (f i) ^ k i) *
            algebraMap A (Localization.Away (f i)) (f i ^ (K - k i)) := by
            conv_lhs => rw [← hik]
            rw [pow_add, map_mul, map_pow, mul_assoc]
      _ = algebraMap A (Localization.Away (f i)) (r i) *
            algebraMap A (Localization.Away (f i)) (f i ^ (K - k i)) := by rw [hr i]
      _ = algebraMap A (Localization.Away (f i)) (a' i) := (map_mul _ _ _).symm
  have hij_eq : ∀ p : Fin n × Fin n,
      algebraMap A (Localization.Away (f p.1 * f p.2)) (a' p.1 * f p.2 ^ K) =
        algebraMap A (Localization.Away (f p.1 * f p.2)) (a' p.2 * f p.1 ^ K) := by
    rintro ⟨i, j⟩
    let φL := (awayLiftAlgHom (isUnit_away_mul_left (f i) (f j))).toRingHom
    let φR := (awayLiftAlgHom (isUnit_away_mul_right (f i) (f j))).toRingHom
    have hL : ∀ z : A, φL (algebraMap A (Localization.Away (f i)) z) =
        algebraMap A (Localization.Away (f i * f j)) z := fun z ↦
      (awayLiftAlgHom (isUnit_away_mul_left (f i) (f j))).commutes z
    have hR : ∀ z : A, φR (algebraMap A (Localization.Away (f j)) z) =
        algebraMap A (Localization.Away (f i * f j)) z := fun z ↦
      (awayLiftAlgHom (isUnit_away_mul_right (f i) (f j))).commutes z
    have hcomp_ij : φL (x i) = φR (x j) := hcompat i j
    calc
      algebraMap A (Localization.Away (f i * f j)) (a' i * f j ^ K)
        = φL (algebraMap A (Localization.Away (f i)) (a' i)) *
            algebraMap A (Localization.Away (f i * f j)) (f j ^ K) := by
            rw [map_mul, hL]
      _ = φL (x i * algebraMap A (Localization.Away (f i)) (f i ^ K)) *
            algebraMap A (Localization.Away (f i * f j)) (f j ^ K) := by
            rw [ha' i]
      _ = φL (x i) * algebraMap A (Localization.Away (f i * f j)) (f i ^ K) *
            algebraMap A (Localization.Away (f i * f j)) (f j ^ K) := by
            rw [map_mul, hL]
      _ = φR (x j) * algebraMap A (Localization.Away (f i * f j)) (f j ^ K) *
            algebraMap A (Localization.Away (f i * f j)) (f i ^ K) := by
            rw [hcomp_ij]
            ring
      _ = φR (x j * algebraMap A (Localization.Away (f j)) (f j ^ K)) *
            algebraMap A (Localization.Away (f i * f j)) (f i ^ K) := by
            rw [map_mul, hR]
      _ = φR (algebraMap A (Localization.Away (f j)) (a' j)) *
            algebraMap A (Localization.Away (f i * f j)) (f i ^ K) := by
            rw [ha' j]
      _ = algebraMap A (Localization.Away (f i * f j)) (a' j * f i ^ K) := by
            rw [hR, ← map_mul]
  have hpow_eq : ∀ p : Fin n × Fin n, ∃ m : ℕ,
      (f p.1 * f p.2) ^ m * (a' p.1 * f p.2 ^ K) =
        (f p.1 * f p.2) ^ m * (a' p.2 * f p.1 ^ K) := fun p ↦
    IsLocalization.Away.exists_of_eq (f p.1 * f p.2) (hij_eq p)
  choose M hM using hpow_eq
  let Mmax : ℕ := Finset.univ.sup M
  have hMmax : ∀ i j : Fin n,
      f i ^ (K + Mmax) * (f j ^ Mmax * a' j) =
        f j ^ (K + Mmax) * (f i ^ Mmax * a' i) := by
    intro i j
    have hle : M (i, j) ≤ Mmax := Finset.le_sup (Finset.mem_univ (i, j))
    have hsplit : M (i, j) + (Mmax - M (i, j)) = Mmax := Nat.add_sub_of_le hle
    have hmul := congrArg (fun t ↦ (f i * f j) ^ (Mmax - M (i, j)) * t) (hM (i, j))
    have hlhs : (f i * f j) ^ (Mmax - M (i, j)) *
        ((f i * f j) ^ M (i, j) * (a' i * f j ^ K)) =
        f j ^ (K + Mmax) * (f i ^ Mmax * a' i) := by
      calc
        (f i * f j) ^ (Mmax - M (i, j)) *
            ((f i * f j) ^ M (i, j) * (a' i * f j ^ K))
          = ((f i * f j) ^ (M (i, j) + (Mmax - M (i, j)))) * (a' i * f j ^ K) := by
              rw [pow_add]; ring
        _ = (f i * f j) ^ Mmax * (a' i * f j ^ K) := by rw [hsplit]
        _ = f j ^ (K + Mmax) * (f i ^ Mmax * a' i) := by rw [mul_pow, pow_add]; ring
    have hrhs : (f i * f j) ^ (Mmax - M (i, j)) *
        ((f i * f j) ^ M (i, j) * (a' j * f i ^ K)) =
        f i ^ (K + Mmax) * (f j ^ Mmax * a' j) := by
      calc
        (f i * f j) ^ (Mmax - M (i, j)) *
            ((f i * f j) ^ M (i, j) * (a' j * f i ^ K))
          = ((f i * f j) ^ (M (i, j) + (Mmax - M (i, j)))) * (a' j * f i ^ K) := by
              rw [pow_add]; ring
        _ = (f i * f j) ^ Mmax * (a' j * f i ^ K) := by rw [hsplit]
        _ = f i ^ (K + Mmax) * (f j ^ Mmax * a' j) := by rw [mul_pow, pow_add]; ring
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  obtain ⟨d, hd⟩ := exists_coeff_pow_sum_eq_one hunit (fun _ ↦ K + Mmax)
  refine ⟨∑ j : Fin n, d j * (f j ^ Mmax * a' j), fun i ↦ ?_⟩
  have hmain : f i ^ (K + Mmax) * (∑ j : Fin n, d j * (f j ^ Mmax * a' j)) =
      f i ^ Mmax * a' i := by
    calc
      f i ^ (K + Mmax) * (∑ j : Fin n, d j * (f j ^ Mmax * a' j))
        = ∑ j : Fin n, d j * (f i ^ (K + Mmax) * (f j ^ Mmax * a' j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ j : Fin n, d j * (f j ^ (K + Mmax) * (f i ^ Mmax * a' i)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hMmax i j]
      _ = (∑ j : Fin n, d j * f j ^ (K + Mmax)) * (f i ^ Mmax * a' i) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = f i ^ Mmax * a' i := by rw [hd, one_mul]
  have hL_pow : algebraMap A (Localization.Away (f i)) (f i ^ (K + Mmax)) =
      algebraMap A (Localization.Away (f i)) (f i ^ Mmax) *
        algebraMap A (Localization.Away (f i)) (f i ^ K) := by
    rw [add_comm K Mmax, pow_add, map_mul]
  have hmap :
      algebraMap A (Localization.Away (f i)) (f i ^ (K + Mmax)) *
        algebraMap A (Localization.Away (f i)) (∑ j : Fin n, d j * (f j ^ Mmax * a' j)) =
      algebraMap A (Localization.Away (f i)) (f i ^ (K + Mmax)) * x i := by
    calc
      algebraMap A (Localization.Away (f i)) (f i ^ (K + Mmax)) *
          algebraMap A (Localization.Away (f i)) (∑ j : Fin n, d j * (f j ^ Mmax * a' j))
        = algebraMap A (Localization.Away (f i)) (f i ^ Mmax * a' i) := by
            rw [← map_mul, hmain]
      _ = algebraMap A (Localization.Away (f i)) (f i ^ Mmax) *
            algebraMap A (Localization.Away (f i)) (a' i) := map_mul _ _ _
      _ = algebraMap A (Localization.Away (f i)) (f i ^ Mmax) *
            (x i * algebraMap A (Localization.Away (f i)) (f i ^ K)) := by
            rw [ha' i]
      _ = (algebraMap A (Localization.Away (f i)) (f i ^ Mmax) *
            algebraMap A (Localization.Away (f i)) (f i ^ K)) * x i := by ring
      _ = algebraMap A (Localization.Away (f i)) (f i ^ (K + Mmax)) * x i := by
            rw [← hL_pow]
  have hunit_pow : IsUnit (algebraMap A (Localization.Away (f i)) (f i ^ (K + Mmax))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (f i)).pow (K + Mmax)
  exact hunit_pow.mul_left_cancel hmap

private lemma awayDiag_compat {n : ℕ} {f : Fin n → A}
    (s : Cone (awaySheafDiag f)) (b : s.pt) (i j : Fin n) :
    (awayLiftUnder (isUnit_away_mul_left (f i) (f j))).right.hom ((s.π.app (.sing i)).hom b) =
    (awayLiftUnder (isUnit_away_mul_right (f i) (f j))).right.hom ((s.π.app (.sing j)).hom b) := by
  let ψ : ∀ k : Fin n, s.pt →+* Localization.Away (f k) := fun k ↦ (s.π.app (.sing k)).hom
  have hcompat : ∀ {k l : Fin n} (hlt : k < l),
      (awayLiftUnder (isUnit_away_mul_left (f k) (f l))).right.hom.comp (ψ k) =
      (awayLiftUnder (isUnit_away_mul_right (f k) (f l))).right.hom.comp (ψ l) := by
    intro k l hlt
    have hwL := s.w (Order.SheafDiagHom.singPairLeft hlt)
    have hwR := s.w (Order.SheafDiagHom.singPairRight hlt)
    have hL : (awayLiftUnder (isUnit_away_mul_left (f k) (f l))).right.hom.comp (ψ k) =
        (s.π.app (.pair k l hlt)).hom := by
      ext y
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hwL) y
    have hR : (awayLiftUnder (isUnit_away_mul_right (f k) (f l))).right.hom.comp (ψ l) =
        (s.π.app (.pair k l hlt)).hom := by
      ext y
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hwR) y
    exact hL.trans hR.symm
  exact away_compat_all ψ hcompat b i j

private noncomputable def glueConeSection {n : ℕ} {f : Fin n → A}
    (hunit : (1 : A) ∈ Ideal.span (Set.range f))
    (s : Cone (awaySheafDiag f)) (b : s.pt) : A :=
  Classical.choose (glue_away_sections hunit (fun i ↦ (s.π.app (.sing i)).hom b)
    (awayDiag_compat s b))

private lemma glueConeSection_spec {n : ℕ} {f : Fin n → A}
    (hunit : (1 : A) ∈ Ideal.span (Set.range f))
    (s : Cone (awaySheafDiag f)) (b : s.pt) (i : Fin n) :
    algebraMap A (Localization.Away (f i)) (glueConeSection hunit s b) =
      (s.π.app (.sing i)).hom b :=
  Classical.choose_spec (glue_away_sections hunit (fun i ↦ (s.π.app (.sing i)).hom b)
    (awayDiag_compat s b)) i

/-- `oneIdealToLimLemma` (`structuresheaf.tex`, Lemma 7): if `A` is a
commutative ring and `f : Fin n → A` generates the unit ideal `1 ∈ ⟨f₁, …, fₙ⟩`, then
`awaySheafCone f` (with vertex `A` over `A_{f_i} → A_{f_i f_j} ← A_{f_j}`) is a limiting cone
in `CommRingCat`. -/
noncomputable def oneIdealToLimLemma {n : ℕ} (f : Fin n → A)
    (hunit : (1 : A) ∈ Ideal.span (Set.range f)) :
    IsLimit (awaySheafCone f) := by
  let liftHom (s : Cone (awaySheafDiag f)) : s.pt ⟶ (awaySheafCone f).pt :=
    CommRingCat.ofHom
      { toFun := glueConeSection hunit s
        map_one' := injective_away_pi hunit fun i ↦
          (glueConeSection_spec hunit s 1 i).trans ((map_one _).trans (map_one _).symm)
        map_mul' := fun b₁ b₂ ↦ injective_away_pi hunit fun i ↦ by
          have h12 := glueConeSection_spec hunit s (b₁ * b₂) i
          have h1 := glueConeSection_spec hunit s b₁ i
          have h2 := glueConeSection_spec hunit s b₂ i
          have hm : ((s.π.app (.sing i)).hom (b₁ * b₂) : Localization.Away (f i)) =
              ((s.π.app (.sing i)).hom b₁ : Localization.Away (f i)) *
                ((s.π.app (.sing i)).hom b₂ : Localization.Away (f i)) :=
            map_mul (s.π.app (.sing i)).hom b₁ b₂
          exact h12.trans (hm.trans ((congrArg₂ (· * ·) h1.symm h2.symm).trans
            (map_mul (algebraMap A (Localization.Away (f i))) _ _).symm))
        map_zero' := injective_away_pi hunit fun i ↦
          (glueConeSection_spec hunit s 0 i).trans ((map_zero _).trans (map_zero _).symm)
        map_add' := fun b₁ b₂ ↦ injective_away_pi hunit fun i ↦ by
          have h12 := glueConeSection_spec hunit s (b₁ + b₂) i
          have h1 := glueConeSection_spec hunit s b₁ i
          have h2 := glueConeSection_spec hunit s b₂ i
          have ha : ((s.π.app (.sing i)).hom (b₁ + b₂) : Localization.Away (f i)) =
              ((s.π.app (.sing i)).hom b₁ : Localization.Away (f i)) +
                ((s.π.app (.sing i)).hom b₂ : Localization.Away (f i)) :=
            map_add (s.π.app (.sing i)).hom b₁ b₂
          exact h12.trans (ha.trans ((congrArg₂ (· + ·) h1.symm h2.symm).trans
            (map_add (algebraMap A (Localization.Away (f i))) _ _).symm)) }
  refine IsLimit.mk liftHom (fun s k ↦ ?_) (fun s m hm ↦ ?_)
  · cases k with
    | sing i =>
        ext b
        exact glueConeSection_spec hunit s b i
    | pair i j hlt =>
        have hsw := (awaySheafCone f).w (Order.SheafDiagHom.singPairLeft hlt)
        have hw := s.w (Order.SheafDiagHom.singPairLeft hlt)
        rw [← hsw, ← Category.assoc, ← hw]
        congr 1
        ext b
        exact glueConeSection_spec hunit s b i
  · ext b
    refine injective_away_pi hunit fun i ↦ ?_
    have hmi := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hm (.sing i))) b
    exact hmi.trans (glueConeSection_spec hunit s b i).symm

end OneIdealLimit

section MainTheoremHelpers

variable {R : Type u} [CommRing R]

private noncomputable def isLimitOfUnderConeIso
    {J : Type*} [Category* J] {D₁ D₂ : J ⥤ Under (CommRingCat.of R)}
    {c₁ : Cone D₁} {c₂ : Cone D₂} (hc₁ : IsLimit c₁)
    (ePt : c₁.pt ≅ c₂.pt) (eObj : ∀ j : J, D₁.obj j ≅ D₂.obj j)
    (hsubPt : ∀ j : J, Subsingleton (c₁.pt ⟶ D₂.obj j))
    (hsubArr : ∀ {j₁ j₂ : J} (_ : j₁ ⟶ j₂), Subsingleton (D₁.obj j₁ ⟶ D₂.obj j₂)) :
    IsLimit c₂ := by
  let α : D₁ ≅ D₂ := NatIso.ofComponents eObj fun {j₁ j₂} g ↦ by
    have _ := hsubArr g
    exact Subsingleton.elim _ _
  have hc₂ : c₂ ≅ (Cone.postcompose α.hom).obj c₁ :=
    Cone.ext ePt.symm fun j ↦ by
      have hss : Subsingleton (c₂.pt ⟶ D₂.obj j) :=
        ⟨fun x y ↦ by
          have heq : ePt.hom ≫ x = ePt.hom ≫ y := @Subsingleton.elim _ (hsubPt j) _ _
          calc
            x = (ePt.inv ≫ ePt.hom) ≫ x := by rw [ePt.inv_hom_id, Category.id_comp]
            _ = ePt.inv ≫ (ePt.hom ≫ x) := Category.assoc _ _ _
            _ = ePt.inv ≫ (ePt.hom ≫ y) := by rw [heq]
            _ = (ePt.inv ≫ ePt.hom) ≫ y := (Category.assoc _ _ _).symm
            _ = y := by rw [ePt.inv_hom_id, Category.id_comp]⟩
      exact @Subsingleton.elim _ hss _ _
  exact IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv α c₁).symm hc₁) hc₂.symm

private lemma under_hom_subsingleton_of_away_iso
    (f : R) (A B : Under (CommRingCat.of R))
    (e : A ≅ CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away f)) :
    Subsingleton (A ⟶ B) := by
  refine ⟨fun u v ↦ ?_⟩
  let _instAlg : Algebra R ↑B.right := RingHom.toAlgebra B.hom.hom
  have hss : Subsingleton (CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away f) ⟶ B) :=
    ⟨fun x y ↦ CommRingCat.mkUnder_ext fun z ↦ by
      have hssAlg : Subsingleton (Localization.Away f →ₐ[R] B.right) :=
        IsLocalization.algHom_subsingleton (Submonoid.powers f)
      let xAlg : Localization.Away f →ₐ[R] B.right :=
        { toRingHom := x.right.hom
          commutes' := fun r ↦
            DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Under.w x)) r }
      let yAlg : Localization.Away f →ₐ[R] B.right :=
        { toRingHom := y.right.hom
          commutes' := fun r ↦
            DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Under.w y)) r }
      exact DFunLike.congr_fun (@Subsingleton.elim _ hssAlg xAlg yAlg) z⟩
  have heq : e.inv ≫ u = e.inv ≫ v := @Subsingleton.elim _ hss _ _
  calc
    u = (e.hom ≫ e.inv) ≫ u := by rw [e.hom_inv_id, Category.id_comp]
    _ = e.hom ≫ (e.inv ≫ u) := Category.assoc _ _ _
    _ = e.hom ≫ (e.inv ≫ v) := by rw [heq]
    _ = (e.hom ≫ e.inv) ≫ v := (Category.assoc _ _ _).symm
    _ = v := by rw [e.hom_inv_id, Category.id_comp]

private noncomputable def underMapMkUnderIso (h : R) (B : Type u) [CommRing B]
    [Algebra (Localization.Away h) B] [Algebra R B]
    [IsScalarTower R (Localization.Away h) B] :
    (Under.map (CommRingCat.ofHom (algebraMap R (Localization.Away h)))).obj
        (CommRingCat.mkUnder (CommRingCat.of (Localization.Away h)) B) ≅
      CommRingCat.mkUnder (CommRingCat.of R) B :=
  Under.isoMk (Iso.refl (CommRingCat.of B)) (by
    ext r
    exact (IsScalarTower.algebraMap_apply R (Localization.Away h) B r).symm)

private lemma isUnit_of_basicOpen_le {x y : R}
    (h : ZariskiLattice.basicOpen y ≤ ZariskiLattice.basicOpen x) :
    IsUnit (algebraMap R (Localization.Away y) x) :=
  (basicOpen_le_tfae x y).out 1 3 |>.mp h

private lemma span_range_one_in_away {n : ℕ} (f : Fin n → R) (h : R)
    (hle : ZariskiLattice.basicOpen h ≤ Finset.univ.sup fun i ↦ ZariskiLattice.basicOpen (f i)) :
    (1 : Localization.Away h) ∈
      Ideal.span (Set.range fun i ↦ algebraMap R (Localization.Away h) (f i)) := by
  have hle_ideal : (ZariskiLattice.listIdeal [h]).radical ≤
      (ZariskiLattice.listIdeal (List.ofFn f)).radical := by
    rw [← ZariskiLattice.ofList_le_ofList_iff, ← ZariskiLattice.basicOpen_def]
    refine hle.trans (Finset.sup_le fun i _ ↦ ?_)
    have hmem : ZariskiLattice.basicOpen (f i) ≤
        ZariskiLattice.ofList (List.ofFn f) := by
      rw [ZariskiLattice.basicOpen_def, ZariskiLattice.ofList_le_ofList_iff]
      rw [Ideal.radical_le_radical_iff, ZariskiLattice.listIdeal_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact Ideal.le_radical (ZariskiLattice.mem_listIdeal_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
    exact hmem
  have hmem_h : h ∈ (ZariskiLattice.listIdeal [h]).radical :=
    Ideal.le_radical (ZariskiLattice.mem_listIdeal_of_mem (List.mem_singleton_self h))
  have hmem_fn : h ∈ (ZariskiLattice.listIdeal (List.ofFn f)).radical := hle_ideal hmem_h
  have hid : ZariskiLattice.listIdeal (List.ofFn f) = Ideal.span (Set.range f) := by
    rw [ZariskiLattice.listIdeal_def]
    congr 1
    ext x
    simp [List.mem_ofFn]
  rw [hid] at hmem_fn
  obtain ⟨k, hk⟩ := hmem_fn
  rw [Ideal.mem_span_range_iff_exists_fun] at hk
  obtain ⟨c, hc⟩ := hk
  let u : (Localization.Away h)ˣ := ((IsLocalization.Away.algebraMap_isUnit h).pow k).unit
  have hu : (u : Localization.Away h) = algebraMap R (Localization.Away h) (h ^ k) := by
    have heq : (u : Localization.Away h) = (algebraMap R (Localization.Away h) h) ^ k :=
      ((IsLocalization.Away.algebraMap_isUnit h).pow k).unit_spec
    exact heq.trans (map_pow (algebraMap R (Localization.Away h)) h k).symm
  rw [Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ (u⁻¹ : (Localization.Away h)ˣ) * algebraMap R (Localization.Away h) (c i), ?_⟩
  calc
    ∑ i : Fin n,
        ((u⁻¹ : (Localization.Away h)ˣ) * algebraMap R (Localization.Away h) (c i)) •
          algebraMap R (Localization.Away h) (f i)
      = (u⁻¹ : (Localization.Away h)ˣ) *
          ∑ i : Fin n,
            algebraMap R (Localization.Away h) (c i) *
              algebraMap R (Localization.Away h) (f i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_eq_mul, mul_assoc]
    _ = (u⁻¹ : (Localization.Away h)ˣ) * algebraMap R (Localization.Away h) (h ^ k) := by
          congr 1
          rw [← hc, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_mul]
    _ = (u⁻¹ : (Localization.Away h)ˣ) * (u : Localization.Away h) := by rw [hu]
    _ = 1 := u.inv_mul

private noncomputable def underPresheafObjIso (v : ↥(ZariskiLattice.basicOpenSet R))
    {r : R} (hr : ZariskiLattice.basicOpen r = v.1) :
    (structureBasisPresheafUnder R).obj (op v) ≅
      CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away r) :=
  (structureBasisPresheafUnder R).mapIso (eqToIso (congrArg op (Subtype.ext hr.symm))) ≪≫
    structureBasisPresheafUnderIso r

private noncomputable def awayMkUnderCongr (h : R) {x y : Localization.Away h} (hxy : x = y) :
    CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away x) ≅
      CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away y) := by
  subst hxy
  exact Iso.refl _

private noncomputable def awayDoubleToSingleIso (h x : R)
    (hle : ZariskiLattice.basicOpen x ≤ ZariskiLattice.basicOpen h) :
    (Under.map (CommRingCat.ofHom (algebraMap R (Localization.Away h)))).obj
        (CommRingCat.mkUnder (CommRingCat.of (Localization.Away h))
          (Localization.Away (algebraMap R (Localization.Away h) x))) ≅
      CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away x) :=
  underMapMkUnderIso h (Localization.Away (algebraMap R (Localization.Away h) x)) ≪≫
    locAwayCompUnderIso h x ≪≫
    locAwayBiInvUnderIso
      (isUnit_of_basicOpen_le (R := R) (by
        rw [ZariskiLattice.basicOpen_mul]
        exact le_inf hle le_rfl))
      (isUnit_of_basicOpen_le (R := R) (by
        rw [ZariskiLattice.basicOpen_mul]
        exact inf_le_right))

end MainTheoremHelpers

section MainTheorem

/-- `mainThm` (`structuresheaf.tex`, Theorem 2): `structureBasisPresheaf R`
is a basis sheaf on `ZariskiLattice.basicOpenSet R`. -/
theorem structureBasisPresheaf_isBasisSheaf (R : Type u) [CommRing R] :
    Order.IsBasisSheaf (ZariskiLattice.basicOpenSet R) (structureBasisPresheaf R) := by
  rw [Order.isBasisSheaf_iff]
  intro n α u hu
  have hu_ex : ∃ h : R, ZariskiLattice.basicOpen h = u.1 :=
    ZariskiLattice.mem_basicOpenSet_iff.mp u.2
  obtain ⟨h, hh⟩ := hu_ex
  have hex : ∀ i : Fin n, ∃ g : R, ZariskiLattice.basicOpen g = (α i).1 := fun i ↦
    ZariskiLattice.mem_basicOpenSet_iff.mp (α i).2
  choose f hf using hex
  let A := Localization.Away h
  let fA : Fin n → A := fun i ↦ algebraMap R A (f i)
  have hle_sup : ZariskiLattice.basicOpen h ≤
      Finset.univ.sup fun i ↦ ZariskiLattice.basicOpen (f i) := by
    rw [hh, ← hu]
    refine le_of_eq (Finset.sup_congr rfl fun i _ ↦ ?_)
    exact (hf i).symm
  have hunit : (1 : A) ∈ Ideal.span (Set.range fA) := span_range_one_in_away f h hle_sup
  let φ : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  let c₂ : Cone (awaySheafDiagUnder fA ⋙ Under.map φ) :=
    (Under.map φ).mapCone (awaySheafConeUnder fA)
  have hc₂ : IsLimit c₂ :=
    isLimitOfReflects (Under.forget (CommRingCat.of R)) (oneIdealToLimLemma fA hunit)
  let c₁ : Cone (Order.basisPresheafDiag (ZariskiLattice.basicOpenSet R)
      (structureBasisPresheafUnder R) α) :=
    Order.basisSheafCone (ZariskiLattice.basicOpenSet R) (structureBasisPresheafUnder R) α hu
  let ePt : c₂.pt ≅ c₁.pt :=
    underMapMkUnderIso h A ≪≫ (underPresheafObjIso u hh).symm
  let eObj : ∀ k : Order.SheafDiagOb n,
      (awaySheafDiagUnder fA ⋙ Under.map φ).obj k ≅
        (Order.basisPresheafDiag (ZariskiLattice.basicOpenSet R)
          (structureBasisPresheafUnder R) α).obj k
    | .sing i =>
        have hle_i : ZariskiLattice.basicOpen (f i) ≤ ZariskiLattice.basicOpen h := by
          rw [hf i, hh, ← hu]
          exact Finset.le_sup (f := fun k ↦ ((α k : ZariskiLattice.basicOpenSet R) :
            ZariskiLattice R)) (Finset.mem_univ i)
        awayDoubleToSingleIso h (f i) hle_i ≪≫ (underPresheafObjIso (α i) (hf i)).symm
    | .pair i j _ =>
        have hle_ij : ZariskiLattice.basicOpen (f i * f j) ≤ ZariskiLattice.basicOpen h := by
          rw [ZariskiLattice.basicOpen_mul, hf i, hf j, hh, ← hu]
          exact inf_le_left.trans (Finset.le_sup (f := fun k ↦
            ((α k : ZariskiLattice.basicOpenSet R) : ZariskiLattice R)) (Finset.mem_univ i))
        have hpair : ZariskiLattice.basicOpen (f i * f j) =
            (⟨(α i : ZariskiLattice R) ⊓ (α j : ZariskiLattice R),
              Order.IsLatticeBasis.inf_mem (α i).2 (α j).2⟩ :
              ↥(ZariskiLattice.basicOpenSet R)).1 := by
          rw [ZariskiLattice.basicOpen_mul, hf i, hf j]
        underMapMkUnderIso h (Localization.Away (fA i * fA j)) ≪≫
          awayMkUnderCongr h (map_mul (algebraMap R A) (f i) (f j)).symm ≪≫
          (underMapMkUnderIso h (Localization.Away (algebraMap R A (f i * f j)))).symm ≪≫
          awayDoubleToSingleIso h (f i * f j) hle_ij ≪≫
          (underPresheafObjIso _ hpair).symm
  have hsubPt : ∀ k : Order.SheafDiagOb n,
      Subsingleton (c₂.pt ⟶
        (Order.basisPresheafDiag (ZariskiLattice.basicOpenSet R)
          (structureBasisPresheafUnder R) α).obj k) := fun _ ↦
    under_hom_subsingleton_of_away_iso h _ _ (underMapMkUnderIso h A)
  have hsubArr : ∀ {k₁ k₂ : Order.SheafDiagOb n} (_ : k₁ ⟶ k₂),
      Subsingleton ((awaySheafDiagUnder fA ⋙ Under.map φ).obj k₁ ⟶
        (Order.basisPresheafDiag (ZariskiLattice.basicOpenSet R)
          (structureBasisPresheafUnder R) α).obj k₂) := by
    intro k₁ k₂ _
    cases k₁ with
    | sing i =>
        have hle_i : ZariskiLattice.basicOpen (f i) ≤ ZariskiLattice.basicOpen h := by
          rw [hf i, hh, ← hu]
          exact Finset.le_sup (f := fun k ↦ ((α k : ZariskiLattice.basicOpenSet R) :
            ZariskiLattice R)) (Finset.mem_univ i)
        exact under_hom_subsingleton_of_away_iso (f i) _ _ (awayDoubleToSingleIso h (f i) hle_i)
    | pair i j _ =>
        have hle_ij : ZariskiLattice.basicOpen (f i * f j) ≤ ZariskiLattice.basicOpen h := by
          rw [ZariskiLattice.basicOpen_mul, hf i, hf j, hh, ← hu]
          exact inf_le_left.trans (Finset.le_sup (f := fun k ↦
            ((α k : ZariskiLattice.basicOpenSet R) : ZariskiLattice R)) (Finset.mem_univ i))
        exact under_hom_subsingleton_of_away_iso (f i * f j) _ _
          (underMapMkUnderIso h (Localization.Away (fA i * fA j)) ≪≫
            awayMkUnderCongr h (map_mul (algebraMap R A) (f i) (f j)).symm ≪≫
            (underMapMkUnderIso h (Localization.Away (algebraMap R A (f i * f j)))).symm ≪≫
            awayDoubleToSingleIso h (f i * f j) hle_ij)
  have hc₁ : IsLimit c₁ := isLimitOfUnderConeIso hc₂ ePt eObj hsubPt hsubArr
  have hforget : IsLimit ((Under.forget (CommRingCat.of R)).mapCone c₁) :=
    isLimitOfPreserves (Under.forget (CommRingCat.of R)) hc₁
  have hiso : (Under.forget (CommRingCat.of R)).mapCone c₁ ≅
      Order.basisSheafCone (ZariskiLattice.basicOpenSet R) (structureBasisPresheaf R) α hu :=
    Cone.ext (Iso.refl _) fun k ↦ by
      cases k with
      | sing i =>
          simp only [Functor.mapCone_pt, Functor.mapCone_π_app, Iso.refl_hom]
          rfl
      | pair i j hlt =>
          simp only [Functor.mapCone_pt, Functor.mapCone_π_app, Iso.refl_hom]
          rfl
  exact ⟨IsLimit.ofIsoLimit hforget hiso⟩

/-- Corollary 2 (`structuresheaf.tex`, Section 5, lines 316–318): the structure sheaf
`structureSheaf R` ($\mathcal{O}$) is a lattice sheaf on `ZariskiLattice R`. -/
theorem structureSheaf_isLatticeSheaf (R : Type u) [CommRing R] :
    Order.IsLatticeSheaf (structureSheaf R) := by
  rw [structureSheaf_def]
  exact isLatticeSheaf_basisRan (ZariskiLattice.basicOpenSet R) (structureBasisPresheaf R)
    (structureBasisPresheaf_isBasisSheaf R)

end MainTheorem

section IntWitnesses

/-- Concrete evaluation of `baseSections` at `2 : ℤ`: `𝓞(D(2)) ≃+* ℤ[1/2]`. -/
noncomputable def intSectionsInvTwoRingEquiv :
    ((structureSheaf ℤ).obj (op (ZariskiLattice.basicOpen (2 : ℤ)))) ≃+*
      Localization.Away (2 : ℤ) :=
  baseSectionsRingEquiv (2 : ℤ)

/-- Concrete evaluation of `globalSections` at `ℤ`: `𝓞(⊤) ≃+* ℤ`. -/
noncomputable def intGlobalSectionsRingEquiv :
    ((structureSheaf ℤ).obj (op (⊤ : ZariskiLattice ℤ))) ≃+* ℤ :=
  globalSectionsRingEquiv

/-- Non-vacuous gluing witness over `ℤ`: `1 ∈ ⟨2, 3⟩`, so `awaySheafCone ![2, 3]` is limiting and
`structureSheaf ℤ` satisfies the finite-cover sheaf condition on `![D(2), D(3)]`. -/
theorem int_glue_two_three :
    Nonempty (IsLimit (awaySheafCone (![2, 3] : Fin 2 → ℤ))) ∧
      Nonempty (IsLimit (Order.sheafCone (structureSheaf ℤ)
        ![ZariskiLattice.basicOpen (2 : ℤ), ZariskiLattice.basicOpen (3 : ℤ)])) := by
  have hunit : (1 : ℤ) ∈ Ideal.span (Set.range (![2, 3] : Fin 2 → ℤ)) := by
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨![-1, 1], ?_⟩
    simp [Fin.sum_univ_two]
  exact ⟨⟨oneIdealToLimLemma (![2, 3] : Fin 2 → ℤ) hunit⟩,
    (Order.isLatticeSheaf_iff (structureSheaf ℤ)).mp (structureSheaf_isLatticeSheaf ℤ) 2
      ![ZariskiLattice.basicOpen (2 : ℤ), ZariskiLattice.basicOpen (3 : ℤ)]⟩

end IntWitnesses

end Papers.arxiv_2212_02902
