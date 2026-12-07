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

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Universal Property and Characterization of Localizations

Formalization of Section 3.1 ("Localizations") of *A Univalent Formalization of Constructive
Affine Schemes* (`arXiv:2212.02902`, `algebra.tex`), phrasing the
universal property, Atiyah–MacDonald / Strickland localization characterization (`LocChar`), and
iterated localization identities (`InvElIds`) over `Mathlib`'s canonical `IsLocalization`,
`Localization.Away`, and `Under (CommRingCat.of R)` (`R`-algebras).

## Main declarations

- `Papers.arxiv_2212_02902.locSubmonoidHomUnique`,
  `Papers.arxiv_2212_02902.nonempty_hom_unique_of_isUnit`,
  `Papers.arxiv_2212_02902.nonempty_under_hom_of_isUnit`: universal property of localization
  `S⁻¹R` as `Unique` (`R`-algebra morphism contractibility) into any `R`-algebra `A` inverting `S`.
- `Papers.arxiv_2212_02902.locCharAlgEquiv`, `Papers.arxiv_2212_02902.locCharRingEquiv`,
  `Papers.arxiv_2212_02902.locCharUnderIso`, `Papers.arxiv_2212_02902.locCharAlgEquiv_unique`,
  `Papers.arxiv_2212_02902.locCharUnderIso_unique`: `LocChar` (`algebra.tex`, Lemma 1),
  giving the unique `R`-algebra isomorphism `Localization M ≃ₐ[R] A` (and `Under (CommRingCat.of R)`
  isomorphism) from Strickland's three localization conditions.
- `Papers.arxiv_2212_02902.locAwayCompEquiv`,
  `Papers.arxiv_2212_02902.locAwayOfIsUnitEquiv`,
  `Papers.arxiv_2212_02902.locAwayBiInvEquiv` (plus `_ringEquiv` and `_underIso` variants):
  `InvElIds` (`algebra.tex`, Lemma 2), establishing `(R_f)_g ≃ₐ[R] R_{fg}`,
  `R_f ≃ₐ[R] R` when `IsUnit f`, and `R_f ≃ₐ[R] R_g` when `f` is invertible in `R_g` and `g` is
  invertible in `R_f`.
- `Papers.arxiv_2212_02902.intInvTwoToSixAlgEquiv`: non-vacuous concrete witness identifying
  `(ℤ[1/2])[1/3] ≃ₐ[ℤ] ℤ[1/6]`.

## Source correspondence

- `algebra.tex`, Section 3.1:
  - Universal property of `S⁻¹R` in `R`-algebras (lines 49–75).
  - Lemma 1 (`LocChar`, lines 84–92).
  - Lemma 2 (`InvElIds`, lines 112–121).

## Formalization Notes

- In Lean 4's non-univalent type theory (without Voevodsky univalence or the Structure Identity
  Principle), equality paths between commutative rings and `R`-algebras in Lemma 1 (`LocChar`) and
  Lemma 2 (`InvElIds`) are formalized as canonical `AlgEquiv` (`≃ₐ[R]`), `RingEquiv` (`≃+*`), and
  `Under (CommRingCat.of R)` isomorphisms, with uniqueness recorded in `locCharAlgEquiv_unique` and
  `locCharUnderIso_unique`.
-/

public section

universe u v

namespace Papers.arxiv_2212_02902

open CategoryTheory

section SubmonoidUniversal

variable {R : Type u} [CommRing R] (M : Submonoid R)

/-- Universal property of localization at a submonoid `M : Submonoid R` phrased in `R`-algebras:
whenever `algebraMap R A` sends every `s ∈ M` to a unit, the type of `R`-algebra homomorphisms
`Localization M →ₐ[R] A` is uniquely inhabited (contractible). -/
noncomputable def locSubmonoidHomUnique (A : Type v) [CommRing A] [Algebra R A]
    (hunit : ∀ s : M, IsUnit (algebraMap R A s)) :
    (Localization M →ₐ[R] A) ×' (∀ φ ψ : Localization M →ₐ[R] A, φ = ψ) :=
  ⟨IsLocalization.liftAlgHom (R := R) (M := M) (S := Localization M) (P := A)
      (f := Algebra.ofId R A) hunit,
    fun φ ψ ↦
      @Subsingleton.elim _ (IsLocalization.algHom_subsingleton M) φ ψ⟩

/-- Universal property of localization as `Nonempty (Unique (Localization M →ₐ[R] A))`. -/
lemma nonempty_hom_unique_of_isUnit (A : Type v) [CommRing A] [Algebra R A]
    (hunit : ∀ s : M, IsUnit (algebraMap R A s)) :
    Nonempty (Unique (Localization M →ₐ[R] A)) :=
  let pair := locSubmonoidHomUnique M A hunit
  ⟨⟨⟨pair.1⟩, fun φ ↦ pair.2 φ pair.1⟩⟩

/-- Categorical `Under (CommRingCat.of R)` form of the universal property of localization. -/
lemma nonempty_under_hom_of_isUnit (A : Type u) [CommRing A] [Algebra R A]
    (hunit : ∀ s : M, IsUnit (algebraMap R A s)) :
    Nonempty (Unique (CommRingCat.mkUnder (CommRingCat.of R) (Localization M) ⟶
      CommRingCat.mkUnder (CommRingCat.of R) A)) := by
  let fAlg := (locSubmonoidHomUnique M A hunit).1
  let f₀ : CommRingCat.mkUnder (CommRingCat.of R) (Localization M) ⟶
      CommRingCat.mkUnder (CommRingCat.of R) A :=
    Under.homMk (CommRingCat.ofHom fAlg.toRingHom) (by
      ext x
      exact fAlg.commutes x)
  refine ⟨⟨⟨f₀⟩, fun g ↦ ?_⟩⟩
  let gAlg : Localization M →ₐ[R] A :=
    { toRingHom := g.right.hom
      commutes' := fun x ↦ by
        have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Under.w g)) x
        exact h }
  have hg : gAlg = fAlg := (locSubmonoidHomUnique M A hunit).2 gAlg fAlg
  apply CommRingCat.mkUnder_ext
  intro x
  exact DFunLike.congr_fun hg x

private lemma isLocalization_of_locChar {A : Type v} [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a) :
    IsLocalization M A where
  map_units := h1
  surj a := by
    obtain ⟨⟨r, s⟩, hrs⟩ := h3 a
    refine ⟨⟨r, s⟩, ?_⟩
    calc
      a * algebraMap R A s.1
        = algebraMap R A r * ↑((h1 s).unit⁻¹) * ↑((h1 s).unit) := by
            rw [← hrs, IsUnit.unit_spec]
      _ = algebraMap R A r * (↑((h1 s).unit⁻¹) * ↑((h1 s).unit)) := mul_assoc _ _ _
      _ = algebraMap R A r * 1 := by rw [(h1 s).unit.inv_mul]
      _ = algebraMap R A r := mul_one _
  exists_of_eq {x y} hxy := by
    have hsub : algebraMap R A (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨s, hs⟩ := h2 (x - y) hsub
    refine ⟨s, ?_⟩
    calc
      s.1 * x = s.1 * (x - y) + s.1 * y := by ring
      _ = 0 + s.1 * y := by rw [hs]
      _ = s.1 * y := zero_add _

/-- `LocChar` (`algebra.tex`, Lemma 1): an `R`-algebra `(A, algebraMap R A)` satisfying
the three localization conditions (inverting `M`, kernel annihilation, and fraction surjectivity
`φ(r) φ(s)⁻¹ = a`) admits an `R`-algebra equivalence `Localization M ≃ₐ[R] A`, uniquely determined
as an `R`-algebra isomorphism. -/
noncomputable def locCharAlgEquiv (A : Type v) [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a) :
    Localization M ≃ₐ[R] A :=
  let instLoc : IsLocalization M A := isLocalization_of_locChar M h1 h2 h3
  @IsLocalization.algEquiv R _ M (Localization M) _ _ _ A _ _ instLoc

/-- Ring equivalence component of `locCharAlgEquiv` (`LocChar`). -/
noncomputable def locCharRingEquiv (A : Type v) [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a) :
    Localization M ≃+* A :=
  (locCharAlgEquiv M A h1 h2 h3).toRingEquiv

/-- Categorical `Under (CommRingCat.of R)` isomorphism for `LocChar`, uniquely determined in
`Under (CommRingCat.of R)`. -/
noncomputable def locCharUnderIso (A : Type u) [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a) :
    CommRingCat.mkUnder (CommRingCat.of R) (Localization M) ≅
      CommRingCat.mkUnder (CommRingCat.of R) A :=
  let e := locCharAlgEquiv M A h1 h2 h3
  Under.isoMk (RingEquiv.toCommRingCatIso e.toRingEquiv) (by
    ext x
    exact e.commutes x)

/-- Uniqueness of the `R`-algebra morphism underlying `locCharUnderIso`. -/
theorem locCharUnderIso_hom_unique (A : Type u) [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a)
    (ψ : CommRingCat.mkUnder (CommRingCat.of R) (Localization M) ⟶
      CommRingCat.mkUnder (CommRingCat.of R) A) :
    ψ = (locCharUnderIso M A h1 h2 h3).hom := by
  have huniq := nonempty_under_hom_of_isUnit M A h1
  obtain ⟨u⟩ := huniq
  exact (u.uniq ψ).trans (u.uniq (locCharUnderIso M A h1 h2 h3).hom).symm

/-- Uniqueness of the `Under (CommRingCat.of R)` isomorphism in `LocChar`. -/
theorem locCharUnderIso_unique (A : Type u) [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a)
    (e : CommRingCat.mkUnder (CommRingCat.of R) (Localization M) ≅
      CommRingCat.mkUnder (CommRingCat.of R) A) :
    e = locCharUnderIso M A h1 h2 h3 :=
  Iso.ext (locCharUnderIso_hom_unique M A h1 h2 h3 e.hom)

/-- Uniqueness of the `R`-algebra equivalence `Localization M ≃ₐ[R] A` in `LocChar`. -/
theorem locCharAlgEquiv_unique (A : Type v) [CommRing A] [Algebra R A]
    (h1 : ∀ s : M, IsUnit (algebraMap R A s))
    (h2 : ∀ r : R, algebraMap R A r = 0 → ∃ s : M, s.1 * r = 0)
    (h3 : ∀ a : A, ∃ rs : R × M, algebraMap R A rs.1 * ↑((h1 rs.2).unit⁻¹) = a)
    (e : Localization M ≃ₐ[R] A) :
    e = locCharAlgEquiv M A h1 h2 h3 := by
  ext x
  have hss : Subsingleton (Localization M →ₐ[R] A) := IsLocalization.algHom_subsingleton M
  exact DFunLike.congr_fun
    (@Subsingleton.elim _ hss e.toAlgHom (locCharAlgEquiv M A h1 h2 h3).toAlgHom) x

end SubmonoidUniversal

section InvElIds

variable {R : Type u} [CommRing R]

private lemma isLocalizationAway_comp_aux (f g : R) :
    IsLocalization.Away (f * g)
      (Localization.Away (algebraMap R (Localization.Away f) g)) := by
  have hg_img : IsUnit (algebraMap (Localization.Away f)
      (Localization.Away (algebraMap R (Localization.Away f) g))
      (algebraMap R (Localization.Away f) g)) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap R (Localization.Away f) g)
  have hf_img : IsUnit (algebraMap R
      (Localization.Away (algebraMap R (Localization.Away f) g)) f) := by
    rw [IsScalarTower.algebraMap_apply R (Localization.Away f)
      (Localization.Away (algebraMap R (Localization.Away f) g))]
    exact (IsLocalization.Away.algebraMap_isUnit f).map
      (algebraMap (Localization.Away f)
        (Localization.Away (algebraMap R (Localization.Away f) g)))
  have hg_scalar : IsUnit (algebraMap R
      (Localization.Away (algebraMap R (Localization.Away f) g)) g) := by
    rw [IsScalarTower.algebraMap_apply R (Localization.Away f)
      (Localization.Away (algebraMap R (Localization.Away f) g))]
    exact hg_img
  refine IsLocalization.Away.mk (f * g) ?_ (fun z ↦ ?_) (fun a b hab ↦ ?_)
  · rw [map_mul]
    exact hf_img.mul hg_scalar
  · obtain ⟨m, s, hs⟩ := IsLocalization.Away.surj (algebraMap R (Localization.Away f) g) z
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f s
    refine ⟨max m n, r * f ^ (max m n - n) * g ^ (max m n - m), ?_⟩
    have hm : m + (max m n - m) = max m n := Nat.add_sub_of_le (le_max_left m n)
    have hn : n + (max m n - n) = max m n := Nat.add_sub_of_le (le_max_right m n)
    have hmul :
        z * algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g))
          (f * g) ^ max m n =
        (z * algebraMap (Localization.Away f)
          (Localization.Away (algebraMap R (Localization.Away f) g))
          (algebraMap R (Localization.Away f) g) ^ m) *
        algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g))
          (f ^ max m n * g ^ (max m n - m)) := by
      have hg_eq :
          algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g))
            (algebraMap R (Localization.Away f) g) =
          algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g)) g :=
        (IsScalarTower.algebraMap_apply R (Localization.Away f)
          (Localization.Away (algebraMap R (Localization.Away f) g)) g).symm
      have hg_pow :
          algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g)) g ^ max m n =
          algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g)) g ^ m *
            algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g)) g ^
              (max m n - m) := by
        rw [← pow_add, hm]
      simp only [hg_eq, map_mul, mul_pow, map_pow, hg_pow]
      ring
    calc
      z * algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g))
          (f * g) ^ max m n
        = (z * algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g))
            (algebraMap R (Localization.Away f) g) ^ m) *
          algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g))
            (f ^ max m n * g ^ (max m n - m)) := hmul
      _ = algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g)) s *
          algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g))
            (algebraMap R (Localization.Away f) (f ^ max m n * g ^ (max m n - m))) := by
            rw [hs, IsScalarTower.algebraMap_apply R (Localization.Away f)
              (Localization.Away (algebraMap R (Localization.Away f) g))
              (f ^ max m n * g ^ (max m n - m))]
      _ = algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g))
            (s * algebraMap R (Localization.Away f) (f ^ max m n * g ^ (max m n - m))) :=
            (map_mul _ _ _).symm
      _ = algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g))
            (algebraMap R (Localization.Away f)
              (r * f ^ (max m n - n) * g ^ (max m n - m))) := by
            congr 1
            have hf_eq :
                s * algebraMap R (Localization.Away f) (f ^ max m n) =
                  algebraMap R (Localization.Away f) (r * f ^ (max m n - n)) := by
              conv_lhs => rw [← hn]
              rw [pow_add, map_mul, ← mul_assoc, map_pow, hr, ← map_mul]
            calc
              s * algebraMap R (Localization.Away f) (f ^ max m n * g ^ (max m n - m))
                = (s * algebraMap R (Localization.Away f) (f ^ max m n)) *
                    algebraMap R (Localization.Away f) (g ^ (max m n - m)) := by
                    rw [map_mul, mul_assoc]
              _ = algebraMap R (Localization.Away f) (r * f ^ (max m n - n)) *
                    algebraMap R (Localization.Away f) (g ^ (max m n - m)) := by rw [hf_eq]
              _ = algebraMap R (Localization.Away f)
                    (r * f ^ (max m n - n) * g ^ (max m n - m)) := by
                    rw [← map_mul]
      _ = algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g))
            (r * f ^ (max m n - n) * g ^ (max m n - m)) :=
            (IsScalarTower.algebraMap_apply R (Localization.Away f)
              (Localization.Away (algebraMap R (Localization.Away f) g))
              (r * f ^ (max m n - n) * g ^ (max m n - m))).symm
  · have hab' :
        algebraMap (Localization.Away f)
          (Localization.Away (algebraMap R (Localization.Away f) g))
          (algebraMap R (Localization.Away f) a) =
        algebraMap (Localization.Away f)
          (Localization.Away (algebraMap R (Localization.Away f) g))
          (algebraMap R (Localization.Away f) b) := by
      calc
        algebraMap (Localization.Away f)
            (Localization.Away (algebraMap R (Localization.Away f) g))
            (algebraMap R (Localization.Away f) a)
          = algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g)) a :=
              (IsScalarTower.algebraMap_apply R (Localization.Away f)
                (Localization.Away (algebraMap R (Localization.Away f) g)) a).symm
        _ = algebraMap R (Localization.Away (algebraMap R (Localization.Away f) g)) b := hab
        _ = algebraMap (Localization.Away f)
              (Localization.Away (algebraMap R (Localization.Away f) g))
              (algebraMap R (Localization.Away f) b) :=
              IsScalarTower.algebraMap_apply R (Localization.Away f)
                (Localization.Away (algebraMap R (Localization.Away f) g)) b
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (algebraMap R (Localization.Away f) g) hab'
    have hpow : algebraMap R (Localization.Away f) (g ^ m * a) =
        algebraMap R (Localization.Away f) (g ^ m * b) := by
      simpa only [map_mul, map_pow] using hm
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq f hpow
    refine ⟨max m n, ?_⟩
    have hm' : m + (max m n - m) = max m n := Nat.add_sub_of_le (le_max_left m n)
    have hn' : n + (max m n - n) = max m n := Nat.add_sub_of_le (le_max_right m n)
    calc
      (f * g) ^ max m n * a
        = (f ^ (n + (max m n - n)) * g ^ (m + (max m n - m))) * a := by
            rw [mul_pow, hm', hn']
      _ = f ^ (max m n - n) * g ^ (max m n - m) * (f ^ n * (g ^ m * a)) := by
            rw [pow_add, pow_add]; ring
      _ = f ^ (max m n - n) * g ^ (max m n - m) * (f ^ n * (g ^ m * b)) := by rw [hn]
      _ = (f ^ (n + (max m n - n)) * g ^ (m + (max m n - m))) * b := by
            rw [pow_add, pow_add]; ring
      _ = (f * g) ^ max m n * b := by
            rw [mul_pow, hm', hn']

/-- `InvElIds` item 1 (`algebra.tex`, Lemma 2): iterated localization
`(R_f)_g` is canonically `R`-algebra equivalent to `R_{fg}`. -/
noncomputable def locAwayCompEquiv (f g : R) :
    Localization.Away (algebraMap R (Localization.Away f) g) ≃ₐ[R] Localization.Away (f * g) :=
  let instLoc : IsLocalization.Away (f * g)
      (Localization.Away (algebraMap R (Localization.Away f) g)) :=
    isLocalizationAway_comp_aux f g
  @IsLocalization.algEquiv R _ (Submonoid.powers (f * g))
    (Localization.Away (algebraMap R (Localization.Away f) g)) _ _ instLoc
    (Localization.Away (f * g)) _ _ _

/-- Ring equivalence form of `InvElIds` item 1. -/
noncomputable def locAwayCompRingEquiv (f g : R) :
    Localization.Away (algebraMap R (Localization.Away f) g) ≃+* Localization.Away (f * g) :=
  (locAwayCompEquiv f g).toRingEquiv

/-- `Under (CommRingCat.of R)` isomorphism form of `InvElIds` item 1. -/
noncomputable def locAwayCompUnderIso (f g : R) :
    CommRingCat.mkUnder (CommRingCat.of R)
        (Localization.Away (algebraMap R (Localization.Away f) g)) ≅
      CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away (f * g)) :=
  (locAwayCompEquiv f g).toUnder

/-- `InvElIds` item 2 (`algebra.tex`, Lemma 2): when `f : R` is a unit,
`R_f ≃ₐ[R] R`. -/
noncomputable def locAwayOfIsUnitEquiv {f : R} (hf : IsUnit f) :
    Localization.Away f ≃ₐ[R] R :=
  let instLoc : IsLocalization.Away f R :=
    IsLocalization.Away.mk f (by simpa using hf)
      (fun r ↦ ⟨0, r, by simp⟩) (fun a b h ↦ ⟨0, by simpa using h⟩)
  @IsLocalization.algEquiv R _ (Submonoid.powers f) (Localization.Away f) _ _ _ R _ _ instLoc

/-- Ring equivalence form of `InvElIds` item 2. -/
noncomputable def locAwayOfIsUnitRingEquiv {f : R} (hf : IsUnit f) :
    Localization.Away f ≃+* R :=
  (locAwayOfIsUnitEquiv hf).toRingEquiv

/-- `Under (CommRingCat.of R)` isomorphism form of `InvElIds` item 2. -/
noncomputable def locAwayOfIsUnitUnderIso {f : R} (hf : IsUnit f) :
    CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away f) ≅
      CommRingCat.mkUnder (CommRingCat.of R) R :=
  (locAwayOfIsUnitEquiv hf).toUnder

/-- `InvElIds` item 3 (`algebra.tex`, Lemma 2): if `f` becomes a unit in `R_g` and
`g` becomes a unit in `R_f`, then `R_f ≃ₐ[R] R_g`. -/
noncomputable def locAwayBiInvEquiv {f g : R}
    (hf : IsUnit (algebraMap R (Localization.Away g) f))
    (hg : IsUnit (algebraMap R (Localization.Away f) g)) :
    Localization.Away f ≃ₐ[R] Localization.Away g :=
  AlgEquiv.ofAlgHom
    (IsLocalization.Away.liftAlgHom (A := R) (R := R) (S := Localization.Away f)
      (P := Localization.Away g) f (f := Algebra.ofId R (Localization.Away g)) hf)
    (IsLocalization.Away.liftAlgHom (A := R) (R := R) (S := Localization.Away g)
      (P := Localization.Away f) g (f := Algebra.ofId R (Localization.Away f)) hg)
    (by
      have hss : Subsingleton (Localization.Away g →ₐ[R] Localization.Away g) :=
        IsLocalization.algHom_subsingleton (Submonoid.powers g)
      exact @Subsingleton.elim _ hss _ _)
    (by
      have hss : Subsingleton (Localization.Away f →ₐ[R] Localization.Away f) :=
        IsLocalization.algHom_subsingleton (Submonoid.powers f)
      exact @Subsingleton.elim _ hss _ _)

/-- Ring equivalence form of `InvElIds` item 3. -/
noncomputable def locAwayBiInvRingEquiv {f g : R}
    (hf : IsUnit (algebraMap R (Localization.Away g) f))
    (hg : IsUnit (algebraMap R (Localization.Away f) g)) :
    Localization.Away f ≃+* Localization.Away g :=
  (locAwayBiInvEquiv hf hg).toRingEquiv

/-- `Under (CommRingCat.of R)` isomorphism form of `InvElIds` item 3. -/
noncomputable def locAwayBiInvUnderIso {f g : R}
    (hf : IsUnit (algebraMap R (Localization.Away g) f))
    (hg : IsUnit (algebraMap R (Localization.Away f) g)) :
    CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away f) ≅
      CommRingCat.mkUnder (CommRingCat.of R) (Localization.Away g) :=
  (locAwayBiInvEquiv hf hg).toUnder

end InvElIds

section IntWitness

/-- Non-vacuous witness of `InvElIds` item 1 on `ℤ`: `(ℤ[1/2])[1/3] ≃ₐ[ℤ] ℤ[1/6]`. -/
noncomputable def intInvTwoToSixAlgEquiv :
    Localization.Away (algebraMap ℤ (Localization.Away (2 : ℤ)) 3) ≃ₐ[ℤ]
      Localization.Away (6 : ℤ) :=
  locAwayCompEquiv (2 : ℤ) 3

end IntWitness

end Papers.arxiv_2212_02902
