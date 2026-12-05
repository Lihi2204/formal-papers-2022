module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alden Bradford, "An even more
   straightforward proof of Descartes's circle theorem", arXiv:2211.05539 (v1),
   https://arxiv.org/abs/2211.05539v1, DOI: https://doi.org/10.1007/s00283-022-10234-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05539.CayleyMenger
public import Papers.arxiv_2211_05539.BlockCongruence
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Descartes's Circle Theorem and the Soddy–Gosset Theorem

This module formalizes Sections 1, 3, and 4 (together with the Section 2 `|U| = 6v` volume bridge)
of Alden Bradford, *An even more straightforward proof of Descartes's circle theorem*
(`arXiv:2211.05539v1`), on canonical `EuclideanGeometry.Sphere` and `Affine.Simplex` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_05539.det_bradfordU_sq_eq` and
  `Papers.arxiv_2211_05539.abs_det_bradfordU_eq`: Section 2 bridge identifying
  `|(bradfordU T.points).det|` with `6 * T.volume` for a tetrahedron `T` in `ℝ³`.
- `Papers.arxiv_2211_05539.AreSignedTangentSpheres`: signed mutual tangency of two spheres
  `s₁, s₂ : EuclideanGeometry.Sphere P` with signed radii `r₁, r₂ : ℝ` (`|rᵢ| = sᵢ.radius`),
  covering external tangency (`r₁ * r₂ > 0`) and internal tangency (`r₁ > 0, r₂ < 0` or vice
  versa), together with `dist_sq_eq_add_sq_of_areSignedTangentSpheres` (`dist² = (r₁ + r₂)²`) and
  `cayleyMengerPointsMatrix_centers_eq_tangentCayleyMengerMatrix`.
- `Papers.arxiv_2211_05539.simplex_volume_sq_of_areSignedTangentSpheres` and
  `Papers.arxiv_2211_05539.tetrahedron_volume_sq_of_areSignedTangentSpheres`: squared volume
  formulas for the `(n + 1)`-simplex and tetrahedron spanned by the centers of mutually tangent
  spheres (Sections 3 and 4).
- `Papers.arxiv_2211_05539.soddy_gosset_of_not_affineIndependent`,
  `Papers.arxiv_2211_05539.soddy_gosset_of_finrank_le`,
  `Papers.arxiv_2211_05539.soddy_gosset_euclideanSpace`,
  `Papers.arxiv_2211_05539.soddy_gosset_of_isExtTangent`, and
  `Papers.arxiv_2211_05539.soddy_gosset_of_enclosing`: the Soddy–Gosset theorem in general
  dimension `1 ≤ n` (Section 4).
- `Papers.arxiv_2211_05539.descartes_circle_theorem_of_coplanar`,
  `Papers.arxiv_2211_05539.descartes_circle_theorem_of_finrank_le_two`,
  `Papers.arxiv_2211_05539.descartes_circle_theorem`,
  `Papers.arxiv_2211_05539.descartes_circle_theorem_extTangent`, and
  `Papers.arxiv_2211_05539.descartes_circle_theorem_enclosing`: Descartes's circle theorem for
  coplanar and planar configurations of four mutually tangent circles (Sections 1 and 3).

## Source correspondence

- `main.tex` (`arXiv:2211.05539v1`):
  - Section 1 (`Introduction`, lines 23–27): `AreSignedTangentSpheres`,
    `dist_sq_eq_add_sq_of_areSignedTangentSpheres`, `descartes_circle_theorem`,
    `descartes_circle_theorem_extTangent`, `descartes_circle_theorem_enclosing`.
  - Section 2 (`Cayley-Menger determinants`, line 82): `det_bradfordU_sq_eq`,
    `abs_det_bradfordU_eq`.
  - Section 3 (`Proof`, lines 88–95): `tetrahedron_volume_sq_of_areSignedTangentSpheres`,
    `descartes_circle_theorem_of_coplanar`, `descartes_circle_theorem_of_finrank_le_two`.
  - Section 4 (`Generalizing to higher dimensions`, lines 162–177):
    `simplex_volume_sq_of_areSignedTangentSpheres`, `soddy_gosset_of_not_affineIndependent`,
    `soddy_gosset_of_finrank_le`, `soddy_gosset_euclideanSpace`, `soddy_gosset_of_isExtTangent`,
    `soddy_gosset_of_enclosing`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2211_05539

/-! ### 1. Section 2 bridge: `|U| = 6v` for a tetrahedron in `ℝ³` -/

section TetrahedronVolumeBridge

/-- **Bradford's Section 2 `|U|² = (6v)²` identity.** For any tetrahedron
`T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`,
`(bradfordU T.points).det ^ 2 = (6 * T.volume) ^ 2`. -/
theorem det_bradfordU_sq_eq (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    (bradfordU T.points).det ^ 2 = (6 * T.volume) ^ 2 := by
  have h1 := det_cayleyMengerPointsMatrix_three T
  have h2 := det_cayleyMengerPointsMatrix_two_eq_eight_mul_det_bradfordU_sq T.points
  linarith [show (6 * T.volume) ^ 2 = 36 * T.volume ^ 2 by ring]

/-- **Bradford's Section 2 `|U| = 6v` identity.** Since `Affine.Simplex.volume` is positive,
`|(bradfordU T.points).det| = 6 * T.volume`. -/
theorem abs_det_bradfordU_eq (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    |(bradfordU T.points).det| = 6 * T.volume := by
  have hvol : 0 ≤ 6 * T.volume := by positivity [T.volume_pos]
  refine (sq_eq_sq₀ (abs_nonneg _) hvol).mp ?_
  rw [sq_abs, det_bradfordU_sq_eq]

end TetrahedronVolumeBridge

/-! ### 2. Signed mutual tangency on `EuclideanGeometry.Sphere` -/

section SignedTangency

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Two spheres `s₁, s₂ : EuclideanGeometry.Sphere P` are mutually tangent with signed radii
`r₁, r₂ : ℝ` when `|r₁| = s₁.radius`, `|r₂| = s₂.radius`, and either they are externally tangent
with `r₁` and `r₂` of the same strict sign (`0 < r₁ * r₂`), or one is internally tangent to the
other with positive inner signed radius and negative enclosing signed radius. -/
def AreSignedTangentSpheres (s₁ s₂ : EuclideanGeometry.Sphere P) (r₁ r₂ : ℝ) : Prop :=
  |r₁| = s₁.radius ∧ |r₂| = s₂.radius ∧
    ((0 < r₁ * r₂ ∧ s₁.IsExtTangent s₂) ∨
      (0 < r₁ ∧ r₂ < 0 ∧ s₁.IsIntTangent s₂) ∨
      (r₁ < 0 ∧ 0 < r₂ ∧ s₂.IsIntTangent s₁))

/-- Definitional unfolding of `AreSignedTangentSpheres`. -/
theorem areSignedTangentSpheres_def (s₁ s₂ : EuclideanGeometry.Sphere P) (r₁ r₂ : ℝ) :
    AreSignedTangentSpheres s₁ s₂ r₁ r₂ ↔
      |r₁| = s₁.radius ∧ |r₂| = s₂.radius ∧
        ((0 < r₁ * r₂ ∧ s₁.IsExtTangent s₂) ∨
          (0 < r₁ ∧ r₂ < 0 ∧ s₁.IsIntTangent s₂) ∨
          (r₁ < 0 ∧ 0 < r₂ ∧ s₂.IsIntTangent s₁)) :=
  Iff.rfl

/-- `simp`-normal characterization of `AreSignedTangentSpheres`. -/
@[simp]
theorem areSignedTangentSpheres_iff (s₁ s₂ : EuclideanGeometry.Sphere P) (r₁ r₂ : ℝ) :
    AreSignedTangentSpheres s₁ s₂ r₁ r₂ ↔
      |r₁| = s₁.radius ∧ |r₂| = s₂.radius ∧
        (((0 < r₁ ∧ 0 < r₂ ∨ r₁ < 0 ∧ r₂ < 0) ∧ s₁.IsExtTangent s₂) ∨
          (0 < r₁ ∧ r₂ < 0 ∧ s₁.IsIntTangent s₂) ∨
          (r₁ < 0 ∧ 0 < r₂ ∧ s₂.IsIntTangent s₁)) := by
  simp [areSignedTangentSpheres_def, mul_pos_iff]

/-- Symmetry of signed mutual tangency. -/
theorem areSignedTangentSpheres_symm {s₁ s₂ : EuclideanGeometry.Sphere P} {r₁ r₂ : ℝ}
    (h : AreSignedTangentSpheres s₁ s₂ r₁ r₂) :
    AreSignedTangentSpheres s₂ s₁ r₂ r₁ := by
  rcases h with ⟨hr₁, hr₂, ⟨hprod, hext⟩ | ⟨h1, h2, hint⟩ | ⟨h1, h2, hint⟩⟩
  · exact ⟨hr₂, hr₁, Or.inl ⟨by rwa [mul_comm], hext.symm⟩⟩
  · exact ⟨hr₂, hr₁, Or.inr (Or.inr ⟨h2, h1, hint⟩)⟩
  · exact ⟨hr₂, hr₁, Or.inr (Or.inl ⟨h2, h1, hint⟩)⟩

/-- Commutativity of signed mutual tangency. -/
theorem areSignedTangentSpheres_comm (s₁ s₂ : EuclideanGeometry.Sphere P) (r₁ r₂ : ℝ) :
    AreSignedTangentSpheres s₁ s₂ r₁ r₂ ↔ AreSignedTangentSpheres s₂ s₁ r₂ r₁ :=
  ⟨areSignedTangentSpheres_symm, areSignedTangentSpheres_symm⟩

/-- External tangency with positive signed radii implies `AreSignedTangentSpheres`. -/
theorem areSignedTangentSpheres_of_isExtTangent {s₁ s₂ : EuclideanGeometry.Sphere P} {r₁ r₂ : ℝ}
    (hr₁ : |r₁| = s₁.radius) (hr₂ : |r₂| = s₂.radius)
    (h1 : 0 < r₁) (h2 : 0 < r₂) (htan : s₁.IsExtTangent s₂) :
    AreSignedTangentSpheres s₁ s₂ r₁ r₂ :=
  ⟨hr₁, hr₂, Or.inl ⟨mul_pos h1 h2, htan⟩⟩

/-- Internal tangency `s₁.IsIntTangent s₂` with `0 < r₁` and `r₂ < 0` implies
`AreSignedTangentSpheres`. -/
theorem areSignedTangentSpheres_of_isIntTangent {s₁ s₂ : EuclideanGeometry.Sphere P} {r₁ r₂ : ℝ}
    (hr₁ : |r₁| = s₁.radius) (hr₂ : |r₂| = s₂.radius)
    (h1 : 0 < r₁) (h2 : r₂ < 0) (htan : s₁.IsIntTangent s₂) :
    AreSignedTangentSpheres s₁ s₂ r₁ r₂ :=
  ⟨hr₁, hr₂, Or.inr (Or.inl ⟨h1, h2, htan⟩)⟩

/-- **Bradford's signed distance relation (`dᵢⱼ² = (rᵢ + rⱼ)²`).** If `s₁` and `s₂` are mutually
tangent with signed radii `r₁` and `r₂`, then `dist s₁.center s₂.center ^ 2 = (r₁ + r₂) ^ 2`. -/
theorem dist_sq_eq_add_sq_of_areSignedTangentSpheres {s₁ s₂ : EuclideanGeometry.Sphere P}
    {r₁ r₂ : ℝ} (h : AreSignedTangentSpheres s₁ s₂ r₁ r₂) :
    dist s₁.center s₂.center ^ 2 = (r₁ + r₂) ^ 2 := by
  rcases h with ⟨hr₁, hr₂, ⟨hprod, hext⟩ | ⟨h1, h2, hint⟩ | ⟨h1, h2, hint⟩⟩
  · rw [hext.dist_center, ← hr₁, ← hr₂]
    rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2]
    · rw [abs_of_neg h1, abs_of_neg h2]
      ring
  · rw [hint.dist_center, ← hr₁, ← hr₂, abs_of_pos h1, abs_of_neg h2]
    ring
  · rw [dist_comm, hint.dist_center, ← hr₁, ← hr₂, abs_of_neg h1, abs_of_pos h2]
    ring

/-- **Matrix identification `D(centers) = D(r)`.** For `n + 2` pairwise signed-tangent spheres, the
bordered Cayley–Menger matrix of their centers equals `tangentCayleyMengerMatrix n r`. -/
theorem cayleyMengerPointsMatrix_centers_eq_tangentCayleyMengerMatrix
    {n : ℕ} (s : Fin (n + 2) → EuclideanGeometry.Sphere P) (r : Fin (n + 2) → ℝ)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    cayleyMengerPointsMatrix (fun i ↦ (s i).center) = tangentCayleyMengerMatrix n r := by
  ext a b
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, dist_sq_eq_add_sq_of_areSignedTangentSpheres (htan i j hij)]

end SignedTangency

/-! ### 3. Simplex volume formulas for tangent spheres (Sections 3 and 4) -/

section VolumeFormulas

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **General `(n + 1)`-simplex volume formula (Section 4).** For `1 ≤ n` and `n + 2` pairwise
signed-tangent spheres with nonzero signed radii `r`, the simplex `T` spanned by their centers
satisfies
`T.volume ^ 2 = 2 ^ n * ((∏ i, r i) / (n + 1)!) ^ 2 * ((∑ i, (r i)⁻¹) ^ 2 - n * ∑ i, (r i)⁻¹ ^ 2)`.
-/
theorem simplex_volume_sq_of_areSignedTangentSpheres {n : ℕ} (hn : 1 ≤ n)
    (T : Affine.Simplex ℝ P (n + 1)) (s : Fin (n + 2) → EuclideanGeometry.Sphere P)
    (r : Fin (n + 2) → ℝ) (hT : T.points = fun i ↦ (s i).center) (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    T.volume ^ 2 =
      2 ^ n * ((∏ i, r i) / ((n + 1).factorial : ℝ)) ^ 2 *
        ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
  have h1 := det_cayleyMengerPointsMatrix_eq_volume_sq T
  rw [hT, cayleyMengerPointsMatrix_centers_eq_tangentCayleyMengerMatrix s r htan,
    det_tangentCayleyMengerMatrix hn hr] at h1
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have h2pow : (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n := by
    rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add]
  have hcancel :
      (((n + 1).factorial : ℝ) * T.volume) ^ 2 =
        (2 : ℝ) ^ n * (∏ i, r i) ^ 2 *
          ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hsign hpow)
    calc
      (-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * (((n + 1).factorial : ℝ) * T.volume) ^ 2 =
          (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n + 1) * (∏ i, r i) ^ 2 *
            ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := h1.symm
      _ = (-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) *
            ((2 : ℝ) ^ n * (∏ i, r i) ^ 2 *
              ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2)) := by
          rw [h2pow]
          ring
  rw [mul_pow] at hcancel
  have hdiv := congrArg (fun x ↦ x / ((n + 1).factorial : ℝ) ^ 2) hcancel
  have hfac2 : ((n + 1).factorial : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hfac
  calc
    T.volume ^ 2 = (((n + 1).factorial : ℝ) ^ 2 * T.volume ^ 2) / ((n + 1).factorial : ℝ) ^ 2 := by
      field_simp
    _ = ((2 : ℝ) ^ n * (∏ i, r i) ^ 2 *
          ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2)) / ((n + 1).factorial : ℝ) ^ 2 :=
      hdiv
    _ = 2 ^ n * ((∏ i, r i) / ((n + 1).factorial : ℝ)) ^ 2 *
          ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
      field_simp

/-- **Tetrahedron volume formula (Section 3).** For four mutually signed-tangent spheres with
nonzero signed radii `r : Fin 4 → ℝ`, the tetrahedron `T` spanned by their centers satisfies
`T.volume ^ 2 = (r 0 * r 1 * r 2 * r 3 / 3) ^ 2 * ((∑ i, (r i)⁻¹) ^ 2 - 2 * ∑ i, (r i)⁻¹ ^ 2)`.
-/
theorem tetrahedron_volume_sq_of_areSignedTangentSpheres
    (T : Affine.Simplex ℝ P 3) (s : Fin 4 → EuclideanGeometry.Sphere P)
    (r : Fin 4 → ℝ) (hT : T.points = fun i ↦ (s i).center) (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    T.volume ^ 2 =
      (r 0 * r 1 * r 2 * r 3 / 3) ^ 2 *
        ((∑ i : Fin 4, (r i)⁻¹) ^ 2 - 2 * ∑ i : Fin 4, ((r i)⁻¹) ^ 2) := by
  have h := simplex_volume_sq_of_areSignedTangentSpheres (n := 2) (by omega) T s r hT hr htan
  rw [Fin.prod_univ_four] at h
  have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
  rw [h, hfac]
  ring

end VolumeFormulas

/-! ### 4. The Soddy–Gosset theorem in general dimension (Section 4) -/

section SoddyGosset

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **Soddy–Gosset theorem for affinely dependent sphere centers.** If `1 ≤ n` and `n + 2`
spheres with nonzero signed radii `r` are pairwise signed-tangent with affinely dependent centers,
then `(∑ i, (r i)⁻¹) ^ 2 = n * ∑ i, (r i)⁻¹ ^ 2`. -/
theorem soddy_gosset_of_not_affineIndependent {n : ℕ} (hn : 1 ≤ n)
    (s : Fin (n + 2) → EuclideanGeometry.Sphere P) (r : Fin (n + 2) → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j))
    (hdep : ¬ AffineIndependent ℝ (fun i ↦ (s i).center)) :
    (∑ i, (r i)⁻¹) ^ 2 = (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2 := by
  have h0 := det_cayleyMengerPointsMatrix_eq_zero_of_not_affineIndependent _ hdep
  rw [cayleyMengerPointsMatrix_centers_eq_tangentCayleyMengerMatrix s r htan,
    det_tangentCayleyMengerMatrix hn hr] at h0
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero (2 * n + 1) (by norm_num)
  have hprod : (∏ i, r i) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i)
  have hdiff : (∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsign hpow) hprod)
    simpa [mul_assoc] using h0
  exact sub_eq_zero.mp hdiff

/-- **Soddy–Gosset theorem in dimension at most `n` (Section 4).** For `1 ≤ n` and `n + 2`
pairwise signed-tangent spheres in an Euclidean affine space of dimension at most `n`,
`(∑ i, (r i)⁻¹) ^ 2 = n * ∑ i, (r i)⁻¹ ^ 2`. -/
theorem soddy_gosset_of_finrank_le [Module.Finite ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hrank : Module.finrank ℝ V ≤ n)
    (s : Fin (n + 2) → EuclideanGeometry.Sphere P) (r : Fin (n + 2) → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    (∑ i, (r i)⁻¹) ^ 2 = (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2 := by
  have h0 := det_cayleyMengerPointsMatrix_eq_zero_of_finrank_le hrank (fun i ↦ (s i).center)
  rw [cayleyMengerPointsMatrix_centers_eq_tangentCayleyMengerMatrix s r htan,
    det_tangentCayleyMengerMatrix hn hr] at h0
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero (2 * n + 1) (by norm_num)
  have hprod : (∏ i, r i) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i)
  have hdiff : (∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsign hpow) hprod)
    simpa [mul_assoc] using h0
  exact sub_eq_zero.mp hdiff

/-- **Soddy–Gosset theorem in `EuclideanSpace ℝ (Fin n)` (Section 4).** -/
theorem soddy_gosset_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    (s : Fin (n + 2) → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin n)))
    (r : Fin (n + 2) → ℝ) (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    (∑ i, (r i)⁻¹) ^ 2 = (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2 :=
  soddy_gosset_of_finrank_le hn (by simp) s r hr htan

/-- **Soddy–Gosset theorem for mutually externally tangent spheres.** -/
theorem soddy_gosset_of_isExtTangent [Module.Finite ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hrank : Module.finrank ℝ V ≤ n)
    (s : Fin (n + 2) → EuclideanGeometry.Sphere P)
    (hpos : ∀ i, 0 < (s i).radius)
    (htan : ∀ i j, i ≠ j → (s i).IsExtTangent (s j)) :
    (∑ i, ((s i).radius)⁻¹) ^ 2 = (n : ℝ) * ∑ i, (((s i).radius)⁻¹) ^ 2 :=
  soddy_gosset_of_finrank_le hn hrank s (fun i ↦ (s i).radius)
    (fun i ↦ ne_of_gt (hpos i))
    (fun i j hij ↦ areSignedTangentSpheres_of_isExtTangent
      (abs_of_pos (hpos i)) (abs_of_pos (hpos j)) (hpos i) (hpos j) (htan i j hij))

/-- **Soddy–Gosset theorem with one enclosing sphere `s k`.** -/
theorem soddy_gosset_of_enclosing [Module.Finite ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hrank : Module.finrank ℝ V ≤ n)
    (s : Fin (n + 2) → EuclideanGeometry.Sphere P)
    (hpos : ∀ i, 0 < (s i).radius) (k : Fin (n + 2))
    (hint : ∀ i ≠ k, (s i).IsIntTangent (s k))
    (hext : ∀ i ≠ k, ∀ j ≠ k, i ≠ j → (s i).IsExtTangent (s j)) :
    (∑ i, (if i = k then -((s k).radius)⁻¹ else ((s i).radius)⁻¹)) ^ 2 =
      (n : ℝ) * ∑ i, (((s i).radius)⁻¹) ^ 2 := by
  let r : Fin (n + 2) → ℝ := fun i ↦ if i = k then -(s k).radius else (s i).radius
  have hr : ∀ i, r i ≠ 0 := fun i ↦ by
    dsimp [r]
    split_ifs with hik
    · exact neg_ne_zero.mpr (ne_of_gt (hpos k))
    · exact ne_of_gt (hpos i)
  have htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j) := by
    intro i j hij
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := hij.symm
      have h1 : |r i| = (s i).radius := by simp [r, abs_of_pos (hpos i)]
      have h2 : |r j| = (s j).radius := by simp [r, hjk, abs_of_pos (hpos j)]
      have hn1 : r i < 0 := by simp [r, hpos i]
      have hp2 : 0 < r j := by simp [r, hjk, hpos j]
      exact areSignedTangentSpheres_symm
        (areSignedTangentSpheres_of_isIntTangent h2 h1 hp2 hn1 (hint j hjk))
    · by_cases hjk : j = k
      · subst hjk
        have h1 : |r i| = (s i).radius := by simp [r, hik, abs_of_pos (hpos i)]
        have h2 : |r j| = (s j).radius := by simp [r, abs_of_pos (hpos j)]
        have hp1 : 0 < r i := by simp [r, hik, hpos i]
        have hn2 : r j < 0 := by simp [r, hpos j]
        exact areSignedTangentSpheres_of_isIntTangent h1 h2 hp1 hn2 (hint i hik)
      · have h1 : |r i| = (s i).radius := by simp [r, hik, abs_of_pos (hpos i)]
        have h2 : |r j| = (s j).radius := by simp [r, hjk, abs_of_pos (hpos j)]
        have hp1 : 0 < r i := by simp [r, hik, hpos i]
        have hp2 : 0 < r j := by simp [r, hjk, hpos j]
        exact areSignedTangentSpheres_of_isExtTangent h1 h2 hp1 hp2 (hext i hik j hjk hij)
  have hsg := soddy_gosset_of_finrank_le hn hrank s r hr htan
  have hinv : ∀ i, (r i)⁻¹ = if i = k then -((s k).radius)⁻¹ else ((s i).radius)⁻¹ := by
    intro i
    dsimp [r]
    split_ifs with hik
    · exact inv_neg
    · rfl
  have hinv_sq : ∀ i, ((r i)⁻¹) ^ 2 = (((s i).radius)⁻¹) ^ 2 := by
    intro i
    rw [hinv i]
    split_ifs with hik
    · subst hik
      ring
    · rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hinv i), Finset.sum_congr rfl (fun i _ ↦ hinv_sq i)] at hsg
  exact hsg

end SoddyGosset

/-! ### 5. Descartes's circle theorem (Sections 1 and 3) -/

section DescartesCircle

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **Descartes's circle theorem for coplanar sphere centers (Section 3).** If four spheres in
any Euclidean affine space have coplanar centers and are pairwise signed-tangent with nonzero
signed radii `r 0, r 1, r 2, r 3`, then
`(1 / r 0 + 1 / r 1 + 1 / r 2 + 1 / r 3) ^ 2 =`
`2 * (1 / r 0 ^ 2 + 1 / r 1 ^ 2 + 1 / r 2 ^ 2 + 1 / r 3 ^ 2)`. -/
theorem descartes_circle_theorem_of_coplanar
    (s : Fin 4 → EuclideanGeometry.Sphere P) (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j))
    (hcop : Coplanar ℝ (Set.range fun i ↦ (s i).center)) :
    (1 / r 0 + 1 / r 1 + 1 / r 2 + 1 / r 3) ^ 2 =
      2 * (1 / r 0 ^ 2 + 1 / r 1 ^ 2 + 1 / r 2 ^ 2 + 1 / r 3 ^ 2) := by
  have h0 := det_cayleyMengerPointsMatrix_eq_zero_of_coplanar (fun i ↦ (s i).center) hcop
  rw [cayleyMengerPointsMatrix_centers_eq_tangentCayleyMengerMatrix s r htan,
    det_tangentCayleyMengerMatrix_two hr] at h0
  have hprod : (r 0 * r 1 * r 2 * r 3) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hr 0) (hr 1)) (hr 2)) (hr 3)
  have hdiff : (∑ i : Fin 4, (r i)⁻¹) ^ 2 - 2 * ∑ i : Fin 4, ((r i)⁻¹) ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (32 : ℝ) ≠ 0) hprod)
    simpa [mul_assoc] using h0
  have heq := sub_eq_zero.mp hdiff
  simp only [Fin.sum_univ_four, one_div, inv_pow] at heq ⊢
  linarith [show (r 0)⁻¹ + ((r 1)⁻¹ + ((r 2)⁻¹ + (r 3)⁻¹)) =
    (r 0)⁻¹ + (r 1)⁻¹ + (r 2)⁻¹ + (r 3)⁻¹ by ring]

/-- **Descartes's circle theorem in dimension at most `2` (Section 3).** -/
theorem descartes_circle_theorem_of_finrank_le_two [Module.Finite ℝ V]
    (hrank : Module.finrank ℝ V ≤ 2)
    (s : Fin 4 → EuclideanGeometry.Sphere P) (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    (1 / r 0 + 1 / r 1 + 1 / r 2 + 1 / r 3) ^ 2 =
      2 * (1 / r 0 ^ 2 + 1 / r 1 ^ 2 + 1 / r 2 ^ 2 + 1 / r 3 ^ 2) := by
  have heq := soddy_gosset_of_finrank_le (n := 2) (by omega) hrank s r hr htan
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  simpa only [Nat.cast_ofNat, one_div, inv_pow, add_assoc] using heq

/-- **Descartes's circle theorem in the Euclidean plane `ℝ²` (Section 1).** -/
theorem descartes_circle_theorem
    (s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0)
    (htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) :
    (1 / r 0 + 1 / r 1 + 1 / r 2 + 1 / r 3) ^ 2 =
      2 * (1 / r 0 ^ 2 + 1 / r 1 ^ 2 + 1 / r 2 ^ 2 + 1 / r 3 ^ 2) :=
  descartes_circle_theorem_of_finrank_le_two (by simp) s r hr htan

/-- **Descartes's circle theorem for four mutually externally tangent circles in `ℝ²`.** -/
theorem descartes_circle_theorem_extTangent
    (s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hpos : ∀ i, 0 < (s i).radius)
    (htan : ∀ i j, i ≠ j → (s i).IsExtTangent (s j)) :
    (1 / (s 0).radius + 1 / (s 1).radius + 1 / (s 2).radius + 1 / (s 3).radius) ^ 2 =
      2 * (1 / (s 0).radius ^ 2 + 1 / (s 1).radius ^ 2 +
        1 / (s 2).radius ^ 2 + 1 / (s 3).radius ^ 2) :=
  descartes_circle_theorem s (fun i ↦ (s i).radius)
    (fun i ↦ ne_of_gt (hpos i))
    (fun i j hij ↦ areSignedTangentSpheres_of_isExtTangent
      (abs_of_pos (hpos i)) (abs_of_pos (hpos j)) (hpos i) (hpos j) (htan i j hij))

/-- **Descartes's circle theorem in `ℝ²` when circle `s k` encloses the other three circles.** -/
theorem descartes_circle_theorem_enclosing
    (s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hpos : ∀ i, 0 < (s i).radius) (k : Fin 4)
    (hint : ∀ i ≠ k, (s i).IsIntTangent (s k))
    (hext : ∀ i ≠ k, ∀ j ≠ k, i ≠ j → (s i).IsExtTangent (s j)) :
    ((if 0 = k then -(1 / (s k).radius) else 1 / (s 0).radius) +
        (if 1 = k then -(1 / (s k).radius) else 1 / (s 1).radius) +
        (if 2 = k then -(1 / (s k).radius) else 1 / (s 2).radius) +
        (if 3 = k then -(1 / (s k).radius) else 1 / (s 3).radius)) ^ 2 =
      2 * (1 / (s 0).radius ^ 2 + 1 / (s 1).radius ^ 2 +
        1 / (s 2).radius ^ 2 + 1 / (s 3).radius ^ 2) := by
  have heq := soddy_gosset_of_enclosing (n := 2) (by omega) (by simp) s hpos k hint hext
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at heq
  simpa only [Nat.cast_ofNat, one_div, inv_pow, add_assoc] using heq

end DescartesCircle

/-! ### 6. Non-vacuity and concrete geometric witnesses -/

section NonVacuityWitnesses

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [pt2, Real.dist_eq, sq_abs]

private lemma dist_pt2_eq (x₁ y₁ x₂ y₂ d : ℝ) (hd : 0 ≤ d)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = d := by
  refine (sq_eq_sq₀ dist_nonneg hd).mp ?_
  rw [dist_pt2_sq, h]

private lemma extTangent_pt2 {x₁ y₁ r₁ x₂ y₂ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hd : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = (r₁ + r₂) ^ 2) :
    (⟨pt2 x₁ y₁, r₁⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).IsExtTangent
      ⟨pt2 x₂ y₂, r₂⟩ :=
  EuclideanGeometry.Sphere.isExtTangent_iff_dist_center.mpr
    ⟨dist_pt2_eq x₁ y₁ x₂ y₂ (r₁ + r₂) (by positivity) hd, hr₁, hr₂⟩

private lemma intTangent_pt2 {x₁ y₁ r₁ x₂ y₂ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hr12 : r₁ ≤ r₂) (hd : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = (r₂ - r₁) ^ 2) :
    (⟨pt2 x₁ y₁, r₁⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).IsIntTangent
      ⟨pt2 x₂ y₂, r₂⟩ :=
  EuclideanGeometry.Sphere.isIntTangent_iff_dist_center.mpr
    ⟨dist_pt2_eq x₁ y₁ x₂ y₂ (r₂ - r₁) (by linarith) hd, hr₁, hr₂⟩

private lemma pt2_ne {x₁ y₁ x₂ y₂ : ℝ} (heq : pt2 x₁ y₁ = pt2 x₂ y₂)
    (h : x₁ ≠ x₂ ∨ y₁ ≠ y₂) : False := by
  rcases h with hx | hy
  · have h0 : x₁ = x₂ := by
      simpa [pt2] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    exact hx h0
  · have h1 : y₁ = y₂ := by
      simpa [pt2] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    exact hy h1

/-- **Example 1 (enclosing circle in `ℝ²`).** Four circles with centers `(-3, 0)`, `(3, 0)`,
`(0, 4)`, `(0, 0)` and radii `3, 3, 2, 6` (the fourth enclosing the first three), realizing signed
radii `(3, 3, 2, -6)` and `(1/3 + 1/3 + 1/2 - 1/6)^2 = 1 = 2*(1/9 + 1/9 + 1/4 + 1/36)`. -/
theorem witness_enclosing_plane_circles :
    ∃ (s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) (r : Fin 4 → ℝ),
      Function.Injective (fun i ↦ (s i).center) ∧
      (∀ i, 0 < (s i).radius) ∧
      (∀ i : Fin 3, ∀ j : Fin 3, i ≠ j → (s i.castSucc).IsExtTangent (s j.castSucc)) ∧
      (∀ i : Fin 3, (s i.castSucc).IsIntTangent (s 3)) ∧
      (∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j)) ∧
      (1 / r 0 + 1 / r 1 + 1 / r 2 + 1 / r 3) ^ 2 = 1 ∧
      2 * (1 / r 0 ^ 2 + 1 / r 1 ^ 2 + 1 / r 2 ^ 2 + 1 / r 3 ^ 2) = 1 := by
  let s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    ![⟨pt2 (-3) 0, 3⟩, ⟨pt2 3 0, 3⟩, ⟨pt2 0 4, 2⟩, ⟨pt2 0 0, 6⟩]
  let r : Fin 4 → ℝ := ![3, 3, 2, -6]
  have hpos : ∀ i, 0 < (s i).radius := fun i ↦ by fin_cases i <;> simp [s]
  have hext : ∀ i : Fin 3, ∀ j : Fin 3, i ≠ j →
      (s i.castSucc).IsExtTangent (s j.castSucc) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals exact extTangent_pt2 (by norm_num) (by norm_num) (by norm_num)
  have hint : ∀ i : Fin 3, (s i.castSucc).IsIntTangent (s 3) := by
    intro i
    fin_cases i
    all_goals exact intTangent_pt2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have habs : ∀ i, |r i| = (s i).radius := fun i ↦ by fin_cases i <;> simp [s, r]
  have htan : ∀ i j, i ≠ j → AreSignedTangentSpheres (s i) (s j) (r i) (r j) := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_)
    · refine Fin.lastCases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ ?_)
      change AreSignedTangentSpheres (s 3) (s j'.castSucc) (r 3) (r j'.castSucc)
      exact areSignedTangentSpheres_symm
        (areSignedTangentSpheres_of_isIntTangent (habs j'.castSucc) (habs 3)
          (by fin_cases j' <;> simp [r]) (by simp [r]) (hint j'))
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_)
      · change AreSignedTangentSpheres (s i'.castSucc) (s 3) (r i'.castSucc) (r 3)
        exact areSignedTangentSpheres_of_isIntTangent (habs i'.castSucc) (habs 3)
          (by fin_cases i' <;> simp [r]) (by simp [r]) (hint i')
      · exact areSignedTangentSpheres_of_isExtTangent (habs i'.castSucc) (habs j'.castSucc)
          (by fin_cases i' <;> simp [r]) (by fin_cases j' <;> simp [r])
          (hext i' j' fun h ↦ hij (congrArg Fin.castSucc h))
  have h1 : (1 / r 0 + 1 / r 1 + 1 / r 2 + 1 / r 3) ^ 2 = 1 := by
    simp [r]; norm_num
  have hd := descartes_circle_theorem s r (fun i ↦ by fin_cases i <;> norm_num [r]) htan
  refine ⟨s, r, ?_, hpos, hext, hint, htan, h1, by linarith⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [s] at hij
  all_goals first | rfl | exact False.elim (pt2_ne hij (by norm_num))

/-- **Example 2 (four mutually externally tangent circles in `ℝ²`).** Circles with centers
`(-3, 0)`, `(3, 0)`, `(0, 4)`, `(0, 8/5)` and positive radii `3, 3, 2, 2/5` are pairwise
externally tangent and satisfy Descartes's circle theorem. -/
theorem witness_extTangent_plane_circles :
    ∃ s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      Function.Injective (fun i ↦ (s i).center) ∧
      (∀ i, 0 < (s i).radius) ∧
      (∀ i j, i ≠ j → (s i).IsExtTangent (s j)) ∧
      (1 / (s 0).radius + 1 / (s 1).radius + 1 / (s 2).radius + 1 / (s 3).radius) ^ 2 =
        2 * (1 / (s 0).radius ^ 2 + 1 / (s 1).radius ^ 2 +
          1 / (s 2).radius ^ 2 + 1 / (s 3).radius ^ 2) := by
  let s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
    ![⟨pt2 (-3) 0, 3⟩, ⟨pt2 3 0, 3⟩, ⟨pt2 0 4, 2⟩, ⟨pt2 0 (8 / 5), 2 / 5⟩]
  have hpos : ∀ i, 0 < (s i).radius := fun i ↦ by fin_cases i <;> simp [s]
  have hext : ∀ i j, i ≠ j → (s i).IsExtTangent (s j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals exact extTangent_pt2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨s, ?_, hpos, hext, descartes_circle_theorem_extTangent s hpos hext⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [s] at hij
  all_goals first | rfl | exact False.elim (pt2_ne hij (by norm_num))

private noncomputable def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma dist_pt3_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (pt3 x₁ y₁ z₁) (pt3 x₂ y₂ z₂) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [pt3, Real.dist_eq, sq_abs]

private lemma extTangent_pt3_sqrt2 {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hd : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 = 8) :
    (⟨pt3 x₁ y₁ z₁, Real.sqrt 2⟩ :
      EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3))).IsExtTangent
      ⟨pt3 x₂ y₂ z₂, Real.sqrt 2⟩ := by
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine EuclideanGeometry.Sphere.isExtTangent_iff_dist_center.mpr ⟨?_, hr, hr⟩
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_pt3_sq, hd]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 2 + Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 by ring]

/-- **Example 3 (non-degenerate 3D tetrahedron of four mutually externally tangent spheres).**
The four spheres in `ℝ³` centered at `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)` of
radius `√2` are pairwise externally tangent, have affinely independent centers forming a
regular tetrahedron `T` of positive volume (`T.volume ^ 2 = 64 / 9`), and satisfy Bradford's
tetrahedral volume identity. -/
theorem witness_regular_tetrahedron_spheres :
    ∃ (s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3)))
      (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3),
      T.points = (fun i ↦ (s i).center) ∧
      (∀ i, (s i).radius = Real.sqrt 2) ∧
      (∀ i j, i ≠ j → (s i).IsExtTangent (s j)) ∧
      T.volume ^ 2 = 64 / 9 ∧
      0 < T.volume := by
  let s : Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3)) :=
    ![⟨pt3 1 1 1, Real.sqrt 2⟩, ⟨pt3 1 (-1) (-1), Real.sqrt 2⟩,
      ⟨pt3 (-1) 1 (-1), Real.sqrt 2⟩, ⟨pt3 (-1) (-1) 1, Real.sqrt 2⟩]
  have hind : AffineIndependent ℝ (fun i ↦ (s i).center) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun i ↦ (s i).center) 0]
    let e : Fin 3 ≃ {j : Fin 4 // j ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j ↦ j.1.pred j.2
        left_inv := fun i ↦ by simp
        right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2) }
    rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have h0 : g 1 * (-1 - 1) + g 2 * (-1 - 1) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
      simpa [e, s, pt3, vsub_eq_sub] using this
    have h1 : g 0 * (-1 - 1) + g 2 * (-1 - 1) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
      simpa [e, s, pt3, vsub_eq_sub] using this
    have h2 : g 0 * (-1 - 1) + g 1 * (-1 - 1) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
      simpa [e, s, pt3, vsub_eq_sub] using this
    intro i
    fin_cases i <;> dsimp <;> linarith
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨fun i ↦ (s i).center, hind⟩
  have hpos : ∀ i, 0 < (s i).radius := fun i ↦ by
    have : (s i).radius = Real.sqrt 2 := by fin_cases i <;> rfl
    rw [this]
    positivity
  have hext : ∀ i j, i ≠ j → (s i).IsExtTangent (s j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals exact extTangent_pt3_sqrt2 (by norm_num)
  have hvol := tetrahedron_volume_sq_of_areSignedTangentSpheres T s
    (fun i ↦ (s i).radius) rfl (fun i ↦ ne_of_gt (hpos i))
    (fun i j hij ↦ areSignedTangentSpheres_of_isExtTangent
      (abs_of_pos (hpos i)) (abs_of_pos (hpos j)) (hpos i) (hpos j) (hext i j hij))
  have hrad : ∀ i, (s i).radius = Real.sqrt 2 := fun i ↦ by fin_cases i <;> rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hvol_val : T.volume ^ 2 = 64 / 9 := by
    rw [hvol]
    simp only [Fin.sum_univ_four, hrad, inv_pow, hsq2]
    have hprod : (Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 / 3) ^ 2 = 16 / 9 := by
      calc
        (Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 / 3) ^ 2 =
            (Real.sqrt 2 ^ 2) ^ 4 / 9 := by ring
        _ = 16 / 9 := by rw [hsq2]; norm_num
    have hinv_sq : ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) ^ 2 =
        16 * (Real.sqrt 2 ^ 2)⁻¹ := by
      calc
        ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) ^ 2 =
            16 * ((Real.sqrt 2)⁻¹) ^ 2 := by ring
        _ = 16 * (Real.sqrt 2 ^ 2)⁻¹ := by rw [inv_pow]
    rw [hprod, hinv_sq, hsq2]
    norm_num
  exact ⟨s, T, rfl, hrad, hext, hvol_val, T.volume_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_05539
