module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.MetricBisection.CircleCircle

/-!
# Archimedes's Arbelos and Pappus Chain Metric Bisectors

This module formalizes the Pappus chain results in Archimedes's arbelos from Section 2 of Sergiy
Koshkin's *Bisecting horn angles* (`arXiv:2206.09499`) on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

- **Focal ellipse membership for inscribed circles**: `pappusChain_center_mem_focalEllipseLocus`
  and `pappusChain_center_mem_focalEllipseLocus_of_isTangent`.
- **Explicit infinite Pappus chain**: `pappusChainCircle`, `pappusChainCircle_def`,
  `exists_pappusChain`, and `pappusChain_sequence_centers_mem_focalEllipseLocus`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 2,
  Archimedes's arbelos and Pappus chain (Figure 3(b), line 163).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

private theorem dist_add_smul_rot90_sq
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (r : ℝ) :
    dist B (V + r • rot90 u) ^ 2 =
      ⟪B - V, u⟫_ℝ ^ 2 + (⟪B - V, rot90 u⟫_ℝ - r) ^ 2 := by
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  rw [dist_eq_norm, show B - (V + r • rot90 u) = (B - V) - r • rot90 u by abel,
    norm_sq_eq_inner_sq_add_inner_rot90_sq hu ((B - V) - r • rot90 u)]
  have h1 : ⟪(B - V) - r • rot90 u, u⟫_ℝ = ⟪B - V, u⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
  have h2 : ⟪(B - V) - r • rot90 u, rot90 u⟫_ℝ = ⟪B - V, rot90 u⟫_ℝ - r := by
    rw [inner_sub_left, real_inner_smul_left, hn2, mul_one]
  rw [h1, h2]

private theorem inner_add_smul_u_rot90
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (a b : ℝ) :
    ⟪a • u + b • rot90 u, u⟫_ℝ = a ∧ ⟪a • u + b • rot90 u, rot90 u⟫_ℝ = b := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  refine ⟨?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hu2, inner_rot90_self, mul_one, mul_zero, add_zero]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_rot90, hn2, mul_zero, mul_one, zero_add]

/-! ### Archimedes's Arbelos and Pappus Chain -/

section PappusChain

/-- **Pappus chain locus (`arXiv:2206.09499`, Section 2, Figure 3(b))**: if a circle of center `O`
satisfies the external tangency distance relation `dist O (V + R₁ • rot90 u) = R₁ + r` with the
inner arbelos circle of center `V + R₁ • rot90 u` and the internal tangency distance relation
`dist O (V + R₂ • rot90 u) = R₂ - r` with the outer arbelos circle of center `V + R₂ • rot90 u`,
then its center `O` lies on `focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂)`. -/
theorem pappusChain_center_mem_focalEllipseLocus
    {V u O : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ r : ℝ}
    (hext : dist O (V + R₁ • rot90 u) = R₁ + r)
    (hint : dist O (V + R₂ • rot90 u) = R₂ - r) :
    O ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := by
  rw [mem_focalEllipseLocus_iff, hext, hint]
  ring

/-- Tangency formulation of Pappus's chain theorem using `EuclideanGeometry.Sphere.IsExtTangent`
and `EuclideanGeometry.Sphere.IsIntTangent` together with
`theorem2_circle_circle_sameSide_metricBisector`. -/
theorem pappusChain_center_mem_focalEllipseLocus_of_isTangent
    {V u O : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ r : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hr : 0 < r)
    (hext : (Sphere.mk O r).IsExtTangent (Sphere.mk (V + R₁ • rot90 u) R₁))
    (hint : (Sphere.mk O r).IsIntTangent (Sphere.mk (V + R₂ • rot90 u) R₂)) :
    O ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := by
  have hd1 : dist O (V + R₁ • rot90 u) = R₁ + r := by
    simpa [add_comm] using hext.dist_center
  have hd2 : dist O (V + R₂ • rot90 u) = R₂ - r := hint.dist_center
  have hmem : O ∈ metricBisectorInRegion
      (Sphere.mk (V + R₁ • rot90 u) R₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (Sphere.mk (V + R₂ • rot90 u) R₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (sameSideCircleHornRegion V u R₁ R₂) := by
    have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
    refine mem_metricBisectorInRegion_iff.mpr
      ⟨mem_sameSideCircleHornRegion_iff.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [infDist_sphere_eq_abs_dist_sub_radius _ hR₁.le,
      infDist_sphere_eq_abs_dist_sub_radius _ hR₂.le, hd1, hd2,
      abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
    ring
  rwa [← theorem2_circle_circle_sameSide_metricBisector hu hR₁ hR₁₂]

/-- Explicit `n`-th circle in the Pappus chain inscribed in Archimedes's arbelos formed by the
inner circle `Sphere.mk (V + R₁ • rot90 u) R₁` and outer circle `Sphere.mk (V + R₂ • rot90 u) R₂`
tangent at `V` with `0 < R₁ < R₂`. -/
noncomputable def pappusChainCircle
    (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) (n : ℕ) :
    Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.mk
    (V + ((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • u +
      ((R₁ * R₂ * (R₁ + R₂)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • rot90 u)
    ((R₁ * R₂ * (R₂ - R₁)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂))

/-- Definitional unfolding of `pappusChainCircle`. -/
theorem pappusChainCircle_def
    (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) (n : ℕ) :
    pappusChainCircle V u R₁ R₂ n =
      Sphere.mk
        (V +
          ((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • u +
          ((R₁ * R₂ * (R₁ + R₂)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • rot90 u)
        ((R₁ * R₂ * (R₂ - R₁)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) := by
  rfl

private theorem pappusChainCircle_dist_rot90_sq
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (R₁ R₂ R : ℝ) (n : ℕ) :
    dist (pappusChainCircle V u R₁ R₂ n).center (V + R • rot90 u) ^ 2 =
      ((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) /
          ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) ^ 2 +
        ((R₁ * R₂ * (R₁ + R₂)) /
          ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂) - R) ^ 2 := by
  simp only [pappusChainCircle_def]
  rw [show V + ((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) /
        ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • u +
      ((R₁ * R₂ * (R₁ + R₂)) /
        ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • rot90 u =
      V + (((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) /
        ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • u +
        ((R₁ * R₂ * (R₁ + R₂)) /
        ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) • rot90 u) by abel,
    dist_add_smul_rot90_sq hu R]
  rcases inner_add_smul_u_rot90 hu
      ((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂))
      ((R₁ * R₂ * (R₁ + R₂)) / ((n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂)) with ⟨hx, hy⟩
  rw [add_sub_cancel_left, hx, hy]

/-- **Existence of an infinite Pappus chain (`arXiv:2206.09499`, Section 2, Figure 3(b))**: for
`‖u‖ = 1` and `0 < R₁ < R₂`, the sequence `C := pappusChainCircle V u R₁ R₂` starts with the
initial arbelos circle `Sphere.mk (V + (R₁ + R₂) • rot90 u) (R₂ - R₁)` at `n = 0`, has strictly
positive radii, is externally tangent to `S₁ := Sphere.mk (V + R₁ • rot90 u) R₁`, internally
tangent to `S₂ := Sphere.mk (V + R₂ • rot90 u) R₂`, externally tangent between consecutive terms
`C (n + 1)` and `C n`, and has all centers on
`focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂)`. -/
theorem exists_pappusChain
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    let S₁ := Sphere.mk (V + R₁ • rot90 u) R₁
    let S₂ := Sphere.mk (V + R₂ • rot90 u) R₂
    let C := pappusChainCircle V u R₁ R₂
    C 0 = Sphere.mk (V + (R₁ + R₂) • rot90 u) (R₂ - R₁) ∧
    (∀ n : ℕ, 0 < (C n).radius) ∧
    (∀ n : ℕ, (C n).IsExtTangent S₁) ∧
    (∀ n : ℕ, (C n).IsIntTangent S₂) ∧
    (∀ n : ℕ, (C (n + 1)).IsExtTangent (C n)) ∧
    (∀ n : ℕ, (C n).center ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ +
      R₂)) := by
  intro S₁ S₂ C
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hdiff : 0 < R₂ - R₁ := sub_pos.mpr hR₁₂
  have hprod : 0 < R₁ * R₂ := mul_pos hR₁ hR₂
  let D : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 + R₁ * R₂
  have hD_pos : ∀ n : ℕ, 0 < D n := fun n ↦ by dsimp only [D]; positivity
  have hC0 : C 0 = Sphere.mk (V + (R₁ + R₂) • rot90 u) (R₂ - R₁) := by
    simp only [C, pappusChainCircle_def, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_smul,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    congr 1
    · congr 1
      rw [zero_add, mul_div_cancel_left₀ _ hprod.ne']
    · rw [zero_add, mul_div_cancel_left₀ _ hprod.ne']
  have hrad_pos : ∀ n : ℕ, 0 < (C n).radius := fun n ↦ by
    simp only [C, pappusChainCircle_def]
    exact div_pos (mul_pos hprod hdiff) (hD_pos n)
  have hext₁ : ∀ n : ℕ, (C n).IsExtTangent S₁ := fun n ↦ by
    rw [Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, (hrad_pos n).le, hR₁.le⟩
    have hDn : D n ≠ 0 := (hD_pos n).ne'
    have hsq : dist (C n).center S₁.center ^ 2 = ((C n).radius + S₁.radius) ^ 2 := by
      dsimp only [C, S₁]
      rw [pappusChainCircle_dist_rot90_sq hu R₁ R₂ R₁ n, pappusChainCircle_def]
      dsimp only [D]
      field_simp [hDn]
      ring
    exact (sq_eq_sq₀ dist_nonneg (by linarith [hrad_pos n, hR₁])).mp hsq
  have hint₂ : ∀ n : ℕ, (C n).IsIntTangent S₂ := fun n ↦ by
    rw [Sphere.isIntTangent_iff_dist_center]
    refine ⟨?_, (hrad_pos n).le, hR₂.le⟩
    have hDn : D n ≠ 0 := (hD_pos n).ne'
    have hr_le : (C n).radius ≤ S₂.radius := by
      simp only [C, S₂, pappusChainCircle_def]
      rw [div_le_iff₀ (hD_pos n)]
      have hnonneg : 0 ≤ (n : ℝ) ^ 2 * (R₂ - R₁) ^ 2 * R₂ + R₁ ^ 2 * R₂ := by positivity
      dsimp only [D]
      linarith
    have hsq : dist (C n).center S₂.center ^ 2 = (S₂.radius - (C n).radius) ^ 2 := by
      dsimp only [C, S₂]
      rw [pappusChainCircle_dist_rot90_sq hu R₁ R₂ R₂ n, pappusChainCircle_def]
      dsimp only [D]
      field_simp [hDn]
      ring
    exact (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hr_le)).mp hsq
  have hext_succ : ∀ n : ℕ, (C (n + 1)).IsExtTangent (C n) := fun n ↦ by
    rw [Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, (hrad_pos (n + 1)).le, (hrad_pos n).le⟩
    have hDn : D n ≠ 0 := (hD_pos n).ne'
    have hDn1 : D (n + 1) ≠ 0 := (hD_pos (n + 1)).ne'
    have hsq : dist (C (n + 1)).center (C n).center ^ 2 =
        ((C (n + 1)).radius + (C n).radius) ^ 2 := by
      simp only [C, pappusChainCircle_def]
      have hdiff_vec :
          (V + ((2 * ((n + 1 : ℕ) : ℝ) * R₁ * R₂ * (R₂ - R₁)) / D (n + 1)) • u +
            ((R₁ * R₂ * (R₁ + R₂)) / D (n + 1)) • rot90 u) -
          (V + ((2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) / D n) • u +
            ((R₁ * R₂ * (R₁ + R₂)) / D n) • rot90 u) =
          ((2 * ((n + 1 : ℕ) : ℝ) * R₁ * R₂ * (R₂ - R₁)) / D (n + 1) -
            (2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) / D n) • u +
          ((R₁ * R₂ * (R₁ + R₂)) / D (n + 1) -
            (R₁ * R₂ * (R₁ + R₂)) / D n) • rot90 u := by
        module
      rw [dist_eq_norm, hdiff_vec, norm_sq_eq_inner_sq_add_inner_rot90_sq hu]
      rcases inner_add_smul_u_rot90 hu
          ((2 * ((n + 1 : ℕ) : ℝ) * R₁ * R₂ * (R₂ - R₁)) / D (n + 1) -
            (2 * (n : ℝ) * R₁ * R₂ * (R₂ - R₁)) / D n)
          ((R₁ * R₂ * (R₁ + R₂)) / D (n + 1) -
            (R₁ * R₂ * (R₁ + R₂)) / D n) with ⟨hx, hy⟩
      rw [hx, hy]
      dsimp only [D]
      push_cast
      field_simp [hDn, hDn1]
      ring
    exact (sq_eq_sq₀ dist_nonneg (by linarith [hrad_pos (n + 1), hrad_pos n])).mp hsq
  have hell : ∀ n : ℕ,
      (C n).center ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := fun n ↦
    pappusChain_center_mem_focalEllipseLocus_of_isTangent hu hR₁ hR₁₂ (hrad_pos n)
      (hext₁ n) (hint₂ n)
  exact ⟨hC0, hrad_pos, hext₁, hint₂, hext_succ, hell⟩

/-- For any sequence of circles `C : ℕ → Sphere (EuclideanSpace ℝ (Fin 2))` of positive radii
externally tangent to `Sphere.mk (V + R₁ • rot90 u) R₁` and internally tangent to
`Sphere.mk (V + R₂ • rot90 u) R₂`, every center `(C n).center` lies on
`focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂)`. -/
theorem pappusChain_sequence_centers_mem_focalEllipseLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (C : ℕ → Sphere (EuclideanSpace ℝ (Fin 2)))
    (hrad : ∀ n : ℕ, 0 < (C n).radius)
    (hext : ∀ n : ℕ, (C n).IsExtTangent (Sphere.mk (V + R₁ • rot90 u) R₁))
    (hint : ∀ n : ℕ, (C n).IsIntTangent (Sphere.mk (V + R₂ • rot90 u) R₂)) :
    ∀ n : ℕ,
      (C n).center ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := fun n ↦
  pappusChain_center_mem_focalEllipseLocus_of_isTangent hu hR₁ hR₁₂ (hrad n)
    (by simpa using hext n) (by simpa using hint n)

end PappusChain

end Papers.arxiv_2206_09499
