module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.Defs

/-!
# Radial Convexity and Perspective Subgradients

This module formalizes pointwise radial convexity, its equivalence with convexity of the radial
perspective map `μ ↦ μ Λ(s, z, μ⁻¹ • v)`, radial and perspective convex subdifferentials at `1`,
identification in the smooth case, and nonemptiness at radially interior points from Section 2.6
and Section 4.3 of Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non
autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».IsRadiallyConvexAtTime`,
  `Papers.«arxiv-2201.07222».isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime`,
  `Papers.«arxiv-2201.07222».radial_convex_iff_perspective_convex`,
  `Papers.«arxiv-2201.07222».isRadiallyConvexAtTime_iff_perspective_convex`:
  pointwise radial convexity in the velocity variable at time `s`, its almost-everywhere
  characterization of `IsRadiallyConvexVelOn`, and equivalence with convexity of the perspective
  function `0 < μ ↦ μ Λ(s, z, μ⁻¹ • v)`.
* `Papers.«arxiv-2201.07222».radialSubdiff`,
  `Papers.«arxiv-2201.07222».perspectiveSubdiff`,
  `Papers.«arxiv-2201.07222».mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff`,
  `Papers.«arxiv-2201.07222».eq_sub_of_mem_perspectiveSubdiff_of_hasFDerivAt`,
  `Papers.«arxiv-2201.07222».mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul`,
  `Papers.«arxiv-2201.07222».nonempty_radialSubdiff_of_lt_top`,
  `Papers.«arxiv-2201.07222».nonempty_perspectiveSubdiff_of_lt_top`,
  `Papers.«arxiv-2201.07222».exists_empty_radialSubdiff_on_dom_boundary`:
  finiteness-guarded radial and perspective subdifferentials at `1`, reciprocity `q = Λ - p`,
  identification with `Λ(s, z, v) - Df(v)(v)` in the Fréchet-differentiable case, the rescaled
  perspective inequality, nonemptiness at radially interior points of the effective domain, and a
  boundary counterexample where both subdifferentials are empty.

## Source correspondence

* Section 2.6 (Structure Assumptions `\eqref{tag:R}`, Remark 2.5 on radial and perspective
  subdifferentials `\eqref{tag:subinequality}`):
  `IsRadiallyConvexAtTime`, `isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime`,
  `radial_convex_iff_perspective_convex`, `isRadiallyConvexAtTime_iff_perspective_convex`,
  `radialSubdiff`, `perspectiveSubdiff`, `mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff`,
  `eq_sub_of_mem_perspectiveSubdiff_of_hasFDerivAt`, `nonempty_radialSubdiff_of_lt_top`,
  `nonempty_perspectiveSubdiff_of_lt_top`, `exists_empty_radialSubdiff_on_dom_boundary`.
* Section 4.3 (`\eqref{tag:subinequalitybis}`):
  `mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul`.

## Formalization notes

* Remark 2.5 (`Lavrentiev_1DIM_CONVEX2.tex:480–481`, `arXiv:2201.07222v1`) asserts nonemptiness of
  `∂_r Λ(s, z, r v)_{r=1}` for every `(s, z, v) ∈ Dom(Λ)` under `(A_c)`, whereas at radial
  boundary points where `(1 + δ) • v ∉ Dom(Λ)` for all `δ > 0` the subdifferential can be empty
  (`Papers.«arxiv-2201.07222».exists_empty_radialSubdiff_on_dom_boundary`). This explains why
  `nonempty_radialSubdiff_of_lt_top` and `nonempty_perspectiveSubdiff_of_lt_top` require the
  radial-interior condition `v = 0 ∨ ∃ δ > 0, Λ(s, z, (1 + δ) • v) < ⊤`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise Radial and Perspective Convexity -/

section RadialAndPerspectiveConvexity

/-- Pointwise radial convexity of `Λ(s, z, ·)` along open rays `(0, +∞) • v` at a fixed time
`s`. -/
def IsRadiallyConvexAtTime {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (s : ℝ) : Prop :=
  ∀ z v : EuclideanSpace ℝ (Fin n), ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ),
    ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
      Λ (s, z, (a * r₁ + b * r₂) • v) ≤
        ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v)

theorem isRadiallyConvexAtTime_def {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (s : ℝ) :
    IsRadiallyConvexAtTime Λ s =
      (∀ z v : EuclideanSpace ℝ (Fin n), ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ),
        ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
          Λ (s, z, (a * r₁ + b * r₂) • v) ≤
            ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v)) := by
  rfl

@[simp, grind =]
theorem isRadiallyConvexAtTime_iff {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {s : ℝ} :
    IsRadiallyConvexAtTime Λ s ↔
      ∀ z v : EuclideanSpace ℝ (Fin n), ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ),
        ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
          Λ (s, z, (a * r₁ + b * r₂) • v) ≤
            ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v) := by
  rfl

/-- Almost-everywhere radial convexity `IsRadiallyConvexVelOn t T Λ` is equivalent to
`IsRadiallyConvexAtTime Λ s` for a.e. `s ∈ [t, T]`. -/
theorem isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsRadiallyConvexVelOn t T Λ ↔
      ∀ᵐ s ∂volume.restrict (Icc t T), IsRadiallyConvexAtTime Λ s := by
  rw [isRadiallyConvexVelOn_iff]
  simp only [isRadiallyConvexAtTime_iff]

private lemma perspective_convex_of_ray_convex {g : ℝ → ℝ≥0∞}
    (hg : ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
      g (a * r₁ + b * r₂) ≤ ENNReal.ofReal a * g r₁ + ENNReal.ofReal b * g r₂) :
    ∀ μ₁ > (0 : ℝ), ∀ μ₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
      ENNReal.ofReal (a * μ₁ + b * μ₂) * g (a * μ₁ + b * μ₂)⁻¹ ≤
        ENNReal.ofReal a * (ENNReal.ofReal μ₁ * g μ₁⁻¹) +
          ENNReal.ofReal b * (ENNReal.ofReal μ₂ * g μ₂⁻¹) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a ha b hb hab
  set μ : ℝ := a * μ₁ + b * μ₂
  have hμ : 0 < μ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [μ, hb1] using hμ₂
    · linarith [mul_pos ha_pos hμ₁, mul_nonneg hb hμ₂.le]
  set α : ℝ := a * μ₁ / μ
  set β : ℝ := b * μ₂ / μ
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hμ₁.le) hμ.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hμ₂.le) hμ.le
  have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, div_self hμ.ne']
  have hcomb : α * μ₁⁻¹ + β * μ₂⁻¹ = μ⁻¹ := by
    dsimp [α, β]
    have h1 : a * μ₁ / μ * μ₁⁻¹ = a / μ := by field_simp [hμ.ne', hμ₁.ne']
    have h2 : b * μ₂ / μ * μ₂⁻¹ = b / μ := by field_simp [hμ.ne', hμ₂.ne']
    rw [h1, h2, ← add_div, hab, one_div]
  have hstep := hg μ₁⁻¹ (inv_pos.mpr hμ₁) μ₂⁻¹ (inv_pos.mpr hμ₂) α hα β hβ hαβ
  rw [hcomb] at hstep
  calc
    ENNReal.ofReal μ * g μ⁻¹
      ≤ ENNReal.ofReal μ * (ENNReal.ofReal α * g μ₁⁻¹ + ENNReal.ofReal β * g μ₂⁻¹) := by gcongr
    _ = (ENNReal.ofReal μ * ENNReal.ofReal α) * g μ₁⁻¹ +
          (ENNReal.ofReal μ * ENNReal.ofReal β) * g μ₂⁻¹ := by
        rw [mul_add, mul_assoc, mul_assoc]
    _ = ENNReal.ofReal a * (ENNReal.ofReal μ₁ * g μ₁⁻¹) +
          ENNReal.ofReal b * (ENNReal.ofReal μ₂ * g μ₂⁻¹) := by
        rw [← ENNReal.ofReal_mul hμ.le, mul_div_cancel₀ (a * μ₁) hμ.ne', ENNReal.ofReal_mul ha,
          mul_assoc, ← ENNReal.ofReal_mul hμ.le, mul_div_cancel₀ (b * μ₂) hμ.ne',
          ENNReal.ofReal_mul hb, mul_assoc]

/-- For fixed `(s, z, v)`, convexity of `0 < r ↦ Λ(s, z, r • v)` is equivalent to convexity of
the perspective function `0 < μ ↦ μ Λ(s, z, μ⁻¹ • v)`. -/
theorem radial_convex_iff_perspective_convex {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} :
    (∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
      Λ (s, z, (a * r₁ + b * r₂) • v) ≤
        ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v)) ↔
    (∀ μ₁ > (0 : ℝ), ∀ μ₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
      ENNReal.ofReal (a * μ₁ + b * μ₂) * Λ (s, z, (a * μ₁ + b * μ₂)⁻¹ • v) ≤
        ENNReal.ofReal a * (ENNReal.ofReal μ₁ * Λ (s, z, μ₁⁻¹ • v)) +
          ENNReal.ofReal b * (ENNReal.ofReal μ₂ * Λ (s, z, μ₂⁻¹ • v))) := by
  constructor
  · exact perspective_convex_of_ray_convex (g := fun r ↦ Λ (s, z, r • v))
  · intro hpersp r₁ hr₁ r₂ hr₂ a ha b hb hab
    have hinv :=
      perspective_convex_of_ray_convex
        (g := fun μ ↦ ENNReal.ofReal μ * Λ (s, z, μ⁻¹ • v)) hpersp r₁ hr₁ r₂ hr₂ a ha b hb hab
    have hr : 0 < a * r₁ + b * r₂ := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hr₂
      · linarith [mul_pos ha_pos hr₁, mul_nonneg hb hr₂.le]
    have hcancel : ∀ r : ℝ, 0 < r →
        ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * Λ (s, z, (r⁻¹)⁻¹ • v)) = Λ (s, z, r • v) := by
      intro r hr_pos
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr_pos.le, mul_inv_cancel₀ hr_pos.ne',
        ENNReal.ofReal_one, one_mul, inv_inv]
    rwa [hcancel (a * r₁ + b * r₂) hr, hcancel r₁ hr₁, hcancel r₂ hr₂] at hinv

/-- Pointwise radial convexity `IsRadiallyConvexAtTime Λ s` is equivalent to convexity of the
perspective map `0 < μ ↦ μ Λ(s, z, μ⁻¹ • v)` for all `z, v ∈ ℝⁿ`. -/
theorem isRadiallyConvexAtTime_iff_perspective_convex {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {s : ℝ} :
    IsRadiallyConvexAtTime Λ s ↔
      ∀ z v : EuclideanSpace ℝ (Fin n),
        ∀ μ₁ > (0 : ℝ), ∀ μ₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
          ENNReal.ofReal (a * μ₁ + b * μ₂) * Λ (s, z, (a * μ₁ + b * μ₂)⁻¹ • v) ≤
            ENNReal.ofReal a * (ENNReal.ofReal μ₁ * Λ (s, z, μ₁⁻¹ • v)) +
              ENNReal.ofReal b * (ENNReal.ofReal μ₂ * Λ (s, z, μ₂⁻¹ • v)) := by
  rw [isRadiallyConvexAtTime_iff]
  exact forall₂_congr fun _ _ ↦ radial_convex_iff_perspective_convex

/-- Direct radial-convexity comparison at low speed `0 < μ < 1`: if `0 < δ`, `(1 + δ) * μ⁻¹ • v`
satisfies `(Λ (s, z, (1 + δ) • (μ⁻¹ • v))).toReal ≤ M`, `Λ (s, z, v) < ⊤`, and `Λ` is radially
convex at time `s`, then
`μ * (Λ (s, z, μ⁻¹ • v)).toReal ≤ (Λ (s, z, v)).toReal + (M / δ) * (1 - μ)`. -/
theorem mul_toReal_inv_smul_le_of_radiallyConvex {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s μ δ M : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    (hconv : IsRadiallyConvexAtTime Λ s)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ : 0 < δ)
    (hv_fin : Λ (s, z, v) < ⊤)
    (hw_fin : Λ (s, z, (1 + δ) • (μ⁻¹ • v)) < ⊤)
    (hw_le : (Λ (s, z, (1 + δ) • (μ⁻¹ • v))).toReal ≤ M) :
    μ * (Λ (s, z, μ⁻¹ • v)).toReal ≤ (Λ (s, z, v)).toReal + (M / δ) * (1 - μ) := by
  set D : ℝ := 1 + δ - μ
  have hD_gt_δ : δ < D := by dsimp [D]; linarith
  have hD_pos : 0 < D := hδ.trans hD_gt_δ
  set a : ℝ := δ / D
  set b : ℝ := (1 - μ) / D
  have ha : 0 ≤ a := div_nonneg hδ.le hD_pos.le
  have hb : 0 ≤ b := div_nonneg (sub_pos.mpr hμ₁).le hD_pos.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, show δ + (1 - μ) = D by dsimp [D]; ring, div_self hD_pos.ne']
  have hcomb : a * 1 + b * ((1 + δ) * μ⁻¹) = μ⁻¹ := by
    dsimp [a, b]
    have hnum : (δ + (1 - μ) * ((1 + δ) * μ⁻¹)) = D * μ⁻¹ := by
      dsimp [D]; field_simp [hμ₀.ne']; ring
    rw [mul_one, div_mul_eq_mul_div, ← add_div, hnum, mul_div_cancel_left₀ _ hD_pos.ne']
  have hle_enn := isRadiallyConvexAtTime_iff.mp hconv z v 1 zero_lt_one ((1 + δ) * μ⁻¹)
    (mul_pos (by linarith) (inv_pos.mpr hμ₀)) a ha b hb hab
  rw [hcomb, one_smul, ← smul_smul] at hle_enn
  have ht₁ : ENNReal.ofReal a * Λ (s, z, v) < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin
  have ht₂ : ENNReal.ofReal b * Λ (s, z, (1 + δ) • (μ⁻¹ • v)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_fin
  have hrhs_ne :
      ENNReal.ofReal a * Λ (s, z, v) + ENNReal.ofReal b * Λ (s, z, (1 + δ) • (μ⁻¹ • v)) ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ht₁, ht₂⟩).ne
  have hreal := ENNReal.toReal_mono hrhs_ne hle_enn
  rw [ENNReal.toReal_add ht₁.ne ht₂.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hreal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg.trans hw_le
  have hμa_le : μ * a ≤ 1 := by
    dsimp [a]
    rw [mul_div_assoc', div_le_one hD_pos]
    nlinarith
  have hμb_le : μ * b ≤ (1 - μ) / δ := by
    dsimp [b]
    calc
      μ * ((1 - μ) / D) ≤ 1 * ((1 - μ) / D) :=
        mul_le_mul_of_nonneg_right hμ₁.le (div_nonneg (sub_pos.mpr hμ₁).le hD_pos.le)
      _ = (1 - μ) / D := one_mul _
      _ ≤ (1 - μ) / δ := div_le_div_of_nonneg_left (sub_pos.mpr hμ₁).le hδ hD_gt_δ.le
  calc
    μ * (Λ (s, z, μ⁻¹ • v)).toReal
      ≤ μ * (a * (Λ (s, z, v)).toReal + b * (Λ (s, z, (1 + δ) • (μ⁻¹ • v))).toReal) :=
        mul_le_mul_of_nonneg_left hreal hμ₀.le
    _ = (μ * a) * (Λ (s, z, v)).toReal +
          (μ * b) * (Λ (s, z, (1 + δ) • (μ⁻¹ • v))).toReal := by ring
    _ ≤ 1 * (Λ (s, z, v)).toReal + ((1 - μ) / δ) * M := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right hμa_le ENNReal.toReal_nonneg) ?_
        exact mul_le_mul hμb_le hw_le ENNReal.toReal_nonneg
          (div_nonneg (sub_pos.mpr hμ₁).le hδ.le)
    _ = (Λ (s, z, v)).toReal + (M / δ) * (1 - μ) := by ring

end RadialAndPerspectiveConvexity

/-! ### 2. Radial and Perspective Subgradients at `1` -/

section Subgradients

/-- Convex subdifferential `∂_r [Λ(s, z, r • v)]_{r = 1}` of the radial function
`0 < r ↦ Λ(s, z, r • v)` at `r = 1`, guarded by finiteness of `Λ(s, z, v)`. -/
def radialSubdiff {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : ℝ) (z v : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {q : ℝ | Λ (s, z, v) < ⊤ ∧
    ∀ r : ℝ, 0 < r → Λ (s, z, r • v) < ⊤ →
      (Λ (s, z, v)).toReal + q * (r - 1) ≤ (Λ (s, z, r • v)).toReal}

theorem radialSubdiff_def {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : ℝ) (z v : EuclideanSpace ℝ (Fin n)) :
    radialSubdiff Λ s z v =
      {q : ℝ | Λ (s, z, v) < ⊤ ∧
        ∀ r : ℝ, 0 < r → Λ (s, z, r • v) < ⊤ →
          (Λ (s, z, v)).toReal + q * (r - 1) ≤ (Λ (s, z, r • v)).toReal} := by
  rfl

@[simp, grind =]
theorem mem_radialSubdiff_iff {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {q : ℝ} :
    q ∈ radialSubdiff Λ s z v ↔
      Λ (s, z, v) < ⊤ ∧
        ∀ r : ℝ, 0 < r → Λ (s, z, r • v) < ⊤ →
          (Λ (s, z, v)).toReal + q * (r - 1) ≤ (Λ (s, z, r • v)).toReal := by
  rfl

/-- Extended-real characterization of `radialSubdiff Λ s z v` over all `r > 0`. -/
theorem mem_radialSubdiff_iff_ofReal_le {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {q : ℝ} :
    q ∈ radialSubdiff Λ s z v ↔
      Λ (s, z, v) < ⊤ ∧
        ∀ r : ℝ, 0 < r →
          ENNReal.ofReal ((Λ (s, z, v)).toReal + q * (r - 1)) ≤ Λ (s, z, r • v) := by
  rw [mem_radialSubdiff_iff]
  refine and_congr_right fun _ ↦ ⟨fun h r hr ↦ ?_, fun h r hr hfin ↦ ?_⟩
  · rcases eq_top_or_lt_top (Λ (s, z, r • v)) with htop | hlt
    · rw [htop]; exact le_top
    · exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mpr (h r hr hlt)
  · exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (h r hr)

/-- Convex subdifferential `∂_μ [μ Λ(s, z, μ⁻¹ • v)]_{μ = 1}` of the perspective function
`0 < μ ↦ μ Λ(s, z, μ⁻¹ • v)` at `μ = 1`, guarded by finiteness of `Λ(s, z, v)`. -/
def perspectiveSubdiff {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : ℝ) (z v : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {p : ℝ | Λ (s, z, v) < ⊤ ∧
    ∀ μ : ℝ, 0 < μ → Λ (s, z, μ⁻¹ • v) < ⊤ →
      (Λ (s, z, v)).toReal + p * (μ - 1) ≤ μ * (Λ (s, z, μ⁻¹ • v)).toReal}

theorem perspectiveSubdiff_def {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : ℝ) (z v : EuclideanSpace ℝ (Fin n)) :
    perspectiveSubdiff Λ s z v =
      {p : ℝ | Λ (s, z, v) < ⊤ ∧
        ∀ μ : ℝ, 0 < μ → Λ (s, z, μ⁻¹ • v) < ⊤ →
          (Λ (s, z, v)).toReal + p * (μ - 1) ≤ μ * (Λ (s, z, μ⁻¹ • v)).toReal} := by
  rfl

@[simp, grind =]
theorem mem_perspectiveSubdiff_iff {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {p : ℝ} :
    p ∈ perspectiveSubdiff Λ s z v ↔
      Λ (s, z, v) < ⊤ ∧
        ∀ μ : ℝ, 0 < μ → Λ (s, z, μ⁻¹ • v) < ⊤ →
          (Λ (s, z, v)).toReal + p * (μ - 1) ≤ μ * (Λ (s, z, μ⁻¹ • v)).toReal := by
  rfl

/-- Extended-real characterization of `perspectiveSubdiff Λ s z v` over all `μ > 0`. -/
theorem mem_perspectiveSubdiff_iff_ofReal_le {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {p : ℝ} :
    p ∈ perspectiveSubdiff Λ s z v ↔
      Λ (s, z, v) < ⊤ ∧
        ∀ μ : ℝ, 0 < μ →
          ENNReal.ofReal ((Λ (s, z, v)).toReal + p * (μ - 1)) ≤
            ENNReal.ofReal μ * Λ (s, z, μ⁻¹ • v) := by
  rw [mem_perspectiveSubdiff_iff]
  refine and_congr_right fun _ ↦ ⟨fun h μ hμ ↦ ?_, fun h μ hμ hfin ↦ ?_⟩
  · rcases eq_top_or_lt_top (Λ (s, z, μ⁻¹ • v)) with htop | hlt
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hμ).ne']
      exact le_top
    · have hprod_ne : ENNReal.ofReal μ * Λ (s, z, μ⁻¹ • v) ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt).ne
      rw [ENNReal.ofReal_le_iff_le_toReal hprod_ne, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hμ.le]
      exact h μ hμ hlt
  · have hprod_ne : ENNReal.ofReal μ * Λ (s, z, μ⁻¹ • v) ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne
    have hle := (ENNReal.ofReal_le_iff_le_toReal hprod_ne).mp (h μ hμ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ.le] at hle

/-- Reciprocity between perspective and radial subgradients at `1`: `p` belongs to
`perspectiveSubdiff Λ s z v` if and only if `(Λ (s, z, v)).toReal - p` belongs to
`radialSubdiff Λ s z v`. -/
theorem mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {p : ℝ} :
    p ∈ perspectiveSubdiff Λ s z v ↔
      (Λ (s, z, v)).toReal - p ∈ radialSubdiff Λ s z v := by
  rw [mem_perspectiveSubdiff_iff, mem_radialSubdiff_iff]
  refine and_congr_right fun _ ↦ ⟨fun hp r hr hfin ↦ ?_, fun hq μ hμ hfin ↦ ?_⟩
  · have hμ := hp r⁻¹ (inv_pos.mpr hr) (by simpa [inv_inv] using hfin)
    rw [inv_inv] at hμ
    have hmul := mul_le_mul_of_nonneg_left hμ hr.le
    have hlhs : r * ((Λ (s, z, v)).toReal + p * (r⁻¹ - 1)) =
        (Λ (s, z, v)).toReal + ((Λ (s, z, v)).toReal - p) * (r - 1) := by
      field_simp [hr.ne']; ring
    have hrhs : r * (r⁻¹ * (Λ (s, z, r • v)).toReal) = (Λ (s, z, r • v)).toReal := by
      field_simp [hr.ne']
    rwa [hlhs, hrhs] at hmul
  · have hr := hq μ⁻¹ (inv_pos.mpr hμ) hfin
    have hmul := mul_le_mul_of_nonneg_left hr hμ.le
    have hlhs : μ * ((Λ (s, z, v)).toReal + ((Λ (s, z, v)).toReal - p) * (μ⁻¹ - 1)) =
        (Λ (s, z, v)).toReal + p * (μ - 1) := by
      field_simp [hμ.ne']; ring
    rwa [hlhs] at hmul

/-- Dual reciprocity: `q ∈ radialSubdiff Λ s z v` if and only if
`(Λ (s, z, v)).toReal - q ∈ perspectiveSubdiff Λ s z v`. -/
theorem mem_radialSubdiff_iff_sub_mem_perspectiveSubdiff {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {q : ℝ} :
    q ∈ radialSubdiff Λ s z v ↔
      (Λ (s, z, v)).toReal - q ∈ perspectiveSubdiff Λ s z v := by
  rw [mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff, sub_sub_cancel]

/-- When `w ↦ (Λ(s, z, w)).toReal` is Fréchet-differentiable at `v` with derivative `f'` and `Λ`
is finite in a neighborhood of `v`, every perspective subgradient `p ∈ perspectiveSubdiff Λ s z v`
equals `(Λ(s, z, v)).toReal - f' v`. -/
theorem eq_sub_of_mem_perspectiveSubdiff_of_hasFDerivAt {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {p : ℝ}
    (hf : HasFDerivAt (fun w ↦ (Λ (s, z, w)).toReal) f' v)
    (hfin : ∀ᶠ w in 𝓝 v, Λ (s, z, w) < ⊤)
    (hp : p ∈ perspectiveSubdiff Λ s z v) :
    p = (Λ (s, z, v)).toReal - f' v := by
  have hq : (Λ (s, z, v)).toReal - p ∈ radialSubdiff Λ s z v :=
    mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff.mp hp
  set q := (Λ (s, z, v)).toReal - p
  have hray_cont : Continuous (fun r : ℝ ↦ r • v) := continuous_id.smul continuous_const
  have hfin_r : ∀ᶠ r : ℝ in 𝓝 1, Λ (s, z, r • v) < ⊤ := by
    have hnhds := (hray_cont.continuousAt (x := (1 : ℝ))).tendsto
    rw [one_smul] at hnhds
    exact hnhds.eventually hfin
  have hsmul : HasDerivAt (fun r : ℝ ↦ r • v) v 1 := by
    simpa [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hf1 : HasFDerivAt (fun w ↦ (Λ (s, z, w)).toReal) f' ((1 : ℝ) • v) := by
    simpa [one_smul] using hf
  have hslope := (hf1.comp_hasDerivAt (1 : ℝ) hsmul).tendsto_slope_zero
  have hpos_seq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hneg_seq : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using hpos_seq.neg
  have hpos_nhds : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpos_seq
      (Filter.Eventually.of_forall fun k : ℕ ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)).ne')
  have hneg_nhds : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 2))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg_seq
      (Filter.Eventually.of_forall fun k : ℕ ↦
        neg_ne_zero.mpr (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)).ne')
  have h_upper : q ≤ f' v := by
    refine ge_of_tendsto (hslope.comp hpos_nhds) ?_
    have ht : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hpos_seq
    filter_upwards [ht.eventually hfin_r] with k hk
    have ht_pos : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
    have hsub := (mem_radialSubdiff_iff.mp hq).2 _ (by linarith) hk
    simp only [Function.comp, smul_eq_mul, one_smul, inv_mul_eq_div]
    rw [le_div_iff₀ ht_pos]
    linarith
  have h_lower : f' v ≤ q := by
    refine le_of_tendsto (hslope.comp hneg_nhds) ?_
    have ht : Tendsto (fun k : ℕ ↦ 1 + -((1 : ℝ) / ((k : ℝ) + 2))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hneg_seq
    filter_upwards [ht.eventually hfin_r] with k hk
    set d : ℝ := (1 : ℝ) / ((k : ℝ) + 2)
    have hd_pos : 0 < d := by positivity
    have hd_lt : d < 1 := by dsimp [d]; rw [div_lt_one (by positivity)]; linarith
    have hsub := (mem_radialSubdiff_iff.mp hq).2 _ (by linarith) hk
    simp only [Function.comp, smul_eq_mul, one_smul, inv_mul_eq_div]
    rw [div_le_iff_of_neg (neg_lt_zero.mpr hd_pos)]
    linarith
  have hq_eq : q = f' v := le_antisymm h_upper h_lower
  dsimp [q] at hq_eq
  linarith

/-- Rescaled perspective subgradient inequality: if `0 < μ`, `Λ(s, z, v) < ⊤`, and
`p ∈ perspectiveSubdiff Λ s z (μ⁻¹ • v)`, then
`μ * (Λ(s, z, μ⁻¹ • v)).toReal ≤ (Λ(s, z, v)).toReal + p * (μ - 1)`. -/
theorem mul_toReal_inv_smul_le_of_mem_perspectiveSubdiff_inv_smul {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s μ : ℝ} {z v : EuclideanSpace ℝ (Fin n)} {p : ℝ}
    (hμ : 0 < μ) (hv : Λ (s, z, v) < ⊤)
    (hp : p ∈ perspectiveSubdiff Λ s z (μ⁻¹ • v)) :
    μ * (Λ (s, z, μ⁻¹ • v)).toReal ≤ (Λ (s, z, v)).toReal + p * (μ - 1) := by
  rw [mem_perspectiveSubdiff_iff] at hp
  have hsmul : (μ⁻¹)⁻¹ • (μ⁻¹ • v) = v := by
    rw [inv_inv, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hv' : Λ (s, z, (μ⁻¹)⁻¹ • (μ⁻¹ • v)) < ⊤ := by rwa [hsmul]
  have hstep := hp.2 μ⁻¹ (inv_pos.mpr hμ) hv'
  rw [hsmul] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hμ.le
  have hlhs : μ * ((Λ (s, z, μ⁻¹ • v)).toReal + p * (μ⁻¹ - 1)) =
      μ * (Λ (s, z, μ⁻¹ • v)).toReal + p * (1 - μ) := by
    field_simp [hμ.ne']
  have hrhs : μ * (μ⁻¹ * (Λ (s, z, v)).toReal) = (Λ (s, z, v)).toReal := by
    field_simp [hμ.ne']
  rw [hlhs, hrhs] at hmul
  linarith

private lemma slope_left_le_slope_right_of_radiallyConvex {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {s r₁ r₂ : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    (hconv : IsRadiallyConvexAtTime Λ s)
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < 1) (hr₂_gt : 1 < r₂)
    (hfin₁ : Λ (s, z, r₁ • v) < ⊤) (hfin₂ : Λ (s, z, r₂ • v) < ⊤) :
    ((Λ (s, z, v)).toReal - (Λ (s, z, r₁ • v)).toReal) / (1 - r₁) ≤
      ((Λ (s, z, r₂ • v)).toReal - (Λ (s, z, v)).toReal) / (r₂ - 1) := by
  have hdiff : 0 < r₂ - r₁ := by linarith
  set a : ℝ := (r₂ - 1) / (r₂ - r₁)
  set b : ℝ := (1 - r₁) / (r₂ - r₁)
  have ha : 0 ≤ a := div_nonneg (by linarith) hdiff.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hdiff.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, show (r₂ - 1) + (1 - r₁) = r₂ - r₁ by ring, div_self hdiff.ne']
  have hcomb : a * r₁ + b * r₂ = 1 := by
    dsimp [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      show (r₂ - 1) * r₁ + (1 - r₁) * r₂ = r₂ - r₁ by ring, div_self hdiff.ne']
  have hle_enn :=
    isRadiallyConvexAtTime_iff.mp hconv z v r₁ hr₁_pos r₂ (by linarith) a ha b hb hab
  rw [hcomb, one_smul] at hle_enn
  have ht₁ : ENNReal.ofReal a * Λ (s, z, r₁ • v) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₁
  have ht₂ : ENNReal.ofReal b * Λ (s, z, r₂ • v) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂
  have hrhs_ne : ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v) ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ht₁, ht₂⟩).ne
  have hreal := ENNReal.toReal_mono hrhs_ne hle_enn
  rw [ENNReal.toReal_add ht₁.ne ht₂.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal hdiff.le
  have hrhs_simp :
      (r₂ - r₁) * (a * (Λ (s, z, r₁ • v)).toReal + b * (Λ (s, z, r₂ • v)).toReal) =
        (r₂ - 1) * (Λ (s, z, r₁ • v)).toReal + (1 - r₁) * (Λ (s, z, r₂ • v)).toReal := by
    dsimp [a, b]; field_simp [hdiff.ne']
  rw [hrhs_simp] at hmul
  rw [div_le_div_iff₀ (by linarith : 0 < 1 - r₁) (by linarith : 0 < r₂ - 1)]
  linarith

/-- Nonemptiness of `radialSubdiff Λ s z v` under star-shaped velocity domain and radial convexity
whenever `v = 0` or `(1 + δ) • v` remains in the finiteness domain for some `δ > 0`. -/
theorem nonempty_radialSubdiff_of_lt_top {t T s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {z v : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ Icc t T) (hstar : HasStarShapedVelDom t T Λ)
    (hconv : IsRadiallyConvexAtTime Λ s) (hv : Λ (s, z, v) < ⊤)
    (hint : v = 0 ∨ ∃ δ : ℝ, 0 < δ ∧ Λ (s, z, (1 + δ) • v) < ⊤) :
    (radialSubdiff Λ s z v).Nonempty := by
  rcases hint with rfl | ⟨δ, hδ, hvδ⟩
  · exact ⟨0, mem_radialSubdiff_iff.mpr ⟨hv, fun _ _ _ ↦ by simp⟩⟩
  · set S : Set ℝ :=
      (fun r₁ : ℝ ↦ ((Λ (s, z, v)).toReal - (Λ (s, z, r₁ • v)).toReal) / (1 - r₁)) '' Ioo 0 1
    have hS_ne : S.Nonempty := ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩
    have hfin_Ioo : ∀ r₁ ∈ Ioo (0 : ℝ) 1, Λ (s, z, r₁ • v) < ⊤ := by
      intro r₁ hr₁
      have h1δ : 0 < 1 + δ := by linarith
      have hsmul : r₁ • v = (r₁ / (1 + δ)) • ((1 + δ) • v) := by
        rw [smul_smul, div_mul_cancel₀ _ h1δ.ne']
      rw [hsmul]
      exact hasStarShapedVelDom_iff.mp hstar s hs z ((1 + δ) • v) (r₁ / (1 + δ)) hvδ
        (div_pos hr₁.1 h1δ) ((div_le_one h1δ).mpr (by linarith [hr₁.2]))
    have hS_bdd : BddAbove S := by
      refine ⟨((Λ (s, z, (1 + δ) • v)).toReal - (Λ (s, z, v)).toReal) / δ, ?_⟩
      rintro y ⟨r₁, hr₁, rfl⟩
      simpa [add_sub_cancel_left] using slope_left_le_slope_right_of_radiallyConvex hconv
        hr₁.1 hr₁.2 (by linarith : 1 < 1 + δ) (hfin_Ioo r₁ hr₁) hvδ
    refine ⟨sSup S, mem_radialSubdiff_iff.mpr ⟨hv, fun r hr hfin_r ↦ ?_⟩⟩
    rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
    · have hle_sup := le_csSup hS_bdd ⟨r, ⟨hr, hr_lt⟩, rfl⟩
      rw [div_le_iff₀ (by linarith : 0 < 1 - r)] at hle_sup
      linarith
    · simp
    · have hsup_le : sSup S ≤ ((Λ (s, z, r • v)).toReal - (Λ (s, z, v)).toReal) / (r - 1) := by
        refine csSup_le hS_ne ?_
        rintro y ⟨r₁, hr₁, rfl⟩
        exact slope_left_le_slope_right_of_radiallyConvex hconv hr₁.1 hr₁.2 hr_gt
          (hfin_Ioo r₁ hr₁) hfin_r
      rw [le_div_iff₀ (by linarith : 0 < r - 1)] at hsup_le
      linarith

/-- Nonemptiness of `perspectiveSubdiff Λ s z v` under star-shaped velocity domain and radial
convexity whenever `v = 0` or `(1 + δ) • v` remains in the finiteness domain for some `δ > 0`. -/
theorem nonempty_perspectiveSubdiff_of_lt_top {t T s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {z v : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ Icc t T) (hstar : HasStarShapedVelDom t T Λ)
    (hconv : IsRadiallyConvexAtTime Λ s) (hv : Λ (s, z, v) < ⊤)
    (hint : v = 0 ∨ ∃ δ : ℝ, 0 < δ ∧ Λ (s, z, (1 + δ) • v) < ⊤) :
    (perspectiveSubdiff Λ s z v).Nonempty := by
  obtain ⟨q, hq⟩ := nonempty_radialSubdiff_of_lt_top hs hstar hconv hv hint
  exact ⟨(Λ (s, z, v)).toReal - q, mem_radialSubdiff_iff_sub_mem_perspectiveSubdiff.mp hq⟩

/-- Counterexample showing that Remark 2.5 (`Lavrentiev_1DIM_CONVEX2.tex:480–481`) fails without
the radial-interior hypothesis: there exist an autonomous factored Lagrangian `(Λ, Ψ)` satisfying
`IsFactoredLagrangianOn`, `HasConditionSOn`, and `HasStructurePropsOn` on `[0, 1]` and a boundary
point `(s, z, v) ∈ effectiveDom 0 1 Λ` at which both `radialSubdiff Λ s z v` and
`perspectiveSubdiff Λ s z v` are empty. -/
theorem exists_empty_radialSubdiff_on_dom_boundary :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (s : ℝ) (z v : EuclideanSpace ℝ (Fin 1)),
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      s ∈ Icc (0 : ℝ) 1 ∧
      (s, z, v) ∈ effectiveDom 0 1 Λ ∧
      radialSubdiff Λ s z v = ∅ ∧
      perspectiveSubdiff Λ s z v = ∅ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ if x ≤ 1 then ENNReal.ofReal (1 - Real.sqrt (1 - x)) else ⊤
  let Λ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun p ↦ f (p.2 0)
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun ω ↦ Λ₀ (ω.2.1, ω.2.2)
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hv0 : v 0 = 1 := by simp [v]
  have hf_meas : Measurable f := by
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    exact ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.sub (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub measurable_id)))
  have hcoord_cont : Continuous (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ)
  have hΛ_meas : Measurable Λ :=
    hf_meas.comp
      (hcoord_cont.measurable.comp (continuous_snd.measurable.comp continuous_snd.measurable))
  have hfact : IsFactoredLagrangianOn 0 1 Λ Ψ := by
    rw [isFactoredLagrangianOn_iff]
    exact ⟨hΛ_meas, measurable_const, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  have hcondS : HasConditionSOn 1 0 1 Λ :=
    hasConditionSOn_of_autonomous (Λ₀ := Λ₀) fun _ _ _ ↦ rfl
  have hstar : HasStarShapedVelDom 0 1 Λ := by
    rw [hasStarShapedVelDom_iff]
    intro _ _ _ w r hw hr0 hr1
    change f (w 0) < ⊤ at hw
    have hw_le : w 0 ≤ 1 := by
      by_contra hgt
      simp [f, hgt] at hw
    have hrw_le : r * w 0 ≤ 1 := by
      rcases le_total (w 0) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos hr0.le hneg).trans zero_le_one
      · exact (mul_le_of_le_one_left hpos hr1).trans hw_le
    change f ((r • w) 0) < ⊤
    rw [PiLp.smul_apply, smul_eq_mul]
    simp [f, hrw_le]
  have hconv_real : ∀ x₁ x₂ a b : ℝ, x₁ ≤ 1 → x₂ ≤ 1 → 0 ≤ a → 0 ≤ b → a + b = 1 →
      1 - Real.sqrt (1 - (a * x₁ + b * x₂)) ≤
        a * (1 - Real.sqrt (1 - x₁)) + b * (1 - Real.sqrt (1 - x₂)) := by
    intro x₁ x₂ a b hx₁ hx₂ ha hb hab
    set u₁ : ℝ := 1 - x₁
    set u₂ : ℝ := 1 - x₂
    have hu₁ : 0 ≤ u₁ := sub_nonneg.mpr hx₁
    have hu₂ : 0 ≤ u₂ := sub_nonneg.mpr hx₂
    have hcomb : 1 - (a * x₁ + b * x₂) = a * u₁ + b * u₂ := by
      dsimp [u₁, u₂]
      calc
        1 - (a * x₁ + b * x₂) = (a + b) - (a * x₁ + b * x₂) := by rw [hab]
        _ = a * (1 - x₁) + b * (1 - x₂) := by ring
    have hsq : (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2 ≤ a * u₁ + b * u₂ := by
      have hdiff :
          a * u₁ + b * u₂ - (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2 =
            a * b * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 := by
        have h1 : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt hu₁
        have h2 : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu₂
        calc
          a * u₁ + b * u₂ - (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2
            = a * (a + b) * Real.sqrt u₁ ^ 2 + b * (a + b) * Real.sqrt u₂ ^ 2 -
                (a * Real.sqrt u₁ + b * Real.sqrt u₂) ^ 2 := by rw [hab, h1, h2]; ring
          _ = a * b * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hsqrt_le : a * Real.sqrt u₁ + b * Real.sqrt u₂ ≤ Real.sqrt (a * u₁ + b * u₂) :=
      Real.le_sqrt_of_sq_le hsq
    rw [hcomb]
    calc
      1 - Real.sqrt (a * u₁ + b * u₂)
        ≤ 1 - (a * Real.sqrt u₁ + b * Real.sqrt u₂) := sub_le_sub_left hsqrt_le 1
      _ = (a + b) - (a * Real.sqrt u₁ + b * Real.sqrt u₂) := by rw [hab]
      _ = a * (1 - Real.sqrt u₁) + b * (1 - Real.sqrt u₂) := by ring
  have hconv : IsRadiallyConvexVelOn 0 1 Λ := by
    rw [isRadiallyConvexVelOn_iff]
    refine Filter.Eventually.of_forall fun _ _ w r₁ _ r₂ _ a ha b hb hab ↦ ?_
    change f (((a * r₁ + b * r₂) • w) 0) ≤
      ENNReal.ofReal a * f ((r₁ • w) 0) + ENNReal.ofReal b * f ((r₂ • w) 0)
    simp only [PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp
      · by_cases h₁ : r₁ * w 0 ≤ 1
        · by_cases h₂ : r₂ * w 0 ≤ 1
          · have hcomb_le : (a * r₁ + b * r₂) * w 0 ≤ 1 := by
              calc
                (a * r₁ + b * r₂) * w 0 = a * (r₁ * w 0) + b * (r₂ * w 0) := by ring
                _ ≤ a * 1 + b * 1 :=
                    add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
                      (mul_le_mul_of_nonneg_left h₂ hb)
                _ = 1 := by linarith
            simp only [f, h₁, h₂, hcomb_le, ↓reduceIte]
            calc
              ENNReal.ofReal (1 - Real.sqrt (1 - (a * r₁ + b * r₂) * w 0))
                = ENNReal.ofReal (1 - Real.sqrt (1 - (a * (r₁ * w 0) + b * (r₂ * w 0)))) := by
                    ring_nf
              _ ≤ ENNReal.ofReal
                    (a * (1 - Real.sqrt (1 - r₁ * w 0)) + b * (1 - Real.sqrt (1 - r₂ * w 0))) :=
                    ENNReal.ofReal_le_ofReal (hconv_real (r₁ * w 0) (r₂ * w 0) a b h₁ h₂ ha hb hab)
              _ ≤ ENNReal.ofReal (a * (1 - Real.sqrt (1 - r₁ * w 0))) +
                    ENNReal.ofReal (b * (1 - Real.sqrt (1 - r₂ * w 0))) := ENNReal.ofReal_add_le
              _ = ENNReal.ofReal a * ENNReal.ofReal (1 - Real.sqrt (1 - r₁ * w 0)) +
                    ENNReal.ofReal b * ENNReal.ofReal (1 - Real.sqrt (1 - r₂ * w 0)) := by
                    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
          · simp [f, h₂, (ENNReal.ofReal_pos.mpr hb_pos).ne']
        · simp [f, h₁, (ENNReal.ofReal_pos.mpr ha_pos).ne']
  have hv_val : Λ (0, 0, v) = 1 := by
    change f (v 0) = 1
    simp [f, hv0]
  have hv_dom : (0, (0 : EuclideanSpace ℝ (Fin 1)), v) ∈ effectiveDom 0 1 Λ := by
    refine mem_effectiveDom_iff.mpr ⟨by norm_num, ?_⟩
    rw [hv_val]
    exact ENNReal.one_lt_top
  have hrad_empty : radialSubdiff Λ 0 0 v = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    set m : ℝ := max q 0 + 2
    have hm_ge : 2 ≤ m := by dsimp [m]; linarith [le_max_right q 0]
    have hm_pos : 0 < m := by linarith
    have hq_lt_m : q < m := by dsimp [m]; linarith [le_max_left q 0]
    set r : ℝ := 1 - 1 / m ^ 2
    have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
    have hr_pos : 0 < r := by
      dsimp [r]
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    have hr_le : r ≤ 1 := by
      dsimp [r]
      exact sub_le_self 1 (by positivity)
    have hr_smul0 : (r • v) 0 = r := by simp [hv0]
    have hr_fin : Λ (0, 0, r • v) < ⊤ := by
      change f ((r • v) 0) < ⊤
      simp [f, hr_smul0, hr_le]
    have hsub := (mem_radialSubdiff_iff.mp hq).2 r hr_pos hr_fin
    have hval_r : (Λ (0, 0, r • v)).toReal = 1 - 1 / m := by
      change (f ((r • v) 0)).toReal = 1 - 1 / m
      simp only [f, hr_smul0, hr_le, ↓reduceIte]
      have h1r : 1 - r = (1 / m) ^ 2 := by dsimp [r]; ring
      have hsqrt : Real.sqrt (1 - r) = 1 / m := by
        rw [h1r, Real.sqrt_sq (by positivity)]
      have hnonneg : 0 ≤ 1 - 1 / m := by
        rw [sub_nonneg, div_le_one hm_pos]
        linarith
      rw [hsqrt, ENNReal.toReal_ofReal hnonneg]
    rw [hv_val, ENNReal.toReal_one, hval_r] at hsub
    have hr_sub : r - 1 = -(1 / m ^ 2) := by dsimp [r]; ring
    rw [hr_sub] at hsub
    have hmul : (1 + q * -(1 / m ^ 2)) * m ^ 2 ≤ (1 - 1 / m) * m ^ 2 :=
      mul_le_mul_of_nonneg_right hsub (sq_nonneg m)
    have hlhs : (1 + q * -(1 / m ^ 2)) * m ^ 2 = m ^ 2 - q := by
      field_simp [hm_pos.ne']
      ring
    have hrhs : (1 - 1 / m) * m ^ 2 = m ^ 2 - m := by
      field_simp [hm_pos.ne']
    rw [hlhs, hrhs] at hmul
    linarith
  have hpersp_empty : perspectiveSubdiff Λ 0 0 v = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hq : (Λ (0, 0, v)).toReal - p ∈ radialSubdiff Λ 0 0 v :=
      mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff.mp hp
    rw [hrad_empty] at hq
    exact hq
  exact ⟨Λ, Ψ, 0, 0, v, hfact, hcondS, hasStructurePropsOn_iff.mpr ⟨hstar, hconv⟩, by norm_num,
    hv_dom, hrad_empty, hpersp_empty⟩

end Subgradients

end Papers.arxiv_2201_07222
