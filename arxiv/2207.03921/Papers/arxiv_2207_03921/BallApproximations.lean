module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_03921.NonlocalOperator
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Ball Approximations, Chord-Sphere Bounds, and Asymmetry Witnesses

Lean 4 formalization of the interaction ball definitions and geometric properties from
Section 2.2 of Manuel Klar, Christian Vollmann, and Volker Schulz,
*`nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion and Mechanics*
(`arXiv:2207.03921v1`).

## Main declarations

- **Euclidean ball $B_\delta^2(x)$**:
  - `Papers.«arxiv-2207.03921».euclideanBall`, `Papers.«arxiv-2207.03921».euclideanBall_def`,
    `Papers.«arxiv-2207.03921».mem_euclideanBall_iff`,
    `Papers.«arxiv-2207.03921».euclideanBall_symm`,
    `Papers.«arxiv-2207.03921».convex_euclideanBall`,
    `Papers.«arxiv-2207.03921».isCompact_euclideanBall`,
    `Papers.«arxiv-2207.03921».frontier_euclideanBall_eq_sphere`,
    `Papers.«arxiv-2207.03921».euclideanBall_eq_interactionBall`.
- **NoCaps ball $B_\delta^{ncp}(x)$**:
  - `Papers.«arxiv-2207.03921».noCapsBall`, `Papers.«arxiv-2207.03921».noCapsBall_def`,
    `Papers.«arxiv-2207.03921».convex_noCapsBall`,
    `Papers.«arxiv-2207.03921».noCapsBall_subset_euclideanBall`,
    `Papers.«arxiv-2207.03921».noCapsBall_mono_elements`.
- **ApproxCaps ball $B_\delta^{acp}(x)$**:
  - `Papers.«arxiv-2207.03921».arcCapCenter`, `Papers.«arxiv-2207.03921».arcCapCenter_def`,
    `Papers.«arxiv-2207.03921».arcCapCenter_mem_sphere`,
    `Papers.«arxiv-2207.03921».majorArcCapCenter`,
    `Papers.«arxiv-2207.03921».majorArcCapCenter_def`,
    `Papers.«arxiv-2207.03921».majorArcCapCenter_mem_sphere`,
    `Papers.«arxiv-2207.03921».geometricCapCenters`,
    `Papers.«arxiv-2207.03921».geometricCapCenters_def`,
    `Papers.«arxiv-2207.03921».approxCapsBall`, `Papers.«arxiv-2207.03921».approxCapsBall_def`,
    `Papers.«arxiv-2207.03921».convex_approxCapsBall`,
    `Papers.«arxiv-2207.03921».noCapsBall_subset_approxCapsBall`,
    `Papers.«arxiv-2207.03921».approxCapsBall_subset_euclideanBall`,
    `Papers.«arxiv-2207.03921».approxCapsBall_geometricCapCenters_subset_euclideanBall`.
- **Infinity-norm ball $B_\delta^\infty(x)$**:
  - `Papers.«arxiv-2207.03921».inftyBall`, `Papers.«arxiv-2207.03921».inftyBall_def`,
    `Papers.«arxiv-2207.03921».mem_inftyBall_iff`, `Papers.«arxiv-2207.03921».inftyBall_symm`,
    `Papers.«arxiv-2207.03921».self_mem_inftyBall`, `Papers.«arxiv-2207.03921».convex_inftyBall`,
    `Papers.«arxiv-2207.03921».isCompact_inftyBall`,
    `Papers.«arxiv-2207.03921».euclideanBall_subset_inftyBall`,
    `Papers.«arxiv-2207.03921».inftyBall_subset_euclideanBall_mul_sqrt`,
    `Papers.«arxiv-2207.03921».inftyBall_eq_inter_Icc`,
    `Papers.«arxiv-2207.03921».inftyBall_eq_interactionBall`.
- **Chord-sphere intersection bounds (max 3 caps per triangle)**:
  - `Papers.«arxiv-2207.03921».eq_of_three_mem_segment_inter_sphere`,
    `Papers.«arxiv-2207.03921».finite_segment_inter_sphere`,
    `Papers.«arxiv-2207.03921».ncard_segment_inter_sphere_le_two`,
    `Papers.«arxiv-2207.03921».triangleBoundary`, `Papers.«arxiv-2207.03921».triangleBoundary_def`,
    `Papers.«arxiv-2207.03921».finite_triangleBoundary_inter_sphere`,
    `Papers.«arxiv-2207.03921».ncard_triangleBoundary_inter_sphere_le_six`.
- **Concrete asymmetry witnesses**:
  - `Papers.«arxiv-2207.03921».exists_noCapsBall_not_symm`,
    `Papers.«arxiv-2207.03921».exists_approxCapsBall_not_symm`.

## Source correspondence

Formalizes Section 2.2 (`\label{subsec:finiteDimensionalApproximation}`) of Klar, Vollmann,
and Schulz (`arXiv:2207.03921v1`):
- Euclidean ball $B_\delta^2(x)$: `Papers.«arxiv-2207.03921».euclideanBall` and its API.
- Definition 1 (`\label{def:noCapsBall}`, NoCaps ball): `Papers.«arxiv-2207.03921».noCapsBall`,
  `Papers.«arxiv-2207.03921».convex_noCapsBall`,
  `Papers.«arxiv-2207.03921».noCapsBall_subset_euclideanBall`,
  `Papers.«arxiv-2207.03921».noCapsBall_mono_elements`.
- Triangle circular-cap bound (at most 3 caps per triangle):
  `Papers.«arxiv-2207.03921».eq_of_three_mem_segment_inter_sphere`,
  `Papers.«arxiv-2207.03921».ncard_segment_inter_sphere_le_two`,
  `Papers.«arxiv-2207.03921».ncard_triangleBoundary_inter_sphere_le_six`.
- Definition 2 (`\label{def:approxCapsBall}`, ApproxCaps ball):
  `Papers.«arxiv-2207.03921».arcCapCenter`, `Papers.«arxiv-2207.03921».geometricCapCenters`,
  `Papers.«arxiv-2207.03921».approxCapsBall`, and containment lemmas.
- Definition 3 (`\label{def:inftyBall}`, infinity-norm ball): `Papers.«arxiv-2207.03921».inftyBall`,
  `Papers.«arxiv-2207.03921».inftyBall_eq_inter_Icc`,
  `Papers.«arxiv-2207.03921».inftyBall_eq_interactionBall`,
  `Papers.«arxiv-2207.03921».euclideanBall_subset_inftyBall`,
  `Papers.«arxiv-2207.03921».inftyBall_subset_euclideanBall_mul_sqrt`.
- Asymmetry of approximate interaction balls:
  `Papers.«arxiv-2207.03921».exists_noCapsBall_not_symm`,
  `Papers.«arxiv-2207.03921».exists_approxCapsBall_not_symm`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open Set

/-! ### 1. Euclidean Ball -/

section EuclideanBall

variable {d : ℕ}

/-- The Euclidean interaction ball `B_δ^2(x) = {y ∈ ℝ^d | ‖x - y‖ ≤ δ}` of radius `δ` centered at
`x`. -/
noncomputable def euclideanBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall x δ

theorem euclideanBall_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBall δ x = Metric.closedBall x δ := rfl

@[simp, grind =]
theorem mem_euclideanBall_iff (δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ euclideanBall δ x ↔ ‖x - y‖ ≤ δ := by
  simp [euclideanBall_def, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]

theorem euclideanBall_symm (δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ euclideanBall δ x ↔ x ∈ euclideanBall δ y := by
  simp only [mem_euclideanBall_iff, norm_sub_rev]

/-- Every Euclidean interaction ball is convex. -/
theorem convex_euclideanBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (euclideanBall δ x) := by
  rw [euclideanBall_def]
  exact convex_closedBall x δ

/-- Every Euclidean interaction ball in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_euclideanBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (euclideanBall δ x) := by
  rw [euclideanBall_def]
  exact isCompact_closedBall x δ

/-- When `0 < δ` and `0 < d`, the topological frontier of `euclideanBall δ x` equals
`Metric.sphere x δ`. -/
theorem frontier_euclideanBall_eq_sphere {δ : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    frontier (euclideanBall δ x) = Metric.sphere x δ := by
  have hne : δ ≠ 0 := hδ.ne'
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ ?_⟩⟩
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h
    simp at h0
  rw [euclideanBall_def]
  exact frontier_closedBall x hne

/-- The Euclidean interaction ball agrees with `interactionBall` for the Euclidean norm seminorm. -/
theorem euclideanBall_eq_interactionBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBall δ x =
      interactionBall (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) δ x := by
  ext y
  simp [mem_euclideanBall_iff, mem_interactionBall_iff, coe_normSeminorm]

end EuclideanBall

/-! ### 2. NoCaps Ball -/

section NoCapsBall

variable {d : ℕ} {ι : Type*}

/-- The NoCaps ball approximation `B_δ^{ncp}(x)`: the convex hull of the union over all mesh
elements `E l` of `frontier (E l) ∩ Metric.sphere x δ`. -/
noncomputable def noCapsBall (E : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (⋃ l, frontier (E l) ∩ Metric.sphere x δ)

theorem noCapsBall_def (E : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    noCapsBall E δ x = convexHull ℝ (⋃ l, frontier (E l) ∩ Metric.sphere x δ) := rfl

/-- The NoCaps ball approximation is convex. -/
theorem convex_noCapsBall (E : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (noCapsBall E δ x) :=
  convex_convexHull ℝ _

/-- The NoCaps ball `noCapsBall E δ x` is contained in the Euclidean ball `euclideanBall δ x`. -/
theorem noCapsBall_subset_euclideanBall (E : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    noCapsBall E δ x ⊆ euclideanBall δ x := by
  refine convexHull_min ?_ (convex_euclideanBall δ x)
  intro y hy
  rcases mem_iUnion.mp hy with ⟨l, hl⟩
  rw [euclideanBall_def]
  exact Metric.sphere_subset_closedBall hl.2

/-- Monotonicity of `noCapsBall` with respect to mesh refinement or boundary inclusion: if every
element boundary of `E₁` is contained in the union of element boundaries of `E₂`, then
`noCapsBall E₁ δ x ⊆ noCapsBall E₂ δ x`. -/
theorem noCapsBall_mono_elements {ι₁ ι₂ : Type*}
    (E₁ : ι₁ → Set (EuclideanSpace ℝ (Fin d)))
    (E₂ : ι₂ → Set (EuclideanSpace ℝ (Fin d)))
    (hfront : ∀ l₁, frontier (E₁ l₁) ⊆ ⋃ l₂, frontier (E₂ l₂))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    noCapsBall E₁ δ x ⊆ noCapsBall E₂ δ x := by
  refine convexHull_mono ?_
  intro y hy
  rcases mem_iUnion.mp hy with ⟨l₁, hyF, hyS⟩
  rcases mem_iUnion.mp (hfront l₁ hyF) with ⟨l₂, hyF₂⟩
  exact mem_iUnion.mpr ⟨l₂, hyF₂, hyS⟩

end NoCapsBall

/-! ### 3. ApproxCaps Ball -/

section ApproxCapsBall

variable {d : ℕ} {ι : Type*}

/-- Radial midpoint projection `x + (δ / ‖((1 / 2) • (p + q)) - x‖) • (((1 / 2) • (p + q)) - x)`
producing the circular arc cap center associated with chord endpoints `p` and `q` on the sphere
of radius `δ` centered at `x`. -/
noncomputable def arcCapCenter (δ : ℝ) (x p q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x + (δ / ‖((1 / 2 : ℝ) • (p + q)) - x‖) • (((1 / 2 : ℝ) • (p + q)) - x)

theorem arcCapCenter_def (δ : ℝ) (x p q : EuclideanSpace ℝ (Fin d)) :
    arcCapCenter δ x p q =
      x + (δ / ‖((1 / 2 : ℝ) • (p + q)) - x‖) • (((1 / 2 : ℝ) • (p + q)) - x) := rfl

/-- When `0 < δ` and the chord midpoint `(1 / 2 : ℝ) • (p + q)` differs from `x`, the arc cap
center `arcCapCenter δ x p q` lies on `Metric.sphere x δ`. -/
theorem arcCapCenter_mem_sphere {δ : ℝ} (hδ : 0 < δ) {x p q : EuclideanSpace ℝ (Fin d)}
    (hmid : (1 / 2 : ℝ) • (p + q) ≠ x) :
    arcCapCenter δ x p q ∈ Metric.sphere x δ := by
  rw [arcCapCenter_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs]
  have hdiff : ((1 / 2 : ℝ) • (p + q)) - x ≠ 0 := sub_ne_zero.mpr hmid
  have hnorm_pos : 0 < ‖((1 / 2 : ℝ) • (p + q)) - x‖ := norm_pos_iff.mpr hdiff
  have hdiv_nonneg : 0 ≤ δ / ‖((1 / 2 : ℝ) • (p + q)) - x‖ := div_nonneg hδ.le hnorm_pos.le
  rw [abs_of_nonneg hdiv_nonneg, div_mul_cancel₀ δ hnorm_pos.ne']

/-- Opposite radial midpoint projection
`x - (δ / ‖((1 / 2) • (p + q)) - x‖) • (((1 / 2) • (p + q)) - x)` producing the major-arc
circular cap center associated with chord endpoints `p` and `q` on the sphere of radius `δ`
centered at `x`. -/
noncomputable def majorArcCapCenter (δ : ℝ) (x p q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - (δ / ‖((1 / 2 : ℝ) • (p + q)) - x‖) • (((1 / 2 : ℝ) • (p + q)) - x)

theorem majorArcCapCenter_def (δ : ℝ) (x p q : EuclideanSpace ℝ (Fin d)) :
    majorArcCapCenter δ x p q =
      x - (δ / ‖((1 / 2 : ℝ) • (p + q)) - x‖) • (((1 / 2 : ℝ) • (p + q)) - x) := rfl

/-- When `0 < δ` and the chord midpoint `(1 / 2 : ℝ) • (p + q)` differs from `x`, the major-arc
cap center `majorArcCapCenter δ x p q` lies on `Metric.sphere x δ`. -/
theorem majorArcCapCenter_mem_sphere {δ : ℝ} (hδ : 0 < δ) {x p q : EuclideanSpace ℝ (Fin d)}
    (hmid : (1 / 2 : ℝ) • (p + q) ≠ x) :
    majorArcCapCenter δ x p q ∈ Metric.sphere x δ := by
  rw [majorArcCapCenter_def, Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_eq_abs]
  have hdiff : ((1 / 2 : ℝ) • (p + q)) - x ≠ 0 := sub_ne_zero.mpr hmid
  have hnorm_pos : 0 < ‖((1 / 2 : ℝ) • (p + q)) - x‖ := norm_pos_iff.mpr hdiff
  have hdiv_nonneg : 0 ≤ δ / ‖((1 / 2 : ℝ) • (p + q)) - x‖ := div_nonneg hδ.le hnorm_pos.le
  rw [abs_of_nonneg hdiv_nonneg, div_mul_cancel₀ δ hnorm_pos.ne']

/-- The set of geometric arc cap centers in element `E l` arising from pairs of boundary-sphere
intersection points `p, q ∈ frontier (E l) ∩ Metric.sphere x δ`: when the chord midpoint
`m = (1 / 2 : ℝ) • (p + q)` differs from `x`, both the minor-arc radial projection
`arcCapCenter δ x p q` and the opposite major-arc radial projection `majorArcCapCenter δ x p q`
lying in `E l` are included; when `m = x` (a semicircle), every sphere point
`y ∈ E l ∩ Metric.sphere x δ` orthogonal to `p - x` is included. -/
def geometricCapCenters (E : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l : ι) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ p ∈ frontier (E l) ∩ Metric.sphere x δ,
    ∃ q ∈ frontier (E l) ∩ Metric.sphere x δ,
      y ∈ E l ∧
      (((1 / 2 : ℝ) • (p + q) ≠ x ∧
          (y = arcCapCenter δ x p q ∨ y = majorArcCapCenter δ x p q)) ∨
        ((1 / 2 : ℝ) • (p + q) = x ∧
          y ∈ Metric.sphere x δ ∧ inner ℝ (y - x) (p - x) = 0))}

theorem geometricCapCenters_def (E : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l : ι) :
    geometricCapCenters E δ x l =
      {y | ∃ p ∈ frontier (E l) ∩ Metric.sphere x δ,
        ∃ q ∈ frontier (E l) ∩ Metric.sphere x δ,
          y ∈ E l ∧
          (((1 / 2 : ℝ) • (p + q) ≠ x ∧
              (y = arcCapCenter δ x p q ∨ y = majorArcCapCenter δ x p q)) ∨
            ((1 / 2 : ℝ) • (p + q) = x ∧
              y ∈ Metric.sphere x δ ∧ inner ℝ (y - x) (p - x) = 0))} := rfl

/-- The ApproxCaps ball approximation `B_δ^{acp}(x)`: the convex hull of `noCapsBall E δ x`
together with all supplied cap-center sets `capCenters l`. -/
noncomputable def approxCapsBall (E : ι → Set (EuclideanSpace ℝ (Fin d)))
    (capCenters : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (noCapsBall E δ x ∪ ⋃ l, capCenters l)

theorem approxCapsBall_def (E : ι → Set (EuclideanSpace ℝ (Fin d)))
    (capCenters : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxCapsBall E capCenters δ x =
      convexHull ℝ (noCapsBall E δ x ∪ ⋃ l, capCenters l) := rfl

/-- The ApproxCaps ball approximation is convex. -/
theorem convex_approxCapsBall (E : ι → Set (EuclideanSpace ℝ (Fin d)))
    (capCenters : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (approxCapsBall E capCenters δ x) :=
  convex_convexHull ℝ _

/-- The NoCaps ball is always contained in the ApproxCaps ball. -/
theorem noCapsBall_subset_approxCapsBall (E : ι → Set (EuclideanSpace ℝ (Fin d)))
    (capCenters : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    noCapsBall E δ x ⊆ approxCapsBall E capCenters δ x :=
  subset_union_left.trans (subset_convexHull ℝ _)

/-- If every cap center lies on `Metric.sphere x δ`, then `approxCapsBall` is contained in
`euclideanBall δ x`. -/
theorem approxCapsBall_subset_euclideanBall (E : ι → Set (EuclideanSpace ℝ (Fin d)))
    (capCenters : ι → Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hcap : ∀ l, capCenters l ⊆ Metric.sphere x δ) :
    approxCapsBall E capCenters δ x ⊆ euclideanBall δ x := by
  refine convexHull_min ?_ (convex_euclideanBall δ x)
  refine union_subset (noCapsBall_subset_euclideanBall E δ x) ?_
  intro y hy
  rcases mem_iUnion.mp hy with ⟨l, hl⟩
  rw [euclideanBall_def]
  exact Metric.sphere_subset_closedBall (hcap l hl)

/-- For `0 < δ`, the ApproxCaps ball constructed with `geometricCapCenters` is contained in the
Euclidean ball `euclideanBall δ x`. -/
theorem approxCapsBall_geometricCapCenters_subset_euclideanBall
    (E : ι → Set (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxCapsBall E (geometricCapCenters E δ x) δ x ⊆ euclideanBall δ x := by
  refine approxCapsBall_subset_euclideanBall E (geometricCapCenters E δ x) δ x ?_
  intro l y hy
  rcases hy with ⟨p, _, q, _, _, ⟨hmid, rfl | rfl⟩ | ⟨_, hysph, _⟩⟩
  · exact arcCapCenter_mem_sphere hδ hmid
  · exact majorArcCapCenter_mem_sphere hδ hmid
  · exact hysph

end ApproxCapsBall

/-! ### 4. Infinity Norm Ball -/

section InftyBall

variable {d : ℕ}

/-- The infinity-norm interaction ball `B_δ^∞(x) = {y ∈ ℝ^d | ∀ i, |x i - y i| ≤ δ}`. -/
def inftyBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, |x i - y i| ≤ δ}

theorem inftyBall_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inftyBall δ x = {y | ∀ i : Fin d, |x i - y i| ≤ δ} := rfl

@[simp, grind =]
theorem mem_inftyBall_iff (δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ inftyBall δ x ↔ ∀ i : Fin d, |x i - y i| ≤ δ := Iff.rfl

theorem inftyBall_symm (δ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ inftyBall δ x ↔ x ∈ inftyBall δ y := by
  simp only [mem_inftyBall_iff, abs_sub_comm]

theorem self_mem_inftyBall {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ inftyBall δ x := by
  intro i
  simpa using hδ

/-- Every infinity-norm ball is convex. -/
theorem convex_inftyBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (inftyBall δ x) := by
  intro y hy z hz a b ha hb hab i
  have hlin : x i - (a • y + b • z) i = a * (x i - y i) + b * (x i - z i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      x i - (a * y i + b * z i) = (a + b) * x i - (a * y i + b * z i) := by rw [hab, one_mul]
      _ = a * (x i - y i) + b * (x i - z i) := by ring
  rw [hlin]
  calc
    |a * (x i - y i) + b * (x i - z i)| ≤ |a * (x i - y i)| + |b * (x i - z i)| :=
      abs_add_le _ _
    _ = a * |x i - y i| + b * |x i - z i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * δ + b * δ := by
      gcongr
      · exact hy i
      · exact hz i
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- The infinity-norm ball equals the coordinatewise slab intersection
`⋂ i : Fin d, {y | y i ∈ Icc (x i - δ) (x i + δ)}`. -/
theorem inftyBall_eq_inter_Icc (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inftyBall δ x =
      ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | y i ∈ Icc (x i - δ) (x i + δ)} := by
  ext y
  simp only [mem_inftyBall_iff, mem_iInter, Set.mem_ofPred, mem_Icc]
  refine forall_congr' fun i ↦ ?_
  rw [abs_sub_comm, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Every infinity-norm ball in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_inftyBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact (inftyBall δ x) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have himg : inftyBall δ x =
      e.symm '' Set.pi Set.univ (fun i : Fin d ↦ Icc (x i - δ) (x i + δ)) := by
    ext y
    rw [inftyBall_eq_inter_Icc]
    simp only [mem_iInter, Set.mem_ofPred, mem_Icc, mem_image, mem_univ_pi]
    constructor
    · intro hy
      refine ⟨e y, fun i ↦ hy i, ?_⟩
      exact e.symm_apply_apply y
    · rintro ⟨z, hz, rfl⟩ i
      simpa [e] using hz i
  rw [himg]
  exact (isCompact_univ_pi fun i ↦ isCompact_Icc).image e.symm.continuous

/-- Every Euclidean ball is contained in the infinity-norm ball of the same center and radius. -/
theorem euclideanBall_subset_inftyBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanBall δ x ⊆ inftyBall δ x := by
  intro y hy i
  rw [mem_euclideanBall_iff] at hy
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  exact hcoord.trans hy

/-- Any point `y ∈ inftyBall δ x` lies at Euclidean distance at most `Real.sqrt d * δ` from `x`
whenever `0 ≤ δ`. -/
theorem inftyBall_subset_euclideanBall_mul_sqrt {δ : ℝ} (hδ : 0 ≤ δ)
    (x y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ inftyBall δ x) :
    ‖x - y‖ ≤ Real.sqrt d * δ := by
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt d * δ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, (x i - y i) ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (x i - y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      _ = (d : ℝ) * δ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hδ)

/-- When `0 ≤ δ`, the infinity-norm interaction ball agrees with `interactionBall` for the `ℓ∞`
norm seminorm `(normSeminorm ℝ (Fin d → ℝ)).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap`. -/
theorem inftyBall_eq_interactionBall {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin d)) :
    inftyBall δ x =
      interactionBall
        ((normSeminorm ℝ (Fin d → ℝ)).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap)
        δ x := by
  ext y
  simp only [mem_inftyBall_iff, mem_interactionBall_iff, Seminorm.comp_apply,
    coe_normSeminorm, pi_norm_le_iff_of_nonneg hδ, Real.norm_eq_abs]
  rfl

end InftyBall

/-! ### 5. Chord-Sphere Intersection Bounds (Max 3 Caps per Triangle) -/

section ChordSphereBound

variable {d : ℕ}

/-- A line segment `[a -[ℝ] b]` with distinct endpoints `a ≠ b` intersects `Metric.sphere x δ` in
at most two points: any three points `p₁, p₂, p₃ ∈ segment ℝ a b ∩ Metric.sphere x δ` satisfy
`p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃`. -/
theorem eq_of_three_mem_segment_inter_sphere {a b x : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b)
    (δ : ℝ) {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ segment ℝ a b ∩ Metric.sphere x δ)
    (hp₂ : p₂ ∈ segment ℝ a b ∩ Metric.sphere x δ)
    (hp₃ : p₃ ∈ segment ℝ a b ∩ Metric.sphere x δ) :
    p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  rw [segment_eq_image'] at hp₁ hp₂ hp₃
  rcases hp₁ with ⟨⟨t₁, _, rfl⟩, hs₁⟩
  rcases hp₂ with ⟨⟨t₂, _, rfl⟩, hs₂⟩
  rcases hp₃ with ⟨⟨t₃, _, rfl⟩, hs₃⟩
  let u : EuclideanSpace ℝ (Fin d) := a - x
  let v : EuclideanSpace ℝ (Fin d) := b - a
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have hvsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hquad : ∀ t : ℝ, a + t • (b - a) ∈ Metric.sphere x δ →
      ‖v‖ ^ 2 * t ^ 2 + (2 * inner ℝ u v) * t + (‖u‖ ^ 2 - δ ^ 2) = 0 := by
    intro t ht
    rw [Metric.mem_sphere, dist_eq_norm] at ht
    have hdiff : (a + t • (b - a)) - x = u + t • v := by
      simp only [u, v]
      abel
    have hnorm : ‖u + t • v‖ ^ 2 = δ ^ 2 := by
      rw [← hdiff, ht]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hnorm
    calc
      ‖v‖ ^ 2 * t ^ 2 + 2 * inner ℝ u v * t + (‖u‖ ^ 2 - δ ^ 2)
        = (‖u‖ ^ 2 + t * inner ℝ v u + (t * inner ℝ v u + t * (t * ‖v‖ ^ 2))) - δ ^ 2 := by
            rw [real_inner_comm v u]
            ring
      _ = 0 := sub_eq_zero.mpr hnorm
  have hq₁ := hquad t₁ hs₁
  have hq₂ := hquad t₂ hs₂
  have hq₃ := hquad t₃ hs₃
  have hroots : t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨h12, h13, h23⟩
    have hlin₁ : ‖v‖ ^ 2 * (t₁ + t₂) + 2 * inner ℝ u v = 0 := by
      have hdiff12 : ‖v‖ ^ 2 * (t₁ ^ 2 - t₂ ^ 2) + (2 * inner ℝ u v) * (t₁ - t₂) = 0 := by
        linarith
      have hfac : (t₁ - t₂) * (‖v‖ ^ 2 * (t₁ + t₂) + 2 * inner ℝ u v) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h12)
    have hlin₂ : ‖v‖ ^ 2 * (t₁ + t₃) + 2 * inner ℝ u v = 0 := by
      have hdiff13 : ‖v‖ ^ 2 * (t₁ ^ 2 - t₃ ^ 2) + (2 * inner ℝ u v) * (t₁ - t₃) = 0 := by
        linarith
      have hfac : (t₁ - t₃) * (‖v‖ ^ 2 * (t₁ + t₃) + 2 * inner ℝ u v) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h13)
    have h23_eq : ‖v‖ ^ 2 * (t₂ - t₃) = 0 := by linarith
    have ht23 : t₂ - t₃ = 0 := (mul_eq_zero.mp h23_eq).resolve_left hvsq.ne'
    exact h23 (sub_eq_zero.mp ht23)
  rcases hroots with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- For distinct endpoints `a ≠ b`, `segment ℝ a b ∩ Metric.sphere x δ` is finite. -/
theorem finite_segment_inter_sphere {a b x : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) (δ : ℝ) :
    (segment ℝ a b ∩ Metric.sphere x δ).Finite := by
  by_contra hinf
  have hInf : (segment ℝ a b ∩ Metric.sphere x δ).Infinite := hinf
  obtain ⟨p₁, hp₁⟩ := hInf.nonempty
  have hInf₁ : ((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}).Infinite :=
    hInf.sdiff (finite_singleton p₁)
  obtain ⟨p₂, hp₂, hp₂₁⟩ := hInf₁.nonempty
  have hInf₂ : ((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁, p₂}).Infinite :=
    hInf.sdiff (by simp)
  obtain ⟨p₃, hp₃, hp₃₁₂⟩ := hInf₂.nonempty
  rcases eq_of_three_mem_segment_inter_sphere hab δ hp₁ hp₂ hp₃ with h12 | h13 | h23
  · exact hp₂₁ (by simp [h12])
  · exact hp₃₁₂ (by simp [h13])
  · exact hp₃₁₂ (by simp [h23])

/-- A line segment with distinct endpoints `a ≠ b` meets `Metric.sphere x δ` in at most two
points. -/
theorem ncard_segment_inter_sphere_le_two {a b x : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) (δ : ℝ) :
    (segment ℝ a b ∩ Metric.sphere x δ).ncard ≤ 2 := by
  have hfin : (segment ℝ a b ∩ Metric.sphere x δ).Finite := finite_segment_inter_sphere hab δ
  by_contra hgt
  have hlt : 2 < (segment ℝ a b ∩ Metric.sphere x δ).ncard := Nat.lt_of_not_le hgt
  have hne₀ : (segment ℝ a b ∩ Metric.sphere x δ).ncard ≠ 0 := by omega
  obtain ⟨p₁, hp₁⟩ := nonempty_of_ncard_ne_zero hne₀
  have hfin₁ : ((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}).Finite := hfin.sdiff
  have hcard₁ : ((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}).ncard =
      (segment ℝ a b ∩ Metric.sphere x δ).ncard - 1 := by
    rw [ncard_sdiff (singleton_subset_iff.mpr hp₁) (finite_singleton p₁), ncard_singleton]
  have hne₁ : ((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}).ncard ≠ 0 := by omega
  obtain ⟨p₂, hp₂_mem⟩ := nonempty_of_ncard_ne_zero hne₁
  have hp₂ : p₂ ∈ segment ℝ a b ∩ Metric.sphere x δ := hp₂_mem.1
  have hp₂₁ : p₂ ∉ ({p₁} : Set _) := hp₂_mem.2
  have hcard₂ : (((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}) \ {p₂}).ncard =
      ((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}).ncard - 1 := by
    rw [ncard_sdiff (singleton_subset_iff.mpr hp₂_mem) (finite_singleton p₂), ncard_singleton]
  have hne₂ : (((segment ℝ a b ∩ Metric.sphere x δ) \ {p₁}) \ {p₂}).ncard ≠ 0 := by omega
  obtain ⟨p₃, hp₃_mem⟩ := nonempty_of_ncard_ne_zero hne₂
  have hp₃ : p₃ ∈ segment ℝ a b ∩ Metric.sphere x δ := hp₃_mem.1.1
  have hp₃₁ : p₃ ∉ ({p₁} : Set _) := hp₃_mem.1.2
  have hp₃₂ : p₃ ∉ ({p₂} : Set _) := hp₃_mem.2
  rcases eq_of_three_mem_segment_inter_sphere hab δ hp₁ hp₂ hp₃ with h12 | h13 | h23
  · exact hp₂₁ (by simp [h12])
  · exact hp₃₁ (by simp [h13])
  · exact hp₃₂ (by simp [h23])

/-- The 1-skeleton boundary of a triangle with vertices `v₀, v₁, v₂`, defined as the union of its
three closed edges. -/
def triangleBoundary (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  segment ℝ v₀ v₁ ∪ segment ℝ v₁ v₂ ∪ segment ℝ v₂ v₀

theorem triangleBoundary_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    triangleBoundary v₀ v₁ v₂ = segment ℝ v₀ v₁ ∪ segment ℝ v₁ v₂ ∪ segment ℝ v₂ v₀ := rfl

/-- The intersection of a non-degenerate triangle boundary with any sphere is finite. -/
theorem finite_triangleBoundary_inter_sphere {v₀ v₁ v₂ x : EuclideanSpace ℝ (Fin d)}
    (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h20 : v₂ ≠ v₀) (δ : ℝ) :
    (triangleBoundary v₀ v₁ v₂ ∩ Metric.sphere x δ).Finite := by
  rw [triangleBoundary_def, union_inter_distrib_right, union_inter_distrib_right]
  exact ((finite_segment_inter_sphere h01 δ).union (finite_segment_inter_sphere h12 δ)).union
    (finite_segment_inter_sphere h20 δ)

/-- A sphere meets the boundary of a non-degenerate triangle in at most 6 points (so at most 3
circular caps can occur in the intersection of a triangle with a Euclidean ball). -/
theorem ncard_triangleBoundary_inter_sphere_le_six {v₀ v₁ v₂ x : EuclideanSpace ℝ (Fin d)}
    (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h20 : v₂ ≠ v₀) (δ : ℝ) :
    (triangleBoundary v₀ v₁ v₂ ∩ Metric.sphere x δ).ncard ≤ 6 := by
  rw [triangleBoundary_def, union_inter_distrib_right, union_inter_distrib_right]
  have h12_le := ncard_union_le
    ((segment ℝ v₀ v₁ ∩ Metric.sphere x δ) ∪ (segment ℝ v₁ v₂ ∩ Metric.sphere x δ))
    (segment ℝ v₂ v₀ ∩ Metric.sphere x δ)
  have h01_le := ncard_union_le
    (segment ℝ v₀ v₁ ∩ Metric.sphere x δ)
    (segment ℝ v₁ v₂ ∩ Metric.sphere x δ)
  have hb01 := ncard_segment_inter_sphere_le_two (x := x) h01 δ
  have hb12 := ncard_segment_inter_sphere_le_two (x := x) h12 δ
  have hb20 := ncard_segment_inter_sphere_le_two (x := x) h20 δ
  omega

end ChordSphereBound

/-! ### 6. Concrete Asymmetry Witnesses -/

section AsymmetryWitnesses

private def asymRect (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d}

private lemma interior_asymRect (a b c d : ℝ) :
    interior (asymRect a b c d) =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d} := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let fIcc : Fin 2 → Set ℝ := ![Icc a b, Icc c d]
  let fIoo : Fin 2 → Set ℝ := ![Ioo a b, Ioo c d]
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fIcc
  have himg : asymRect a b c d = e.toHomeomorph ⁻¹' S := by
    ext w
    simp only [asymRect, S, fIcc, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hpi_int : interior S = Set.pi Set.univ fIoo := by
    rw [interior_pi_set (Set.toFinite Set.univ)]
    ext f
    simp only [fIcc, fIoo, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, interior_Icc]
  rw [himg, ← e.toHomeomorph.preimage_interior, hpi_int]
  ext z
  simp only [fIoo, mem_preimage, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_ofPred_eq]
  rfl

private lemma frontier_asymRect (a b c d : ℝ) :
    frontier (asymRect a b c d) =
      {z : EuclideanSpace ℝ (Fin 2) |
        (z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d) ∧ ¬ (z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d)} := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let fIcc : Fin 2 → Set ℝ := ![Icc a b, Icc c d]
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fIcc
  have himg : asymRect a b c d = e.toHomeomorph ⁻¹' S := by
    ext w
    simp only [asymRect, S, fIcc, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  have hpi_cl : closure S = S := by
    rw [closure_pi_set]
    ext f
    simp only [S, fIcc, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, isClosed_Icc.closure_eq]
  have hcl : closure (asymRect a b c d) = asymRect a b c d := by
    rw [himg, ← e.toHomeomorph.preimage_closure, hpi_cl]
  rw [frontier, hcl, interior_asymRect]
  rfl

private lemma isCompact_asymRect (a b c d : ℝ) : IsCompact (asymRect a b c d) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let fIcc : Fin 2 → Set ℝ := ![Icc a b, Icc c d]
  have himg : asymRect a b c d = e.symm '' Set.pi Set.univ fIcc := by
    ext y
    simp only [asymRect, fIcc, mem_ofPred_eq, mem_image, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro hy
      exact ⟨e y, hy, e.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [e] using hz
  rw [himg]
  refine (isCompact_univ_pi fun i ↦ ?_).image e.symm.continuous
  fin_cases i <;> exact isCompact_Icc

private lemma convex_asymRect (a b c d : ℝ) : Convex ℝ (asymRect a b c d) := by
  intro u hu v hv s t hs ht hst
  rcases hu with ⟨⟨hu0l, hu0r⟩, ⟨hu1l, hu1r⟩⟩
  rcases hv with ⟨⟨hv0l, hv0r⟩, ⟨hv1l, hv1r⟩⟩
  refine ⟨?_, ?_⟩
  · change (s • u + t • v) 0 ∈ Icc a b
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    refine ⟨?_, ?_⟩
    · calc
        a = s * a + t * a := by rw [← add_mul, hst, one_mul]
        _ ≤ s * u 0 + t * v 0 := by gcongr
    · calc
        s * u 0 + t * v 0 ≤ s * b + t * b := by gcongr
        _ = b := by rw [← add_mul, hst, one_mul]
  · change (s • u + t • v) 1 ∈ Icc c d
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    refine ⟨?_, ?_⟩
    · calc
        c = s * c + t * c := by rw [← add_mul, hst, one_mul]
        _ ≤ s * u 1 + t * v 1 := by gcongr
    · calc
        s * u 1 + t * v 1 ≤ s * d + t * d := by gcongr
        _ = d := by rw [← add_mul, hst, one_mul]

private lemma interior_asymRect_nonempty {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (interior (asymRect a b c d)).Nonempty := by
  rw [interior_asymRect]
  refine ⟨WithLp.toLp 2 ![(a + b) / 2, (c + d) / 2], ?_⟩
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def quadMesh : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => asymRect 0 1 0 1
  | 1 => asymRect 1 2 0 1
  | 2 => asymRect 0 1 1 2
  | 3 => asymRect 1 2 1 2

private def quadSign0 : Fin 4 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => -1
  | 3 => 1

private def quadSign1 : Fin 4 → ℝ
  | 0 => -1
  | 1 => -1
  | 2 => 1
  | 3 => 1

private lemma quadSign0_sq (l : Fin 4) : quadSign0 l ^ 2 = 1 := by
  fin_cases l <;> norm_num [quadSign0]

private lemma quadSign1_sq (l : Fin 4) : quadSign1 l ^ 2 = 1 := by
  fin_cases l <;> norm_num [quadSign1]

private lemma mem_quadMesh_iff (l : Fin 4) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ quadMesh l ↔
      0 ≤ quadSign0 l * (z 0 - 1) ∧ quadSign0 l * (z 0 - 1) ≤ 1 ∧
      0 ≤ quadSign1 l * (z 1 - 1) ∧ quadSign1 l * (z 1 - 1) ≤ 1 := by
  fin_cases l <;>
    simp only [quadMesh, asymRect, quadSign0, quadSign1, mem_ofPred_eq, mem_Icc] <;>
    constructor
  · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0l, h0r, h1l, h1r⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0l, h0r, h1l, h1r⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0l, h0r, h1l, h1r⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0l, h0r, h1l, h1r⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma quadMesh_regular (l : Fin 4) :
    IsCompact (quadMesh l) ∧ Convex ℝ (quadMesh l) ∧ (interior (quadMesh l)).Nonempty := by
  fin_cases l <;>
    exact ⟨isCompact_asymRect _ _ _ _, convex_asymRect _ _ _ _,
      interior_asymRect_nonempty (by norm_num) (by norm_num)⟩

private lemma quadMesh_pairwise_disjoint (l₁ l₂ : Fin 4) (h : l₁ ≠ l₂) :
    Disjoint (interior (quadMesh l₁)) (interior (quadMesh l₂)) := by
  fin_cases l₁ <;> fin_cases l₂ <;>
    first
    | exact (h rfl).elim
    | (rw [Set.disjoint_left]
       intro z hz₁ hz₂
       simp only [quadMesh, interior_asymRect, mem_ofPred_eq, mem_Ioo] at hz₁ hz₂
       linarith)

private lemma mem_sphere_asym_iff (x z : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hδ : 0 ≤ δ) :
    z ∈ Metric.sphere x δ ↔ (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 = δ ^ 2 := by
  rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hδ,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private noncomputable def asymPtX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 10, 3 / 5]
private noncomputable def asymPtY : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private noncomputable def asymDelta : ℝ := 1 / 2

private lemma asymPtX_mem_quadMesh : asymPtX ∈ ⋃ l, quadMesh l := by
  refine mem_iUnion.mpr ⟨0, ?_⟩
  simp only [quadMesh, asymRect, asymPtX, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Icc]
  norm_num

private lemma asymPtY_mem_quadMesh : asymPtY ∈ ⋃ l, quadMesh l := by
  refine mem_iUnion.mpr ⟨0, ?_⟩
  simp only [quadMesh, asymRect, asymPtY, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Icc]
  norm_num

private lemma asymPtY_mem_noCaps_asymPtX :
    asymPtY ∈ noCapsBall quadMesh asymDelta asymPtX := by
  have hy_fr : asymPtY ∈ frontier (quadMesh 0) := by
    rw [quadMesh, frontier_asymRect]
    simp only [asymPtY, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, mem_Ioo]
    norm_num
  have hy_sph : asymPtY ∈ Metric.sphere asymPtX asymDelta := by
    rw [mem_sphere_asym_iff asymPtX asymPtY asymDelta (by norm_num [asymDelta])]
    simp only [asymPtX, asymPtY, asymDelta, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact subset_convexHull ℝ _ (mem_iUnion.mpr ⟨0, hy_fr, hy_sph⟩)

private lemma mem_frontier_quadMesh_inter_sphere_asymPtY {l : Fin 4}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (quadMesh l) ∩ Metric.sphere asymPtY asymDelta) :
    (p 0 = 1 + quadSign0 l / 2 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 1 + quadSign1 l / 2) := by
  have hsph := hp.2
  rw [mem_sphere_asym_iff asymPtY p asymDelta (by norm_num [asymDelta])] at hsph
  simp only [asymPtY, asymDelta, Matrix.cons_val_zero, Matrix.cons_val_one] at hsph
  have h0_lo : (1 / 2 : ℝ) ≤ p 0 := by nlinarith [sq_nonneg (p 1 - 1)]
  have h0_hi : p 0 ≤ (3 / 2 : ℝ) := by nlinarith [sq_nonneg (p 1 - 1)]
  have h1_lo : (1 / 2 : ℝ) ≤ p 1 := by nlinarith [sq_nonneg (p 0 - 1)]
  have h1_hi : p 1 ≤ (3 / 2 : ℝ) := by nlinarith [sq_nonneg (p 0 - 1)]
  have hfr := hp.1
  fin_cases l <;>
    simp only [quadMesh, quadSign0, quadSign1, frontier_asymRect, mem_ofPred_eq, mem_Icc,
      mem_Ioo] at hfr ⊢
  · rcases hfr with ⟨⟨⟨_, h0r⟩, ⟨_, h1r⟩⟩, hnot⟩
    have h1 : p 0 = 1 ∨ p 1 = 1 := by
      by_contra hne
      push Not at hne
      exact hnot ⟨⟨by linarith, lt_of_le_of_ne h0r hne.1⟩,
        ⟨by linarith, lt_of_le_of_ne h1r hne.2⟩⟩
    rcases h1 with h0 | h1
    · exact Or.inr ⟨h0, by rw [h0] at hsph; nlinarith⟩
    · exact Or.inl ⟨by rw [h1] at hsph; nlinarith, h1⟩
  · rcases hfr with ⟨⟨⟨h0l, _⟩, ⟨_, h1r⟩⟩, hnot⟩
    have h1 : p 0 = 1 ∨ p 1 = 1 := by
      by_contra hne
      push Not at hne
      exact hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm hne.1), by linarith⟩,
        ⟨by linarith, lt_of_le_of_ne h1r hne.2⟩⟩
    rcases h1 with h0 | h1
    · exact Or.inr ⟨h0, by rw [h0] at hsph; nlinarith⟩
    · exact Or.inl ⟨by rw [h1] at hsph; nlinarith, h1⟩
  · rcases hfr with ⟨⟨⟨_, h0r⟩, ⟨h1l, _⟩⟩, hnot⟩
    have h1 : p 0 = 1 ∨ p 1 = 1 := by
      by_contra hne
      push Not at hne
      exact hnot ⟨⟨by linarith, lt_of_le_of_ne h0r hne.1⟩,
        ⟨lt_of_le_of_ne h1l (Ne.symm hne.2), by linarith⟩⟩
    rcases h1 with h0 | h1
    · exact Or.inr ⟨h0, by rw [h0] at hsph; nlinarith⟩
    · exact Or.inl ⟨by rw [h1] at hsph; nlinarith, h1⟩
  · rcases hfr with ⟨⟨⟨h0l, _⟩, ⟨h1l, _⟩⟩, hnot⟩
    have h1 : p 0 = 1 ∨ p 1 = 1 := by
      by_contra hne
      push Not at hne
      exact hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm hne.1), by linarith⟩,
        ⟨lt_of_le_of_ne h1l (Ne.symm hne.2), by linarith⟩⟩
    rcases h1 with h0 | h1
    · exact Or.inr ⟨h0, by rw [h0] at hsph; nlinarith⟩
    · exact Or.inl ⟨by rw [h1] at hsph; nlinarith, h1⟩

private lemma asymPtY_zero : asymPtY 0 = 1 := by simp [asymPtY]
private lemma asymPtY_one : asymPtY 1 = 1 := by simp [asymPtY]

private noncomputable def asymSep (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(3 / 10 : ℝ) * (z 0 - 1) - (4 / 10 : ℝ) * (z 1 - 1)

private lemma convex_asymSep_lt :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | asymSep z < 1 / 4} := by
  intro a ha b hb s t hs ht hst
  change asymSep (s • a + t • b) < 1 / 4
  change asymSep a < 1 / 4 at ha
  change asymSep b < 1 / 4 at hb
  have hlin : asymSep (s • a + t • b) = s * asymSep a + t * asymSep b := by
    simp only [asymSep, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : s * a 0 + t * b 0 - 1 = s * (a 0 - 1) + t * (b 0 - 1) := by
      calc
        s * a 0 + t * b 0 - 1 = s * a 0 + t * b 0 - (s + t) := by rw [hst]
        _ = s * (a 0 - 1) + t * (b 0 - 1) := by ring
    have h1 : s * a 1 + t * b 1 - 1 = s * (a 1 - 1) + t * (b 1 - 1) := by
      calc
        s * a 1 + t * b 1 - 1 = s * a 1 + t * b 1 - (s + t) := by rw [hst]
        _ = s * (a 1 - 1) + t * (b 1 - 1) := by ring
    rw [h0, h1]
    ring
  rw [hlin]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    rw [ht1]
    linarith
  · nlinarith

private lemma asymSep_lt_of_frontier_quadMesh_inter_sphere {l : Fin 4}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (quadMesh l) ∩ Metric.sphere asymPtY asymDelta) :
    asymSep p < 1 / 4 := by
  have hs0 := quadSign0_sq l
  have hs1 := quadSign1_sq l
  rcases mem_frontier_quadMesh_inter_sphere_asymPtY hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [asymSep, h0, h1]
    nlinarith
  · simp only [asymSep, h0, h1]
    nlinarith

private lemma noCaps_asymPtY_subset_asymSep_lt :
    noCapsBall quadMesh asymDelta asymPtY ⊆
      {z : EuclideanSpace ℝ (Fin 2) | asymSep z < 1 / 4} := by
  refine convexHull_min ?_ convex_asymSep_lt
  intro p hp
  rcases mem_iUnion.mp hp with ⟨l, hl⟩
  exact asymSep_lt_of_frontier_quadMesh_inter_sphere hl

private lemma quadMesh_midpoint_lin {l : Fin 4} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (quadMesh l) ∩ Metric.sphere asymPtY asymDelta)
    (hq : q ∈ frontier (quadMesh l) ∩ Metric.sphere asymPtY asymDelta) :
    quadSign0 l * (((1 / 2 : ℝ) • (p + q)) 0 - 1) +
      quadSign1 l * (((1 / 2 : ℝ) • (p + q)) 1 - 1) = 1 / 2 := by
  have hs0 := quadSign0_sq l
  have hs1 := quadSign1_sq l
  have hp_lin : quadSign0 l * (p 0 - 1) + quadSign1 l * (p 1 - 1) = 1 / 2 := by
    rcases mem_frontier_quadMesh_inter_sphere_asymPtY hp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;> nlinarith
  have hq_lin : quadSign0 l * (q 0 - 1) + quadSign1 l * (q 1 - 1) = 1 / 2 := by
    rcases mem_frontier_quadMesh_inter_sphere_asymPtY hq with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;> nlinarith
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  linarith

private lemma arcCapCenter_eq_self_of_mem_sphere {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.sphere asymPtY asymDelta) :
    arcCapCenter asymDelta asymPtY p p = p := by
  have hmp : (1 / 2 : ℝ) • (p + p) = p := by
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hnorm : ‖p - asymPtY‖ = asymDelta := by
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp hp
  rw [arcCapCenter_def, hmp, hnorm, div_self (by norm_num [asymDelta]), one_smul, add_sub_cancel]

private lemma asymSep_lt_arcCapCenter_diag {l : Fin 4} {p q : EuclideanSpace ℝ (Fin 2)}
    (hdm0 : (((1 / 2 : ℝ) • (p + q)) - asymPtY) 0 = quadSign0 l / 4)
    (hdm1 : (((1 / 2 : ℝ) • (p + q)) - asymPtY) 1 = quadSign1 l / 4) :
    asymSep (arcCapCenter asymDelta asymPtY p q) < 1 / 4 := by
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (p + q)
  set r : ℝ := ‖m - asymPtY‖
  have hs0 : quadSign0 l ^ 2 = 1 := quadSign0_sq l
  have hs1 : quadSign1 l ^ 2 = 1 := quadSign1_sq l
  have hr_sq : r ^ 2 = 1 / 8 := by
    rw [show r = ‖m -
      asymPtY‖ from rfl, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hdm0, hdm1]
    nlinarith
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_nonneg with h0 | hpos
    · rw [← h0] at hr_sq; norm_num at hr_sq
    · exact hpos
  have hr_bound : 7 < 20 * r := by nlinarith
  have hs0_ge : -1 ≤ quadSign0 l := by nlinarith [sq_nonneg (quadSign0 l + 1)]
  have hs1_ge : -1 ≤ quadSign1 l := by nlinarith [sq_nonneg (quadSign1 l + 1)]
  have hnum : -(3 * quadSign0 l + 4 * quadSign1 l) ≤ 7 := by linarith
  have hz0 : (arcCapCenter asymDelta asymPtY p q) 0 - 1 = (asymDelta / r) * (quadSign0 l / 4) := by
    rw [arcCapCenter_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, asymPtY_zero]
    rw [hdm0]
    ring
  have hz1 : (arcCapCenter asymDelta asymPtY p q) 1 - 1 = (asymDelta / r) * (quadSign1 l / 4) := by
    rw [arcCapCenter_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, asymPtY_one]
    rw [hdm1]
    ring
  rw [asymSep, hz0, hz1]
  have hval : -(3 / 10 : ℝ) * (asymDelta / r * (quadSign0 l / 4)) -
      (4 / 10 : ℝ) * (asymDelta / r * (quadSign1 l / 4)) =
      -(3 * quadSign0 l + 4 * quadSign1 l) / (80 * r) := by
    simp only [asymDelta]
    field_simp [hr_pos.ne']
    ring
  rw [hval, div_lt_iff₀ (by positivity)]
  linarith

private lemma majorArcCapCenter_notMem_quadMesh {l : Fin 4} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (quadMesh l) ∩ Metric.sphere asymPtY asymDelta)
    (hq : q ∈ frontier (quadMesh l) ∩ Metric.sphere asymPtY asymDelta)
    (hmid : (1 / 2 : ℝ) • (p + q) ≠ asymPtY) :
    majorArcCapCenter asymDelta asymPtY p q ∉ quadMesh l := by
  intro hzE
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (p + q)
  have hc_pos : 0 < asymDelta / ‖m - asymPtY‖ :=
    div_pos (by norm_num [asymDelta]) (norm_pos_iff.mpr (sub_ne_zero.mpr hmid))
  have hm_lin := quadMesh_midpoint_lin hp hq
  have hquad := (mem_quadMesh_iff l (majorArcCapCenter asymDelta asymPtY p q)).mp hzE
  have h0 : (majorArcCapCenter asymDelta asymPtY p q) 0 - 1 =
      -(asymDelta / ‖m - asymPtY‖) * (m 0 - 1) := by
    rw [majorArcCapCenter_def]
    change (asymPtY - (asymDelta / ‖m - asymPtY‖) • (m - asymPtY)) 0 - 1 = _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, asymPtY_zero]
    ring
  have h1 : (majorArcCapCenter asymDelta asymPtY p q) 1 - 1 =
      -(asymDelta / ‖m - asymPtY‖) * (m 1 - 1) := by
    rw [majorArcCapCenter_def]
    change (asymPtY - (asymDelta / ‖m - asymPtY‖) • (m - asymPtY)) 1 - 1 = _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, asymPtY_one]
    ring
  have hsum_nonneg : 0 ≤ quadSign0 l * ((majorArcCapCenter asymDelta asymPtY p q) 0 - 1) +
      quadSign1 l * ((majorArcCapCenter asymDelta asymPtY p q) 1 - 1) :=
    add_nonneg hquad.1 hquad.2.2.1
  rw [h0, h1] at hsum_nonneg
  have hneg : quadSign0 l * (-(asymDelta / ‖m - asymPtY‖) * (m 0 - 1)) +
      quadSign1 l * (-(asymDelta / ‖m - asymPtY‖) * (m 1 - 1)) =
      -(asymDelta / ‖m - asymPtY‖) * (1 / 2) := by
    calc
      quadSign0 l * (-(asymDelta / ‖m - asymPtY‖) * (m 0 - 1)) +
          quadSign1 l * (-(asymDelta / ‖m - asymPtY‖) * (m 1 - 1)) =
          -(asymDelta / ‖m - asymPtY‖) *
            (quadSign0 l * (m 0 - 1) + quadSign1 l * (m 1 - 1)) := by ring
      _ = -(asymDelta / ‖m - asymPtY‖) * (1 / 2) := by rw [hm_lin]
  linarith

private lemma asymSep_lt_of_geometricCapCenters {l : Fin 4}
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ geometricCapCenters quadMesh asymDelta asymPtY l) :
    asymSep z < 1 / 4 := by
  rcases hz with ⟨p, hp, q, hq, hzE, hcases⟩
  rcases hcases with ⟨hmid, rfl | rfl⟩ | ⟨hmid_eq, _, _⟩
  · rcases mem_frontier_quadMesh_inter_sphere_asymPtY hp with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩ <;>
      rcases mem_frontier_quadMesh_inter_sphere_asymPtY hq with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
    · have hpq : p = q := by
        ext i; fin_cases i <;> [exact hp0.trans hq0.symm; exact hp1.trans hq1.symm]
      rw [← hpq, arcCapCenter_eq_self_of_mem_sphere hp.2]
      exact asymSep_lt_of_frontier_quadMesh_inter_sphere hp
    · refine asymSep_lt_arcCapCenter_diag (l := l) ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, asymPtY_zero,
          hp0, hq0]
        ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, asymPtY_one,
          hp1, hq1]
        ring
    · refine asymSep_lt_arcCapCenter_diag (l := l) ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, asymPtY_zero,
          hp0, hq0]
        ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, asymPtY_one,
          hp1, hq1]
        ring
    · have hpq : p = q := by
        ext i; fin_cases i <;> [exact hp0.trans hq0.symm; exact hp1.trans hq1.symm]
      rw [← hpq, arcCapCenter_eq_self_of_mem_sphere hp.2]
      exact asymSep_lt_of_frontier_quadMesh_inter_sphere hp
  · exact (majorArcCapCenter_notMem_quadMesh hp hq hmid hzE).elim
  · exfalso
    have hm_lin := quadMesh_midpoint_lin hp hq
    rw [hmid_eq, asymPtY_zero, asymPtY_one] at hm_lin
    linarith

private lemma asymPtX_notMem_approxCaps_asymPtY :
    asymPtX ∉ approxCapsBall quadMesh (geometricCapCenters quadMesh asymDelta asymPtY)
      asymDelta asymPtY := by
  have hsub :
      approxCapsBall quadMesh (geometricCapCenters quadMesh asymDelta asymPtY)
        asymDelta asymPtY ⊆ {z : EuclideanSpace ℝ (Fin 2) | asymSep z < 1 / 4} := by
    refine convexHull_min ?_ convex_asymSep_lt
    refine union_subset noCaps_asymPtY_subset_asymSep_lt ?_
    intro z hz
    rcases mem_iUnion.mp hz with ⟨l, hl⟩
    exact asymSep_lt_of_geometricCapCenters hl
  intro hx
  have hlt : asymSep asymPtX < 1 / 4 := hsub hx
  simp only [asymSep, asymPtX, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
  norm_num at hlt

private lemma asymPtX_notMem_noCaps_asymPtY :
    asymPtX ∉ noCapsBall quadMesh asymDelta asymPtY :=
  fun hx ↦ asymPtX_notMem_approxCaps_asymPtY
    (noCapsBall_subset_approxCapsBall quadMesh (geometricCapCenters quadMesh asymDelta asymPtY)
      asymDelta asymPtY hx)

/-- Concrete asymmetry witness for the NoCaps ball: there exists a regular finite 2D mesh of four
compact convex unit squares with nonempty pairwise-disjoint interiors covering `[0, 2]²`, a
positive horizon `δ > 0`, and points `x, y` in the base domain such that `y ∈ noCapsBall E δ x`
while `x ∉ noCapsBall E δ y`. -/
theorem exists_noCapsBall_not_symm :
    ∃ (E : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      (∀ l, IsCompact (E l) ∧ Convex ℝ (E l) ∧ (interior (E l)).Nonempty) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (interior (E l₁)) (interior (E l₂))) ∧
      0 < δ ∧ x ∈ (⋃ l, E l) ∧ y ∈ (⋃ l, E l) ∧
      y ∈ noCapsBall E δ x ∧ x ∉ noCapsBall E δ y :=
  ⟨quadMesh, asymDelta, asymPtX, asymPtY, quadMesh_regular, quadMesh_pairwise_disjoint,
    by norm_num [asymDelta], asymPtX_mem_quadMesh, asymPtY_mem_quadMesh,
    asymPtY_mem_noCaps_asymPtX, asymPtX_notMem_noCaps_asymPtY⟩

/-- Concrete asymmetry witness for the ApproxCaps ball with `geometricCapCenters`: there exists a
regular finite 2D mesh of four compact convex unit squares with nonempty pairwise-disjoint
interiors covering `[0, 2]²`, a positive horizon `δ > 0`, and points `x, y` in the base domain
such that `y ∈ approxCapsBall E (geometricCapCenters E δ x) δ x` while
`x ∉ approxCapsBall E (geometricCapCenters E δ y) δ y`. -/
theorem exists_approxCapsBall_not_symm :
    ∃ (E : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      (∀ l, IsCompact (E l) ∧ Convex ℝ (E l) ∧ (interior (E l)).Nonempty) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (interior (E l₁)) (interior (E l₂))) ∧
      0 < δ ∧ x ∈ (⋃ l, E l) ∧ y ∈ (⋃ l, E l) ∧
      y ∈ approxCapsBall E (geometricCapCenters E δ x) δ x ∧
      x ∉ approxCapsBall E (geometricCapCenters E δ y) δ y :=
  ⟨quadMesh, asymDelta, asymPtX, asymPtY, quadMesh_regular, quadMesh_pairwise_disjoint,
    by norm_num [asymDelta], asymPtX_mem_quadMesh, asymPtY_mem_quadMesh,
    noCapsBall_subset_approxCapsBall quadMesh (geometricCapCenters quadMesh asymDelta asymPtX)
      asymDelta asymPtX asymPtY_mem_noCaps_asymPtX,
    asymPtX_notMem_approxCaps_asymPtY⟩

end AsymmetryWitnesses

end Papers.arxiv_2207_03921
