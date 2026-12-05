module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import Papers.arxiv_2206_09510.ConormalCaustics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Euclidean Similarity of Conormal Caustics

Formalization of Section 2.4 (`Corollary \ref{SimCond}`, `\eqref{SimEq}`, ll. 220–228) of
Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's angle of inclination*
(`arXiv:2206.09510v1`), on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- **Similarity predicates (`\eqref{SimEq}`)**:
  `Papers.arxiv_2206_09510.SimEq`,
  `Papers.arxiv_2206_09510.simEq_def`,
  `Papers.arxiv_2206_09510.simEq_iff`,
  `Papers.arxiv_2206_09510.simEq_zero_tilt`,
  `Papers.arxiv_2206_09510.IsCausticSimilarOn`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_def`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_iff`,
  `Papers.arxiv_2206_09510.IsCausticSimilarOn.mono`.
- **Euclidean similarity criterion (`Corollary \ref{SimCond}`)**:
  `Papers.arxiv_2206_09510.simEq_of_isCausticSimilarOn_on`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_of_simEq_of_isOpen_on`,
  `Papers.arxiv_2206_09510.simEq_iff_isCausticSimilarOn_on`,
  `Papers.arxiv_2206_09510.exists_simEq_iff_exists_isCausticSimilarOn_on`,
  `Papers.arxiv_2206_09510.simEq_of_isCausticSimilarOn`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_of_simEq_of_isOpen`,
  `Papers.arxiv_2206_09510.simEq_iff_isCausticSimilarOn`,
  `Papers.arxiv_2206_09510.exists_simEq_iff_exists_isCausticSimilarOn`.
- **Concrete witnesses**:
  `Papers.arxiv_2206_09510.conormalCaustic_circleCurve_zero_tilt`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_circleCurve_zero_tilt`,
  `Papers.arxiv_2206_09510.logSpiralCurve`,
  `Papers.arxiv_2206_09510.logSpiralCurve_def`,
  `Papers.arxiv_2206_09510.logSpiralCurve_apply_zero`,
  `Papers.arxiv_2206_09510.logSpiralCurve_apply_one`,
  `Papers.arxiv_2206_09510.isInclinationParam_logSpiralCurve`,
  `Papers.arxiv_2206_09510.conormalCaustic_logSpiralCurve`,
  `Papers.arxiv_2206_09510.causticRadius_logSpiralCurve`,
  `Papers.arxiv_2206_09510.simEq_logSpiralCurve`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_logSpiralCurve`,
  `Papers.arxiv_2206_09510.conormalCaustic_circleCurve_pi_div_four`,
  `Papers.arxiv_2206_09510.causticRadius_circleCurve_pi_div_four`,
  `Papers.arxiv_2206_09510.simEq_circleCurve_pi_div_four`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_circleCurve_pi_div_four`,
  `Papers.arxiv_2206_09510.isInclinationParam_circleCurve_pi_div_four`.

## Source correspondence

- `main.tex` (Section 2.4, `Corollary \ref{SimCond}`,
  `\eqref{SimEq}`, ll. 220–228):
  - Functional differential equation `\eqref{SimEq}` and geometric similarity predicate:
    `SimEq`, `simEq_zero_tilt`, `IsCausticSimilarOn`, `IsCausticSimilarOn.mono`.
  - Necessity and sufficiency of `\eqref{SimEq}` (`Corollary \ref{SimCond}`, ll. 221–227), both
    on open subsets of an inclination domain `S₀` (`simEq_of_isCausticSimilarOn_on`,
    `isCausticSimilarOn_of_simEq_of_isOpen_on`, `simEq_iff_isCausticSimilarOn_on`,
    `exists_simEq_iff_exists_isCausticSimilarOn_on`) and globally (`simEq_of_isCausticSimilarOn`,
    `isCausticSimilarOn_of_simEq_of_isOpen`, `simEq_iff_isCausticSimilarOn`,
    `exists_simEq_iff_exists_isCausticSimilarOn`).
  - Concrete witnesses for `circleCurve` at `φ = 0` and `φ = π / 4` and `logSpiralCurve` at
    `φ = π / 4`.

## Formalization Notes

None.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Similarity Definitions -/

section SimilarityDefs

/-- Functional differential equation `\eqref{SimEq}` for Euclidean similarity between a plane
curve with signed radius of curvature `R` and its conormal caustic with tilting angle `φ`, scale
factor `a`, rotation angle `β`, and orientation sign `sgn`. -/
def SimEq (R R' φ φ' φ'' : ℝ → ℝ) (a β : ℝ) (sgn : ℤ) (θ : ℝ) : Prop :=
  causticRadius R R' φ φ' φ'' θ = a * R ((sgn : ℝ) * (causticAngle φ θ - β))

/-- Definitional unfolding of `Papers.arxiv_2206_09510.SimEq`. -/
theorem simEq_def (R R' φ φ' φ'' : ℝ → ℝ) (a β : ℝ) (sgn : ℤ) (θ : ℝ) :
    SimEq R R' φ φ' φ'' a β sgn θ =
      (causticRadius R R' φ φ' φ'' θ = a * R ((sgn : ℝ) * (causticAngle φ θ - β))) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.SimEq`. -/
@[simp, grind =]
theorem simEq_iff {R R' φ φ' φ'' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ} {θ : ℝ} :
    SimEq R R' φ φ' φ'' a β sgn θ ↔
      causticRadius R R' φ φ' φ'' θ = a * R ((sgn : ℝ) * (causticAngle φ θ - β)) := by
  rfl

/-- Specialization of `SimEq` to zero tilting angle `φ = 0, φ' = 0, φ'' = 0` (evolutes):
`R' θ = a * R (sgn * (θ + π / 2 - β))`. -/
theorem simEq_zero_tilt {R R' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ} {θ : ℝ} :
    SimEq R R' (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) a β sgn θ ↔
      R' θ = a * R ((sgn : ℝ) * (θ + π / 2 - β)) := by
  rw [simEq_iff, causticRadius_zero_tilt, causticAngle_zero_tilt]

/-- Similarity of a curve `r` and its conormal caustic on a parameter set `S` via scale `a`,
angle shift `β`, and orientation sign `sgn ∈ {1, -1}`. -/
def IsCausticSimilarOn (S : Set ℝ) (r : ℝ → ℝ²) (R φ φ' : ℝ → ℝ) (a β : ℝ) (sgn : ℤ) : Prop :=
  (sgn = 1 ∨ sgn = -1) ∧ ∃ v₀ : ℝ², ∀ θ ∈ S,
    conormalCaustic r R φ φ' θ =
      v₀ + a • similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ θ - β)))

/-- Definitional unfolding of `Papers.arxiv_2206_09510.IsCausticSimilarOn`. -/
theorem isCausticSimilarOn_def (S : Set ℝ) (r : ℝ → ℝ²) (R φ φ' : ℝ → ℝ) (a β : ℝ)
    (sgn : ℤ) :
    IsCausticSimilarOn S r R φ φ' a β sgn =
      ((sgn = 1 ∨ sgn = -1) ∧ ∃ v₀ : ℝ², ∀ θ ∈ S,
        conormalCaustic r R φ φ' θ =
          v₀ + a • similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ θ - β)))) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.IsCausticSimilarOn`. -/
@[simp, grind =]
theorem isCausticSimilarOn_iff {S : Set ℝ} {r : ℝ → ℝ²} {R φ φ' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ} :
    IsCausticSimilarOn S r R φ φ' a β sgn ↔
      (sgn = 1 ∨ sgn = -1) ∧ ∃ v₀ : ℝ², ∀ θ ∈ S,
        conormalCaustic r R φ φ' θ =
          v₀ + a • similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ θ - β))) := by
  rfl

/-- Monotonicity of `IsCausticSimilarOn` under restriction to a subset `S ⊆ T`. -/
theorem IsCausticSimilarOn.mono {S T : Set ℝ} {r : ℝ → ℝ²} {R φ φ' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ}
    (h : IsCausticSimilarOn T r R φ φ' a β sgn) (hST : S ⊆ T) :
    IsCausticSimilarOn S r R φ φ' a β sgn := by
  rcases isCausticSimilarOn_iff.mp h with ⟨hs, v₀, hv₀⟩
  exact isCausticSimilarOn_iff.mpr ⟨hs, v₀, fun θ hθ ↦ hv₀ θ (hST hθ)⟩

end SimilarityDefs

/-! ### Section 2: Similarity Condition (`Corollary \ref{SimCond}`) -/

section SimilarityCondition

private lemma hasDerivAt_similarity_target {r : ℝ → ℝ²} {R φ φ' : ℝ → ℝ} {a β θ : ℝ}
    {sgn : ℤ} (v₀ : ℝ²) (hs : sgn = 1 ∨ sgn = -1)
    (hr : HasDerivAt r (R ((sgn : ℝ) * (causticAngle φ θ - β)) •
      unitTangent ((sgn : ℝ) * (causticAngle φ θ - β))) ((sgn : ℝ) * (causticAngle φ θ - β)))
    (hφ : HasDerivAt φ (φ' θ) θ) :
    HasDerivAt (fun t ↦ v₀ + a • similarityIsometry sgn β
        (r ((sgn : ℝ) * (causticAngle φ t - β))))
      (((1 - φ' θ) * (a * R ((sgn : ℝ) * (causticAngle φ θ - β)))) •
        unitTangent (causticAngle φ θ)) θ := by
  have harg : HasDerivAt (fun t ↦ (sgn : ℝ) * (causticAngle φ t - β))
      ((sgn : ℝ) * (1 - φ' θ)) θ := by
    simpa using (((hasDerivAt_causticAngle hφ).sub_const β).const_mul (sgn : ℝ))
  have hcomp : HasDerivAt (fun t ↦ r ((sgn : ℝ) * (causticAngle φ t - β)))
      (((sgn : ℝ) * (1 - φ' θ)) •
        (R ((sgn : ℝ) * (causticAngle φ θ - β)) •
          unitTangent ((sgn : ℝ) * (causticAngle φ θ - β)))) θ :=
    hr.scomp θ harg
  have hiso : HasDerivAt
      (fun t ↦ similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ t - β))))
      (similarityIsometry sgn β
        (((sgn : ℝ) * (1 - φ' θ)) •
          (R ((sgn : ℝ) * (causticAngle φ θ - β)) •
            unitTangent ((sgn : ℝ) * (causticAngle φ θ - β))))) θ := by
    simpa [Function.comp_def] using
      (similarityIsometry sgn β).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt θ hcomp
  have hfull := (hiso.const_smul a).const_add v₀
  convert hfull using 1
  have hss : (sgn : ℝ) * (sgn : ℝ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [map_smul, map_smul, similarityIsometry_unitTangent hs β (causticAngle φ θ - β),
    sub_add_cancel, smul_smul, smul_smul, smul_smul]
  congr 1
  calc
    (1 - φ' θ) * (a * R ((sgn : ℝ) * (causticAngle φ θ - β)))
      = a * ((sgn : ℝ) * (sgn : ℝ) *
          ((1 - φ' θ) * R ((sgn : ℝ) * (causticAngle φ θ - β)))) := by
          rw [hss]; ring
    _ = a * ((sgn : ℝ) * (1 - φ' θ)) *
          R ((sgn : ℝ) * (causticAngle φ θ - β)) * (sgn : ℝ) := by
          ring

/-- Necessity of `SimEq` on an open subset `S ⊆ S₀` when `r` is parametrized by inclination on an
open domain `S₀` containing both `S` and the shifted angles `sgn * (causticAngle φ θ - β)`. -/
theorem simEq_of_isCausticSimilarOn_on {S S₀ : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ}
    (hS : IsOpen S) (hS₀ : IsOpen S₀) (hsub : S ⊆ S₀)
    (hmaps : ∀ θ ∈ S, (sgn : ℝ) * (causticAngle φ θ - β) ∈ S₀)
    (hr : IsInclinationParamOn S₀ r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1)
    (hsim : IsCausticSimilarOn S r R φ φ' a β sgn) :
    ∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ := by
  rcases isCausticSimilarOn_iff.mp hsim with ⟨hs, v₀, hv₀⟩
  intro θ hθ
  have hnhds : S ∈ 𝓝 θ := hS.mem_nhds hθ
  have hR_at := (hR θ hθ).hasDerivAt hnhds
  have hφ_at := (hφ θ hθ).hasDerivAt hnhds
  have hφ'_at := (hφ' θ hθ).hasDerivAt hnhds
  have hc_at := hasDerivAt_conormalCaustic (hφ'_ne θ hθ) (hr.of_open hS₀ (hsub hθ))
    hR_at hφ_at hφ'_at
  have hg_at := hasDerivAt_similarity_target (a := a) v₀ hs
    (hr.of_open hS₀ (hmaps θ hθ)) hφ_at
  have hev : conormalCaustic r R φ φ' =ᶠ[𝓝 θ]
      fun t ↦ v₀ + a • similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ t - β))) := by
    filter_upwards [hnhds] with t ht
    exact hv₀ t ht
  have heq :
      ((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ) =
        ((1 - φ' θ) * (a * R ((sgn : ℝ) * (causticAngle φ θ - β)))) •
          unitTangent (causticAngle φ θ) :=
    (hc_at.congr_of_eventuallyEq hev.symm).unique hg_at
  have hnorm :
      ‖((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ) -
        ((1 - φ' θ) * (a * R ((sgn : ℝ) * (causticAngle φ θ - β)))) •
          unitTangent (causticAngle φ θ)‖ = 0 := by
    rw [heq, sub_self, norm_zero]
  rw [← sub_smul, norm_smul, norm_unitTangent, mul_one, norm_eq_zero] at hnorm
  have h1m : 1 - φ' θ ≠ 0 := sub_ne_zero.mpr (hφ'_ne θ hθ).symm
  have hdiff : (1 - φ' θ) *
      (causticRadius R R' φ φ' φ'' θ - a * R ((sgn : ℝ) * (causticAngle φ θ - β))) = 0 := by
    linear_combination hnorm
  rcases mul_eq_zero.mp hdiff with hzero | hzero
  · exact absurd hzero h1m
  · exact simEq_iff.mpr (sub_eq_zero.mp hzero)

/-- Sufficiency of `SimEq` on an open preconnected subset `S ⊆ S₀` when `r` is parametrized by
inclination on an open domain `S₀` containing both `S` and `sgn * (causticAngle φ θ - β)`. -/
theorem isCausticSimilarOn_of_simEq_of_isOpen_on {S S₀ : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ}
    (hS : IsOpen S) (hSc : IsPreconnected S) (hS₀ : IsOpen S₀) (hsub : S ⊆ S₀)
    (hmaps : ∀ θ ∈ S, (sgn : ℝ) * (causticAngle φ θ - β) ∈ S₀)
    (hs : sgn = 1 ∨ sgn = -1) (hr : IsInclinationParamOn S₀ r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1)
    (hsim : ∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ) :
    IsCausticSimilarOn S r R φ φ' a β sgn := by
  refine isCausticSimilarOn_iff.mpr ⟨hs, ?_⟩
  by_cases hne : S.Nonempty
  · rcases hne with ⟨θ₂, hθ₂⟩
    let v₀ : ℝ² := conormalCaustic r R φ φ' θ₂ -
      a • similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ θ₂ - β)))
    let g : ℝ → ℝ² :=
      fun t ↦ v₀ + a • similarityIsometry sgn β (r ((sgn : ℝ) * (causticAngle φ t - β)))
    have hderiv : ∀ θ ∈ S, HasDerivAt (conormalCaustic r R φ φ')
        (((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ)) θ ∧
        HasDerivAt g (((1 - φ' θ) * (a * R ((sgn : ℝ) * (causticAngle φ θ - β)))) •
          unitTangent (causticAngle φ θ)) θ := by
      intro θ hθ
      have hnhds : S ∈ 𝓝 θ := hS.mem_nhds hθ
      exact ⟨hasDerivAt_conormalCaustic (hφ'_ne θ hθ) (hr.of_open hS₀ (hsub hθ))
          ((hR θ hθ).hasDerivAt hnhds) ((hφ θ hθ).hasDerivAt hnhds) ((hφ' θ hθ).hasDerivAt hnhds),
        hasDerivAt_similarity_target v₀ hs (hr.of_open hS₀ (hmaps θ hθ))
          ((hφ θ hθ).hasDerivAt hnhds)⟩
    have hdf : DifferentiableOn ℝ (conormalCaustic r R φ φ') S :=
      fun θ hθ ↦ (hderiv θ hθ).1.differentiableAt.differentiableWithinAt
    have hdg : DifferentiableOn ℝ g S :=
      fun θ hθ ↦ (hderiv θ hθ).2.differentiableAt.differentiableWithinAt
    have hdeq : S.EqOn (deriv (conormalCaustic r R φ φ')) (deriv g) := fun θ hθ ↦ by
      rw [(hderiv θ hθ).1.deriv, (hderiv θ hθ).2.deriv, simEq_iff.mp (hsim θ hθ)]
    have h0 : conormalCaustic r R φ φ' θ₂ = g θ₂ := by
      dsimp only [g, v₀]
      abel
    exact ⟨v₀, fun θ hθ ↦ IsOpen.eqOn_of_deriv_eq hS hSc hdf hdg hdeq hθ₂ h0 hθ⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun θ hθ ↦ (hne ▸ hθ).elim⟩

/-- Equivalence between `SimEq` and `IsCausticSimilarOn` on an open preconnected subset `S ⊆ S₀`
of an open inclination domain `S₀`. -/
theorem simEq_iff_isCausticSimilarOn_on {S S₀ : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ}
    (hS : IsOpen S) (hSc : IsPreconnected S) (hS₀ : IsOpen S₀) (hsub : S ⊆ S₀)
    (hmaps : ∀ θ ∈ S, (sgn : ℝ) * (causticAngle φ θ - β) ∈ S₀)
    (hs : sgn = 1 ∨ sgn = -1) (hr : IsInclinationParamOn S₀ r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1) :
    (∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ) ↔
      IsCausticSimilarOn S r R φ φ' a β sgn :=
  ⟨isCausticSimilarOn_of_simEq_of_isOpen_on hS hSc hS₀ hsub hmaps hs hr hR hφ hφ' hφ'_ne,
    simEq_of_isCausticSimilarOn_on hS hS₀ hsub hmaps hr hR hφ hφ' hφ'_ne⟩

/-- Existential similarity criterion (`Corollary \ref{SimCond}`) on an open preconnected subset
`S ⊆ S₀` of an open inclination domain `S₀`. -/
theorem exists_simEq_iff_exists_isCausticSimilarOn_on {S S₀ : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ}
    (hS : IsOpen S) (hSc : IsPreconnected S) (hS₀ : IsOpen S₀) (hsub : S ⊆ S₀)
    (hr : IsInclinationParamOn S₀ r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1) :
    (∃ (a β : ℝ) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
      (∀ θ ∈ S, (sgn : ℝ) * (causticAngle φ θ - β) ∈ S₀) ∧
      ∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ) ↔
      ∃ (a β : ℝ) (sgn : ℤ), (∀ θ ∈ S, (sgn : ℝ) * (causticAngle φ θ - β) ∈ S₀) ∧
        IsCausticSimilarOn S r R φ φ' a β sgn := by
  constructor
  · rintro ⟨a, β, sgn, hs, hmaps, h⟩
    exact ⟨a, β, sgn, hmaps,
      isCausticSimilarOn_of_simEq_of_isOpen_on hS hSc hS₀ hsub hmaps hs hr hR hφ hφ' hφ'_ne h⟩
  · rintro ⟨a, β, sgn, hmaps, h⟩
    have hs : sgn = 1 ∨ sgn = -1 := (isCausticSimilarOn_iff.mp h).1
    exact ⟨a, β, sgn, hs, hmaps,
      simEq_of_isCausticSimilarOn_on hS hS₀ hsub hmaps hr hR hφ hφ' hφ'_ne h⟩

/-- Necessity of `SimEq` on an open set `S` when `IsCausticSimilarOn S r R φ φ' a β sgn` holds
and `r` is globally parametrized by inclination with `φ' θ ≠ 1` on `S`. -/
theorem simEq_of_isCausticSimilarOn {S : Set ℝ} {r : ℝ → ℝ²} {R R' φ φ' φ'' : ℝ → ℝ}
    {a β : ℝ} {sgn : ℤ}
    (hS : IsOpen S) (hr : IsInclinationParam r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1)
    (hsim : IsCausticSimilarOn S r R φ φ' a β sgn) :
    ∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ :=
  simEq_of_isCausticSimilarOn_on hS isOpen_univ (Set.subset_univ S)
    (fun _ _ ↦ Set.mem_univ _) (hr.on Set.univ) hR hφ hφ' hφ'_ne hsim

/-- Sufficiency of `SimEq` on any open preconnected set `S` (such as an open interval): if
`SimEq` holds on `S` and `r` is globally parametrized by inclination with `φ' θ ≠ 1`, then
`IsCausticSimilarOn S r R φ φ' a β sgn`. -/
theorem isCausticSimilarOn_of_simEq_of_isOpen {S : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ}
    (hS : IsOpen S) (hSc : IsPreconnected S)
    (hs : sgn = 1 ∨ sgn = -1) (hr : IsInclinationParam r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1)
    (hsim : ∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ) :
    IsCausticSimilarOn S r R φ φ' a β sgn :=
  isCausticSimilarOn_of_simEq_of_isOpen_on hS hSc isOpen_univ (Set.subset_univ S)
    (fun _ _ ↦ Set.mem_univ _) hs (hr.on Set.univ) hR hφ hφ' hφ'_ne hsim

/-- Equivalence between `SimEq` and `IsCausticSimilarOn` on any open preconnected set `S`
when `r` is globally parametrized by inclination with `φ' θ ≠ 1`. -/
theorem simEq_iff_isCausticSimilarOn {S : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ} {a β : ℝ} {sgn : ℤ}
    (hS : IsOpen S) (hSc : IsPreconnected S)
    (hs : sgn = 1 ∨ sgn = -1) (hr : IsInclinationParam r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1) :
    (∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ) ↔
      IsCausticSimilarOn S r R φ φ' a β sgn :=
  ⟨isCausticSimilarOn_of_simEq_of_isOpen hS hSc hs hr hR hφ hφ' hφ'_ne,
    simEq_of_isCausticSimilarOn hS hr hR hφ hφ' hφ'_ne⟩

/-- Global existential similarity criterion (`Corollary \ref{SimCond}`) on any open preconnected
set `S`. -/
theorem exists_simEq_iff_exists_isCausticSimilarOn {S : Set ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ}
    (hS : IsOpen S) (hSc : IsPreconnected S) (hr : IsInclinationParam r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1) :
    (∃ (a β : ℝ) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
      ∀ θ ∈ S, SimEq R R' φ φ' φ'' a β sgn θ) ↔
      ∃ (a β : ℝ) (sgn : ℤ), IsCausticSimilarOn S r R φ φ' a β sgn := by
  constructor
  · rintro ⟨a, β, sgn, hs, h⟩
    exact ⟨a, β, sgn, isCausticSimilarOn_of_simEq_of_isOpen hS hSc hs hr hR hφ hφ' hφ'_ne h⟩
  · rintro ⟨a, β, sgn, h⟩
    have hs : sgn = 1 ∨ sgn = -1 := (isCausticSimilarOn_iff.mp h).1
    exact ⟨a, β, sgn, hs, simEq_of_isCausticSimilarOn hS hr hR hφ hφ' hφ'_ne h⟩

end SimilarityCondition

/-! ### Section 3: Concrete Witnesses -/

section Witnesses

/-- Normal caustic (`φ = 0`) of the unit circle `circleCurve 1` collapses to `0`. -/
theorem conormalCaustic_circleCurve_zero_tilt (θ : ℝ) :
    conormalCaustic (circleCurve 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) θ = 0 := by
  rw [conormalCaustic_zero_tilt_at rfl rfl, evoluteCurve_circleCurve]

/-- The normal caustic (`φ = 0`) of `circleCurve 1` is degenerately similar (`a = 0`) on `ℝ`. -/
theorem isCausticSimilarOn_circleCurve_zero_tilt :
    IsCausticSimilarOn Set.univ (circleCurve 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 0 0 1 := by
  refine isCausticSimilarOn_iff.mpr ⟨Or.inl rfl, 0, fun θ _ ↦ ?_⟩
  rw [conormalCaustic_circleCurve_zero_tilt, zero_smul, add_zero]

/-- Logarithmic spiral with inclination equation `R(θ) = Real.exp (-θ)`:
`r(θ) = (exp (-θ) * (sin θ - cos θ) / 2, -exp (-θ) * (sin θ + cos θ) / 2)`. -/
noncomputable def logSpiralCurve (θ : ℝ) : ℝ² :=
  WithLp.toLp 2
    ![Real.exp (-θ) * (Real.sin θ - Real.cos θ) / 2,
      -Real.exp (-θ) * (Real.sin θ + Real.cos θ) / 2]

/-- Definitional unfolding of `Papers.arxiv_2206_09510.logSpiralCurve`. -/
theorem logSpiralCurve_def (θ : ℝ) :
    logSpiralCurve θ = WithLp.toLp 2
      ![Real.exp (-θ) * (Real.sin θ - Real.cos θ) / 2,
        -Real.exp (-θ) * (Real.sin θ + Real.cos θ) / 2] := by
  rfl

@[simp, grind =]
theorem logSpiralCurve_apply_zero (θ : ℝ) :
    logSpiralCurve θ 0 = Real.exp (-θ) * (Real.sin θ - Real.cos θ) / 2 := by
  simp [logSpiralCurve_def]

@[simp, grind =]
theorem logSpiralCurve_apply_one (θ : ℝ) :
    logSpiralCurve θ 1 = -Real.exp (-θ) * (Real.sin θ + Real.cos θ) / 2 := by
  simp [logSpiralCurve_def]

/-- `logSpiralCurve` is parametrized by inclination with `R(θ) = Real.exp (-θ)`. -/
theorem isInclinationParam_logSpiralCurve :
    IsInclinationParam logSpiralCurve (fun θ ↦ Real.exp (-θ)) := by
  rw [isInclinationParam_iff]
  intro θ
  have hfun : logSpiralCurve =
      fun s ↦ (-(Real.exp (-s) / 2)) • (unitTangent s + unitNormal s) := by
    ext s i; fin_cases i <;> simp [logSpiralCurve_def] <;> ring
  rw [hfun]
  have hexp : HasDerivAt (fun s ↦ -(Real.exp (-s) / 2)) (Real.exp (-θ) / 2) θ := by
    have hd := (((Real.hasDerivAt_exp (-θ)).comp θ (hasDerivAt_id θ).neg).div_const 2).neg
    convert hd using 1
    · ext s; simp
    · ring
  have hvec : HasDerivAt (fun s ↦ unitTangent s + unitNormal s)
      (unitNormal θ + (-unitTangent θ)) θ :=
    (hasDerivAt_unitTangent θ).add (hasDerivAt_unitNormal θ)
  convert hexp.smul hvec using 1
  module

/-- Constant-tilt conormal caustic (`φ = π / 4`) of `logSpiralCurve` collapses to the origin `0`.
-/
theorem conormalCaustic_logSpiralCurve (θ : ℝ) :
    conormalCaustic logSpiralCurve (fun s ↦ Real.exp (-s)) (fun _ ↦ π / 4) (fun _ ↦ 0) θ =
      0 := by
  rw [conormalCaustic_apply]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · simp [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination -Real.exp (-θ) * (Real.sin θ - Real.cos θ) * hsq / 4
  · simp [Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination Real.exp (-θ) * (Real.sin θ + Real.cos θ) * hsq / 4

/-- The conormal caustic radius of `logSpiralCurve` at constant tilt `φ = π / 4` vanishes
identically. -/
theorem causticRadius_logSpiralCurve (θ : ℝ) :
    causticRadius (fun s ↦ Real.exp (-s)) (fun s ↦ -Real.exp (-s))
      (fun _ ↦ π / 4) (fun _ ↦ 0) (fun _ ↦ 0) θ = 0 := by
  rw [causticRadius_apply, Real.sin_pi_div_four, Real.cos_pi_div_four]
  ring

/-- `logSpiralCurve` satisfies `SimEq` at `φ = π / 4` with scale `a = 0`. -/
theorem simEq_logSpiralCurve (θ : ℝ) :
    SimEq (fun s ↦ Real.exp (-s)) (fun s ↦ -Real.exp (-s))
      (fun _ ↦ π / 4) (fun _ ↦ 0) (fun _ ↦ 0) 0 0 1 θ := by
  rw [simEq_iff, causticRadius_logSpiralCurve, zero_mul]

/-- The constant-tilt (`φ = π / 4`) caustic of `logSpiralCurve` collapses to a point (`a = 0`).
-/
theorem isCausticSimilarOn_logSpiralCurve :
    IsCausticSimilarOn Set.univ logSpiralCurve (fun s ↦ Real.exp (-s))
      (fun _ ↦ π / 4) (fun _ ↦ 0) 0 0 1 := by
  refine isCausticSimilarOn_iff.mpr ⟨Or.inl rfl, 0, fun θ _ ↦ ?_⟩
  rw [conormalCaustic_logSpiralCurve, zero_smul, add_zero]

/-- Constant-tilt conormal caustic (`φ = π / 4`) of `circleCurve 1` is a concentric circle scaled
by `sin (π / 4)`. -/
theorem conormalCaustic_circleCurve_pi_div_four (θ : ℝ) :
    conormalCaustic (circleCurve 1) (fun _ ↦ 1) (fun _ ↦ π / 4) (fun _ ↦ 0) θ =
      Real.sin (π / 4) • circleCurve 1 (causticAngle (fun _ ↦ π / 4) θ) := by
  rw [conormalCaustic_apply, causticAngle_apply]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hang : θ + π / 2 - π / 4 = (θ - π / 4) + π / 2 := by ring
  ext i; fin_cases i
  · simp [hang, Real.sin_add_pi_div_two, Real.sin_sub, Real.cos_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination -Real.sin θ * hsq / 2
  · simp [hang, Real.cos_add_pi_div_two, Real.sin_sub, Real.cos_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination Real.cos θ * hsq / 2

/-- Caustic radius of `circleCurve 1` at constant tilt `φ = π / 4` equals `sin (π / 4)`. -/
theorem causticRadius_circleCurve_pi_div_four (θ : ℝ) :
    causticRadius (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ π / 4) (fun _ ↦ 0) (fun _ ↦ 0) θ =
      Real.sin (π / 4) := by
  rw [causticRadius_apply]
  simp

/-- `circleCurve 1` satisfies `SimEq` at `φ = π / 4` with scale `a = sin (π / 4)`. -/
theorem simEq_circleCurve_pi_div_four (θ : ℝ) :
    SimEq (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ π / 4) (fun _ ↦ 0) (fun _ ↦ 0)
      (Real.sin (π / 4)) 0 1 θ := by
  rw [simEq_iff, causticRadius_circleCurve_pi_div_four, mul_one]

/-- The constant-tilt (`φ = π / 4`) caustic of `circleCurve 1` is similar to `circleCurve 1`
with scale factor `a = sin (π / 4)`. -/
theorem isCausticSimilarOn_circleCurve_pi_div_four :
    IsCausticSimilarOn Set.univ (circleCurve 1) (fun _ ↦ 1) (fun _ ↦ π / 4) (fun _ ↦ 0)
      (Real.sin (π / 4)) 0 1 := by
  refine isCausticSimilarOn_iff.mpr ⟨Or.inl rfl, 0, fun θ _ ↦ ?_⟩
  rw [conormalCaustic_circleCurve_pi_div_four, similarityIsometry_one]
  simp

/-- The reparametrized constant-tilt (`φ = π / 4`) caustic of `circleCurve 1` is parametrized by
inclination with constant radius `sin (π / 4)`. -/
theorem isInclinationParam_circleCurve_pi_div_four :
    IsInclinationParam
      (conormalCaustic (circleCurve 1) (fun _ ↦ 1) (fun _ ↦ π / 4) (fun _ ↦ 0) ∘
        fun θ₁ ↦ θ₁ - π / 4)
      (fun _ ↦ Real.sin (π / 4)) := by
  have hc := caustic_inclination_param (θOfθ₁ := fun θ₁ ↦ θ₁ - π / 4)
    (isInclinationParam_circleCurve 1)
    (fun θ ↦ hasDerivAt_const θ 1) (fun θ ↦ hasDerivAt_const θ (π / 4))
    (fun θ ↦ hasDerivAt_const θ 0) (fun _ ↦ zero_ne_one)
    (fun θ₁ ↦ by rw [causticAngle_apply]; ring)
    (differentiable_id.sub_const (π / 4))
  convert hc using 2 with θ₁
  exact (causticRadius_circleCurve_pi_div_four (θ₁ - π / 4)).symm

end Witnesses

end Papers.arxiv_2206_09510
