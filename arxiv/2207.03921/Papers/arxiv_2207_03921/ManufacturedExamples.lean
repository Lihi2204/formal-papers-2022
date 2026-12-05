module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Analytical Manufactured-Solution Benchmarks for Nonlocal FEM

This module formalizes the two polar-coordinate analytical manufactured-solution benchmarks from
Sections 3.1 and 3.2 of Manuel Klar, Christian Vollmann, and Volker Schulz,
*`nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion and Mechanics*
(`arXiv:2207.03921v1`):

1. **Truncated fractional-type diffusion** (Section 3.1, eqs. (23)–(25)): direct local Laplacian
   verification, exact polar-annulus integral, and Cauchy principal-value limit for the
   manufactured solution `u(x) = x₀² x₁ + x₁²` and for arbitrary cubic polynomials on
   `EuclideanSpace ℝ (Fin 2)`.
2. **Bond-based peridynamics** (Section 3.2, eqs. (26)–(28)): kernel symmetry, parity, positive
   semidefiniteness, direct local Navier operator verification, and exact integral evaluation on
   `Metric.closedBall x δ` for the manufactured displacement `u(x) = (x₁², x₀² x₁)`.

(The Section 3.3 infinity-ball diffusion benchmark and asymptotic local limit reside in
`Papers.«arxiv-2207.03921».InfinityBallLimit`.)

## Main declarations

- **Truncated fractional-type diffusion**:
  - `Papers.«arxiv-2207.03921».fracScalingConst`, `Papers.«arxiv-2207.03921».fracKernel`,
    `Papers.«arxiv-2207.03921».fracDiffManufacturedSol`, `Papers.«arxiv-2207.03921».fracDiffRhs`.
  - `Papers.«arxiv-2207.03921».neg_laplacian_fracDiffManufacturedSol_eq_rhs`,
    `Papers.«arxiv-2207.03921».integral_fracKernel_annulus_cubic`,
    `Papers.«arxiv-2207.03921».integral_fracKernel_annulus_manufacturedSol`,
    `Papers.«arxiv-2207.03921».tendsto_fracDiff_manufacturedSol_eq_half`,
    `Papers.«arxiv-2207.03921».fracDiff_limit_ne_rhs_of_mem_unitHalfSquare`,
    `Papers.«arxiv-2207.03921».tendsto_two_mul_fracDiff_manufacturedSol`,
    `Papers.«arxiv-2207.03921».tendsto_two_mul_fracDiff_cubic`.
- **Bond-based peridynamics**:
  - `Papers.«arxiv-2207.03921».peridynamicScalingConst`,
    `Papers.«arxiv-2207.03921».peridynamicTensor`,
    `Papers.«arxiv-2207.03921».peridynamicKernel`,
    `Papers.«arxiv-2207.03921».peridynamicManufacturedSol`,
    `Papers.«arxiv-2207.03921».peridynamicRhs`.
  - `Papers.«arxiv-2207.03921».peridynamicTensor_isSymm`,
    `Papers.«arxiv-2207.03921».peridynamicTensor_neg`,
    `Papers.«arxiv-2207.03921».dotProduct_peridynamicTensor_mulVec_nonneg`,
    `Papers.«arxiv-2207.03921».neg_navierOp_peridynamicManufacturedSol_eq_rhs`,
    `Papers.«arxiv-2207.03921».integral_peridynamic_manufacturedSol_eq_half`,
    `Papers.«arxiv-2207.03921».integral_peridynamic_manufacturedSol_ne_rhs_of_mem_unitHalfSquare`,
    `Papers.«arxiv-2207.03921».two_mul_integral_peridynamic_manufacturedSol`.

## Source correspondence

Formalizes Sections 3.1–3.2 (`\label{sec:numerics}`) of Klar, Vollmann, and Schulz
(`arXiv:2207.03921v1`):
- Section 3.1 (`\label{def:fractional-scaling}`, `\label{op:truncatedFractional}`, eqs. (23)–(25)):
  `fracScalingConst`, `fracKernel`, `fracDiffManufacturedSol`, `fracDiffRhs`,
  `neg_laplacian_fracDiffManufacturedSol_eq_rhs`,
  `integral_fracKernel_annulus_cubic`,
  `integral_fracKernel_annulus_manufacturedSol`,
  `tendsto_fracDiff_manufacturedSol_eq_half`,
  `fracDiff_limit_ne_rhs_of_mem_unitHalfSquare`,
  `tendsto_two_mul_fracDiff_manufacturedSol`,
  `tendsto_two_mul_fracDiff_cubic`.
- Section 3.2 (`\label{ker:peridynamics}`, `\label{op:peridynamics}`, eqs. (26)–(28)):
  `peridynamicScalingConst`, `peridynamicTensor`, `peridynamicKernel`,
  `peridynamicManufacturedSol`, `peridynamicRhs`,
  `peridynamicTensor_isSymm`, `peridynamicTensor_neg`,
  `dotProduct_peridynamicTensor_mulVec_nonneg`,
  `neg_navierOp_peridynamicManufacturedSol_eq_rhs`,
  `integral_peridynamic_manufacturedSol_eq_half`,
  `integral_peridynamic_manufacturedSol_ne_rhs_of_mem_unitHalfSquare`,
  `two_mul_integral_peridynamic_manufacturedSol`.

## Formalization notes

In `arXiv:2207.03921v1`, the general strong nonlocal operator in eq. (4) (`\label{def:strongL}`)
carries a leading factor of `2`, whereas the concrete example operators written in eqs. (25)
(`\label{op:truncatedFractional}`), (27) (`\label{op:peridynamics}`), and (29)
(`\label{op:infinity}`) omit that factor of `2` while keeping scaling constants calibrated to
eq. (4). Consequently, the unscaled expressions in eqs. (25) and (27) evaluate to `1 / 2` times
the stated local right-hand sides (`tendsto_fracDiff_manufacturedSol_eq_half`,
`integral_peridynamic_manufacturedSol_eq_half`) and differ from `f` on `Ω = (0, 1/2)²`
(`fracDiff_limit_ne_rhs_of_mem_unitHalfSquare`,
`integral_peridynamic_manufacturedSol_ne_rhs_of_mem_unitHalfSquare`), while restoring the factor
of `2` from eq. (4) recovers the stated right-hand sides
(`tendsto_two_mul_fracDiff_manufacturedSol`, `two_mul_integral_peridynamic_manufacturedSol`).
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open Filter MeasureTheory Set
open scoped Topology

/-! ### Common 2D coordinate, translation, and polar-coordinate helpers -/

private noncomputable def euclidFin2Prod : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma euclidFin2Prod_apply (z : EuclideanSpace ℝ (Fin 2)) :
    euclidFin2Prod z = (z 0, z 1) := rfl

private lemma euclidFin2Prod_symm_apply (p : ℝ × ℝ) :
    euclidFin2Prod.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_euclidFin2Prod :
    MeasurePreserving euclidFin2Prod volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma norm_euclidFin2Prod_symm (p : ℝ × ℝ) :
    ‖euclidFin2Prod.symm p‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    euclidFin2Prod_symm_apply]
  simp

private lemma norm_polar_vec (r θ : ℝ) :
    ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = |r| := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [hsq, Real.sqrt_sq_eq_abs]

private lemma norm_polar_vec_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [norm_polar_vec, abs_of_nonneg hr]

private lemma sqrt_polar_sq {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
  have h0 := norm_polar_vec_of_nonneg hr θ
  rw [← euclidFin2Prod_symm_apply (r * Real.cos θ, r * Real.sin θ),
    norm_euclidFin2Prod_symm] at h0
  exact h0

private lemma euclid_norm_polar (p : ℝ × ℝ) (hp : 0 < p.1) :
    ‖euclidFin2Prod.symm (polarCoord.symm p)‖ = p.1 := by
  rw [euclidFin2Prod_symm_apply, polarCoord_symm_apply]
  exact norm_polar_vec_of_nonneg hp.le p.2

private lemma volume_preserving_sub_left (x : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ x - y) volume volume := by
  have h1 : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ x + y) volume volume :=
    MeasureTheory.measurePreserving_add_left volume x
  have h2 : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving
  change MeasurePreserving (fun y ↦ x + -y) volume volume
  exact h1.comp h2

private lemma setIntegral_sub_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : EuclideanSpace ℝ (Fin 2)) (s : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ y in s, f (x - y) = ∫ z in (fun y ↦ x - y) ⁻¹' s, f z := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ x - y
      invFun := fun z ↦ x - z
      left_inv := fun y ↦ sub_sub_cancel x y
      right_inv := fun z ↦ sub_sub_cancel x z
      measurable_toFun := measurable_const_sub x
      measurable_invFun := measurable_const_sub x }
  have hmp : MeasurePreserving e volume volume := volume_preserving_sub_left x
  have hpre : e ⁻¹' ((fun y ↦ x - y) ⁻¹' s) = s := by
    ext y
    simp [e]
  have hres := hmp.setIntegral_preimage_emb e.measurableEmbedding f ((fun y ↦ x - y) ⁻¹' s)
  rw [hpre] at hres
  exact hres

private lemma setIntegral_euclid_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ z in euclidFin2Prod ⁻¹' s, f z =
      ∫ p in polarCoord.target ∩ (polarCoord.symm ⁻¹' s),
        p.1 • f (euclidFin2Prod.symm (polarCoord.symm p)) := by
  have hprod : ∫ z in euclidFin2Prod ⁻¹' s, f z =
      ∫ q in s, f (euclidFin2Prod.symm q) := by
    have h1 := volume_preserving_euclidFin2Prod.setIntegral_preimage_emb
      euclidFin2Prod.measurableEmbedding (fun q ↦ f (euclidFin2Prod.symm q)) s
    simpa [euclidFin2Prod.symm_apply_apply] using h1
  have hpre_meas : MeasurableSet (polarCoord.symm ⁻¹' s) :=
    continuous_polarCoord_symm.measurable hs
  rw [hprod, ← integral_indicator hs, ← integral_comp_polarCoord_symm]
  have hind : ∀ p : ℝ × ℝ,
      p.1 • s.indicator (fun q ↦ f (euclidFin2Prod.symm q)) (polarCoord.symm p) =
        (polarCoord.symm ⁻¹' s).indicator
          (fun p ↦ p.1 • f (euclidFin2Prod.symm (polarCoord.symm p))) p := by
    intro p
    by_cases hmem : polarCoord.symm p ∈ s
    · have hmem2 : p ∈ polarCoord.symm ⁻¹' s := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · have hmem2 : p ∉ polarCoord.symm ⁻¹' s := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2, smul_zero]
  simp_rw [hind, setIntegral_indicator hpre_meas]

private lemma setIntegral_annulus_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε < δ)
    (x : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E)
    (hf_int : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • f (euclidFin2Prod.symm (polarCoord.symm p)))
      (Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume) :
    ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε, f (x - y) =
      ∫ r in ε..δ, ∫ θ in (-Real.pi)..Real.pi,
        r • f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | ε < √(q.1 ^ 2 + q.2 ^ 2) ∧ √(q.1 ^ 2 + q.2 ^ 2) ≤ δ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) := by fun_prop
    exact (isOpen_lt continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet
  have hpre : (fun y ↦ x - y) ⁻¹' (Metric.closedBall x δ \ Metric.closedBall x ε) =
      euclidFin2Prod ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm,
      not_le, euclidFin2Prod_apply, Set.mem_ofPred_eq, S]
    have hnorm : ‖y‖ = √((y 0) ^ 2 + (y 1) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsub : ‖(x - y) - x‖ = ‖y‖ := by rw [sub_sub_cancel_left, norm_neg]
    rw [hsub, hnorm, and_comm]
  rw [setIntegral_sub_left_eq_self, hpre, setIntegral_euclid_eq_polar S hS_meas f]
  have hset_eq : polarCoord.target ∩ (polarCoord.symm ⁻¹' S) =
      Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩
    simp only [Set.mem_inter_iff, polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo,
      Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq, S, polarCoord_symm_apply]
    constructor
    · rintro ⟨⟨hr0, hθ⟩, hr1, hr2⟩
      rw [sqrt_polar_sq hr0.le θ] at hr1 hr2; exact ⟨⟨hr1, hr2⟩, hθ⟩
    · rintro ⟨⟨hr1, hr2⟩, hθ⟩
      have hr0 : 0 < r := lt_of_le_of_lt hε hr1
      refine ⟨⟨hr0, hθ⟩, ?_⟩; rw [sqrt_polar_sq hr0.le θ]; exact ⟨hr1, hr2⟩
  rw [hset_eq]
  have hf_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • f (euclidFin2Prod.symm (polarCoord.symm p)))
      (Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hf_int
  rw [Measure.volume_eq_prod, setIntegral_prod _ hf_prod, intervalIntegral.integral_of_le hεδ.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  simp [euclidFin2Prod_symm_apply, polarCoord_symm_apply]

private lemma setIntegral_closedBall_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E)
    (hf_int : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • f (euclidFin2Prod.symm (polarCoord.symm p)))
      (Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume) :
    ∫ y in Metric.closedBall x δ, f (x - y) =
      ∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi,
        r • f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | √(q.1 ^ 2 + q.2 ^ 2) ≤ δ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) := by fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hpre : (fun y ↦ x - y) ⁻¹' Metric.closedBall x δ = euclidFin2Prod ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      euclidFin2Prod_apply, Set.mem_ofPred_eq, S]
    have hnorm : ‖y‖ = √((y 0) ^ 2 + (y 1) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsub : ‖(x - y) - x‖ = ‖y‖ := by rw [sub_sub_cancel_left, norm_neg]
    rw [hsub, hnorm]
  rw [setIntegral_sub_left_eq_self, hpre, setIntegral_euclid_eq_polar S hS_meas f]
  have hset_eq : polarCoord.target ∩ (polarCoord.symm ⁻¹' S) =
      Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩
    simp only [Set.mem_inter_iff, polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo,
      Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq, S, polarCoord_symm_apply]
    constructor
    · rintro ⟨⟨hr0, hθ⟩, hr2⟩
      rw [sqrt_polar_sq hr0.le θ] at hr2; exact ⟨⟨hr0, hr2⟩, hθ⟩
    · rintro ⟨⟨hr0, hr2⟩, hθ⟩
      refine ⟨⟨hr0, hθ⟩, ?_⟩; rw [sqrt_polar_sq hr0.le θ]; exact hr2
  rw [hset_eq]
  have hf_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • f (euclidFin2Prod.symm (polarCoord.symm p)))
      (Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hf_int
  rw [Measure.volume_eq_prod, setIntegral_prod _ hf_prod, intervalIntegral.integral_of_le hδ.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  simp [euclidFin2Prod_symm_apply, polarCoord_symm_apply]

/-! ### 1. Truncated Fractional-Type Diffusion (Section 3.1, eqs. (23)–(25)) -/

/-- Scaling constant `c_{s,δ} = (2 - 2s) / (π δ^{2 - 2s})` for the truncated fractional
diffusion kernel in 2D. -/
noncomputable def fracScalingConst (s δ : ℝ) : ℝ :=
  (2 - 2 * s) / (Real.pi * δ ^ (2 - 2 * s))

lemma fracScalingConst_def (s δ : ℝ) :
    fracScalingConst s δ = (2 - 2 * s) / (Real.pi * δ ^ (2 - 2 * s)) := rfl

/-- Translationally invariant and symmetric truncated fractional diffusion kernel
`γ^s_δ(x, y) = c_{s,δ} / ‖x - y‖^{2 + 2s}` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fracKernel (s δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fracScalingConst s δ / ‖x - y‖ ^ (2 + 2 * s)

lemma fracKernel_def (s δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    fracKernel s δ x y = fracScalingConst s δ / ‖x - y‖ ^ (2 + 2 * s) := rfl

/-- Manufactured solution `u(x) = x₀² x₁ + x₁²` for Section 3.1. -/
def fracDiffManufacturedSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 * x 1 + (x 1) ^ 2

lemma fracDiffManufacturedSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    fracDiffManufacturedSol x = (x 0) ^ 2 * x 1 + (x 1) ^ 2 := rfl

/-- Right-hand side `f(x) = -Δu(x) = -2(x₁ + 1)` for Section 3.1. -/
def fracDiffRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * (x 1 + 1)

lemma fracDiffRhs_def (x : EuclideanSpace ℝ (Fin 2)) :
    fracDiffRhs x = -2 * (x 1 + 1) := rfl

/-- The negative local Laplacian of `fracDiffManufacturedSol`, evaluated via second partial
derivatives along the two coordinate slices, equals `fracDiffRhs`. -/
theorem neg_laplacian_fracDiffManufacturedSol_eq_rhs (x : EuclideanSpace ℝ (Fin 2)) :
    -(deriv (deriv (fun t : ℝ ↦ fracDiffManufacturedSol (WithLp.toLp 2 ![t, x 1]))) (x 0) +
      deriv (deriv (fun t : ℝ ↦ fracDiffManufacturedSol (WithLp.toLp 2 ![x 0, t]))) (x 1)) =
      fracDiffRhs x := by
  have h0_fun : (fun t : ℝ ↦ fracDiffManufacturedSol (WithLp.toLp 2 ![t, x 1])) =
      fun t : ℝ ↦ t ^ 2 * x 1 + (x 1) ^ 2 := by
    funext t
    simp [fracDiffManufacturedSol_def]
  have h0_d1 : deriv (fun t : ℝ ↦ t ^ 2 * x 1 + (x 1) ^ 2) = fun t : ℝ ↦ 2 * t * x 1 := by
    funext t
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 * x 1 + (x 1) ^ 2) (2 * t * x 1) t := by
      simpa using ((hasDerivAt_pow 2 t).mul_const (x 1)).add_const ((x 1) ^ 2)
    exact hd.deriv
  have h0_d2 : deriv (fun t : ℝ ↦ 2 * t * x 1) (x 0) = 2 * x 1 := by
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s * x 1) (2 * x 1) (x 0) := by
      simpa using ((hasDerivAt_id (x 0)).const_mul (2 : ℝ)).mul_const (x 1)
    exact hd.deriv
  have h1_fun : (fun t : ℝ ↦ fracDiffManufacturedSol (WithLp.toLp 2 ![x 0, t])) =
      fun t : ℝ ↦ (x 0) ^ 2 * t + t ^ 2 := by
    funext t
    simp [fracDiffManufacturedSol_def]
  have h1_d1 : deriv (fun t : ℝ ↦ (x 0) ^ 2 * t + t ^ 2) = fun t : ℝ ↦ (x 0) ^ 2 + 2 * t := by
    funext t
    have hd : HasDerivAt (fun s : ℝ ↦ (x 0) ^ 2 * s + s ^ 2) ((x 0) ^ 2 + 2 * t) t := by
      convert ((hasDerivAt_id t).const_mul ((x 0) ^ 2)).add (hasDerivAt_pow 2 t) using 1
      · rfl
      · simp
    exact hd.deriv
  have h1_d2 : deriv (fun t : ℝ ↦ (x 0) ^ 2 + 2 * t) (x 1) = 2 := by
    have hd : HasDerivAt (fun s : ℝ ↦ (x 0) ^ 2 + 2 * s) 2 (x 1) := by
      simpa using ((hasDerivAt_id (x 1)).const_mul (2 : ℝ)).const_add ((x 0) ^ 2)
    exact hd.deriv
  rw [h0_fun, h0_d1, h0_d2, h1_fun, h1_d1, h1_d2, fracDiffRhs_def]
  ring

private lemma integral_cos_negPi_pi : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ = 0 := by
  rw [integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, sub_self]

private lemma integral_sin_negPi_pi : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 := by
  rw [integral_sin, Real.cos_neg, sub_self]

private lemma integral_cos_sq_negPi_pi : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 = Real.pi := by
  rw [integral_cos_sq, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring

private lemma integral_sin_sq_negPi_pi : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 = Real.pi := by
  rw [integral_sin_sq, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring

private lemma integral_cos_mul_sin_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ = 0 := by
  have hrew : (fun θ : ℝ ↦ Real.cos θ * Real.sin θ) = fun θ ↦ Real.sin θ * Real.cos θ := by
    funext θ; ring
  rw [hrew, integral_sin_mul_cos₁, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring

private lemma integral_cos_pow_three_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 3 = 0 := by
  rw [integral_cos_pow_three, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring

private lemma integral_sin_pow_three_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 3 = 0 := by
  rw [integral_sin_pow_three, Real.cos_neg]; ring

private lemma integral_cos_sq_mul_sin_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 * Real.sin θ = 0 := by
  have hrew : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ) =
      fun θ ↦ Real.sin θ * Real.cos θ ^ 2 := by funext θ; ring
  rw [hrew, integral_sin_mul_cos_sq, Real.cos_neg]; ring

private lemma integral_sin_sq_mul_cos_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 * Real.cos θ = 0 := by
  rw [integral_sin_sq_mul_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring

private lemma integral_cos_sq_mul_sin_sq_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 4 := by
  have hrew : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) =
      fun θ ↦ Real.sin θ ^ 2 * Real.cos θ ^ 2 := by funext θ; ring
  rw [hrew, integral_sin_sq_mul_cos_sq]
  have h1 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = ↑(4 : ℤ) * Real.pi by norm_num, Real.sin_int_mul_pi]
  have h2 : Real.sin (4 * (-Real.pi)) = 0 := by
    rw [show (4 : ℝ) * (-Real.pi) = ↑(-4 : ℤ) * Real.pi by norm_num, Real.sin_int_mul_pi]
  rw [h1, h2]; ring

private lemma integral_cos_pow_three_mul_sin_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 3 * Real.sin θ = 0 := by
  have hsub := @integral_sin_pow_odd_mul_cos_pow (-Real.pi) Real.pi 0 3
  have hrew2 : (fun θ : ℝ ↦ Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ 3) =
      fun θ ↦ Real.cos θ ^ 3 * Real.sin θ := by funext θ; ring
  rw [hrew2, Real.cos_neg, intervalIntegral.integral_same] at hsub
  exact hsub

private lemma integral_sin_pow_three_mul_cos_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 3 * Real.cos θ = 0 := by
  have hsub := @integral_sin_pow_mul_cos_pow_odd (-Real.pi) Real.pi 3 0
  have hrew : (fun θ : ℝ ↦ Real.sin θ ^ 3 * Real.cos θ ^ (2 * 0 + 1)) =
      fun θ ↦ Real.sin θ ^ 3 * Real.cos θ := by funext θ; simp
  rw [hrew, Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero,
    intervalIntegral.integral_same] at hsub
  exact hsub

private lemma integral_cos_pow_four_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 4 = 3 * Real.pi / 4 := by
  have hred := @integral_cos_pow (-Real.pi) Real.pi 2
  norm_num at hred
  linarith

private lemma integral_sin_pow_four_negPi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 4 = 3 * Real.pi / 4 := by
  have hred := @integral_sin_pow (-Real.pi) Real.pi 2
  norm_num at hred
  linarith

private lemma integrableOn_rpow_polar_annulus
    {ε δ : ℝ} (hε : 0 < ε) (s : ℝ)
    (g : ℝ × ℝ → ℝ) (hg_cont : Continuous g) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ (-(2 + 2 * s)) * g p))
      (Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ (-(2 + 2 * s)) * g p))
      (Set.Icc ε δ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine ContinuousOn.mul continuous_fst.continuousOn (ContinuousOn.mul ?_ hg_cont.continuousOn)
    refine ContinuousOn.rpow_const continuous_fst.continuousOn fun p hp ↦ Or.inl ?_
    exact ne_of_gt (lt_of_lt_of_le hε hp.1.1)
  have hsub : Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Icc ε δ ×ˢ Set.Icc (-Real.pi) Real.pi :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self
  exact (hcomp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

private lemma integral_rpow_annulus_one_sub_two_s
    {s ε δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ r in ε..δ, r ^ (1 - 2 * s) =
      (δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) / (2 - 2 * s) := by
  have hgt : (-1 : ℝ) < 1 - 2 * s := by linarith [hs.2]
  rw [integral_rpow (Or.inl hgt)]
  have hexp : 1 - 2 * s + 1 = 2 - 2 * s := by ring
  rw [hexp]

private lemma fracScalingConst_mul_pi_mul_rpow_annulus
    {s ε δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hδ : 0 < δ) :
    fracScalingConst s δ * (Real.pi * ((δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) / (2 - 2 * s))) =
      1 - (ε / δ) ^ (2 - 2 * s) := by
  have h2s : (2 : ℝ) - 2 * s ≠ 0 := by linarith [hs.2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδpow : δ ^ (2 - 2 * s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hδ _)
  rw [fracScalingConst_def, Real.div_rpow hε.le hδ.le]
  calc
    (2 - 2 * s) / (Real.pi * δ ^ (2 - 2 * s)) *
        (Real.pi * ((δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) / (2 - 2 * s)))
        = ((Real.pi * (2 - 2 * s)) / (Real.pi * (2 - 2 * s))) *
          ((δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) / δ ^ (2 - 2 * s)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ = 1 * ((δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) / δ ^ (2 - 2 * s)) := by
          rw [div_self (mul_ne_zero hpi h2s)]
    _ = 1 - ε ^ (2 - 2 * s) / δ ^ (2 - 2 * s) := by
          rw [one_mul, sub_div, div_self hδpow]

private lemma integral_cubic_angular_slice
    (c : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      c 0 + c 1 * z 0 + c 2 * z 1 +
      c 3 * (z 0) ^ 2 + c 4 * (z 0 * z 1) + c 5 * (z 1) ^ 2 +
      c 6 * (z 0) ^ 3 + c 7 * ((z 0) ^ 2 * z 1) + c 8 * (z 0 * (z 1) ^ 2) + c 9 * (z 1) ^ 3
    ∫ θ in (-Real.pi)..Real.pi,
        (p x - p (WithLp.toLp 2 ![x 0 - r * Real.cos θ, x 1 - r * Real.sin θ])) =
      -((Real.pi / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
        2 * c 8 * x 0 + 6 * c 9 * x 1)) * r ^ 2 := by
  intro p
  let A₁ := -(c 1 + 2 * c 3 * x 0 + c 4 * x 1 + 3 * c 6 * (x 0) ^ 2 +
    2 * c 7 * x 0 * x 1 + c 8 * (x 1) ^ 2) * r
  let A₂ := -(c 2 + c 4 * x 0 + 2 * c 5 * x 1 + c 7 * (x 0) ^ 2 +
    2 * c 8 * x 0 * x 1 + 3 * c 9 * (x 1) ^ 2) * r
  let B₁ := -(c 3 + 3 * c 6 * x 0 + c 7 * x 1) * r ^ 2
  let B₂ := -(c 4 + 2 * c 7 * x 0 + 2 * c 8 * x 1) * r ^ 2
  let B₃ := -(c 5 + c 8 * x 0 + 3 * c 9 * x 1) * r ^ 2
  let C₁ := c 6 * r ^ 3
  let C₂ := c 7 * r ^ 3
  let C₃ := c 8 * r ^ 3
  let C₄ := c 9 * r ^ 3
  have hexp : ∀ θ : ℝ,
      p x - p (WithLp.toLp 2 ![x 0 - r * Real.cos θ, x 1 - r * Real.sin θ]) =
      (-A₁ * Real.cos θ - A₂ * Real.sin θ) +
      (B₁ * Real.cos θ ^ 2 + B₂ * (Real.cos θ * Real.sin θ) + B₃ * Real.sin θ ^ 2) +
      (C₁ * Real.cos θ ^ 3 + C₂ * (Real.cos θ ^ 2 * Real.sin θ) +
        C₃ * (Real.sin θ ^ 2 * Real.cos θ) + C₄ * Real.sin θ ^ 3) := by
    intro θ
    simp only [p, A₁, A₂, B₁, B₂, B₃, C₁, C₂, C₃, C₄, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  simp_rw [hexp]
  have hc_cos : IntervalIntegrable (fun θ ↦ Real.cos θ) volume (-Real.pi) Real.pi :=
    Real.continuous_cos.intervalIntegrable _ _
  have hc_sin : IntervalIntegrable (fun θ ↦ Real.sin θ) volume (-Real.pi) Real.pi :=
    Real.continuous_sin.intervalIntegrable _ _
  have hc_cos2 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hc_sin2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have hc_cs : IntervalIntegrable (fun θ ↦ Real.cos θ * Real.sin θ) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _
  have hc_cos3 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 3) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.pow 3).intervalIntegrable _ _
  have hc_c2s : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable _ _
  have hc_s2c : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * Real.cos θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_sin.pow 2).mul Real.continuous_cos).intervalIntegrable _ _
  have hc_sin3 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 3) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.pow 3).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun θ ↦ -A₁ * Real.cos θ - A₂ * Real.sin θ) volume
      (-Real.pi) Real.pi :=
    (hc_cos.const_mul (-A₁)).sub (hc_sin.const_mul A₂)
  have h2 : IntervalIntegrable (fun θ ↦ B₁ * Real.cos θ ^ 2 +
      B₂ * (Real.cos θ * Real.sin θ) + B₃ * Real.sin θ ^ 2) volume (-Real.pi) Real.pi :=
    ((hc_cos2.const_mul B₁).add (hc_cs.const_mul B₂)).add (hc_sin2.const_mul B₃)
  have h3 : IntervalIntegrable (fun θ ↦ C₁ * Real.cos θ ^ 3 +
      C₂ * (Real.cos θ ^ 2 * Real.sin θ) + C₃ * (Real.sin θ ^ 2 * Real.cos θ) +
      C₄ * Real.sin θ ^ 3) volume (-Real.pi) Real.pi :=
    (((hc_cos3.const_mul C₁).add (hc_c2s.const_mul C₂)).add
      (hc_s2c.const_mul C₃)).add (hc_sin3.const_mul C₄)
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
  rw [intervalIntegral.integral_sub (hc_cos.const_mul (-A₁)) (hc_sin.const_mul A₂)]
  rw [intervalIntegral.integral_add ((hc_cos2.const_mul B₁).add (hc_cs.const_mul B₂))
      (hc_sin2.const_mul B₃),
    intervalIntegral.integral_add (hc_cos2.const_mul B₁) (hc_cs.const_mul B₂)]
  rw [intervalIntegral.integral_add
      (((hc_cos3.const_mul C₁).add (hc_c2s.const_mul C₂)).add (hc_s2c.const_mul C₃))
      (hc_sin3.const_mul C₄),
    intervalIntegral.integral_add
      ((hc_cos3.const_mul C₁).add (hc_c2s.const_mul C₂)) (hc_s2c.const_mul C₃),
    intervalIntegral.integral_add (hc_cos3.const_mul C₁) (hc_c2s.const_mul C₂)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_cos_negPi_pi, integral_sin_negPi_pi, integral_cos_sq_negPi_pi,
    integral_cos_mul_sin_negPi_pi, integral_sin_sq_negPi_pi,
    integral_cos_pow_three_negPi_pi, integral_cos_sq_mul_sin_negPi_pi,
    integral_sin_sq_mul_cos_negPi_pi, integral_sin_pow_three_negPi_pi]
  simp only [B₁, B₃]
  ring

/-- General cubic polynomial exactness on the annulus `B_δ(x) \ B_ε(x)` for the truncated
fractional kernel `fracKernel s δ`: evaluates the integral for any cubic polynomial `p` with
coefficients `c : Fin 10 → ℝ` in terms of its Laplacian at `x` and the radial boundary factor
`1 - (ε / δ) ^ (2 - 2s)`. -/
lemma integral_fracKernel_annulus_cubic
    (s ε δ : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hεδ : ε < δ)
    (c : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      c 0 + c 1 * z 0 + c 2 * z 1 +
      c 3 * (z 0) ^ 2 + c 4 * (z 0 * z 1) + c 5 * (z 1) ^ 2 +
      c 6 * (z 0) ^ 3 + c 7 * ((z 0) ^ 2 * z 1) + c 8 * (z 0 * (z 1) ^ 2) + c 9 * (z 1) ^ 3
    ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
        fracKernel s δ x y * (p x - p y) =
      -((1 / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
        2 * c 8 * x 0 + 6 * c 9 * x 1)) * (1 - (ε / δ) ^ (2 - 2 * s)) := by
  intro p
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (fracScalingConst s δ / ‖z‖ ^ (2 + 2 * s)) * (p x - p (x - z))
  have hf_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      fracKernel s δ x y * (p x - p y) = f (x - y) := by
    intro y
    simp only [f, fracKernel_def, sub_sub_cancel]
  simp_rw [hf_eq]
  let g_ang : ℝ × ℝ → ℝ := fun q ↦
    p x - p (WithLp.toLp 2 ![x 0 - q.1 * Real.cos q.2, x 1 - q.1 * Real.sin q.2])
  have hg_cont : Continuous g_ang := by
    have h0 : Continuous (fun q : ℝ × ℝ ↦ x 0 - q.1 * Real.cos q.2) := by fun_prop
    have h1 : Continuous (fun q : ℝ × ℝ ↦ x 1 - q.1 * Real.sin q.2) := by fun_prop
    simp only [g_ang, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hl0 : Continuous (fun q : ℝ × ℝ ↦ (WithLp.toLp 2 ![x 0 - q.1 * Real.cos q.2,
        x 1 - q.1 * Real.sin q.2] : EuclideanSpace ℝ (Fin 2)) 0) := by simpa using h0
    have hl1 : Continuous (fun q : ℝ × ℝ ↦ (WithLp.toLp 2 ![x 0 - q.1 * Real.cos q.2,
        x 1 - q.1 * Real.sin q.2] : EuclideanSpace ℝ (Fin 2)) 1) := by simpa using h1
    fun_prop
  have hint_pre : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 * (q.1 ^ (-(2 + 2 * s)) * (fracScalingConst s δ * g_ang q)))
      (Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_rpow_polar_annulus hε s (fun q ↦ fracScalingConst s δ * g_ang q)
      (continuous_const.mul hg_cont)
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦
      q.1 • f (euclidFin2Prod.symm (polarCoord.symm q)))
      (Set.Ioc ε δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    refine hint_pre.congr_fun (fun ⟨r, θ⟩ hq ↦ ?_)
      (measurableSet_Ioc.prod measurableSet_Ioo)
    have hr0 : 0 < r := lt_trans hε hq.1.1
    have hnorm : ‖euclidFin2Prod.symm (polarCoord.symm (r, θ))‖ = r :=
      euclid_norm_polar (r, θ) hr0
    have hsub_pt : x - euclidFin2Prod.symm (polarCoord.symm (r, θ)) =
        WithLp.toLp 2 ![x 0 - r * Real.cos θ, x 1 - r * Real.sin θ] := by
      ext i
      fin_cases i <;> simp [euclidFin2Prod_symm_apply, polarCoord_symm_apply]
    simp only [f, smul_eq_mul, hnorm, hsub_pt, g_ang, div_eq_mul_inv, Real.rpow_neg hr0.le]
    ring
  rw [setIntegral_annulus_polar hε.le hεδ x f hint]
  have hinner : ∀ r ∈ Set.uIcc ε δ,
      ∫ θ in (-Real.pi)..Real.pi,
        r • f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      -(fracScalingConst s δ * Real.pi *
        ((2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
          2 * c 8 * x 0 + 6 * c 9 * x 1) / 2)) * r ^ (1 - 2 * s) := by
    intro r hr
    have hr_pos : 0 < r := by
      rw [Set.uIcc_of_le hεδ.le] at hr
      exact lt_of_lt_of_le hε hr.1
    have hnorm_fun : ∀ θ : ℝ,
        ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] :
          EuclideanSpace ℝ (Fin 2))‖ = r :=
      norm_polar_vec_of_nonneg hr_pos.le
    have hsub_vec : ∀ θ : ℝ,
        x - WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] =
          WithLp.toLp 2 ![x 0 - r * Real.cos θ, x 1 - r * Real.sin θ] := by
      intro θ
      ext i
      fin_cases i <;> rfl
    have hrew : (fun θ : ℝ ↦ r • f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])) =
        fun θ : ℝ ↦ (r * (fracScalingConst s δ / r ^ (2 + 2 * s))) *
          (p x - p (WithLp.toLp 2 ![x 0 - r * Real.cos θ, x 1 - r * Real.sin θ])) := by
      funext θ
      simp only [f, smul_eq_mul, hnorm_fun θ, hsub_vec θ]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cubic_angular_slice c x r]
    have hrpow : r * (fracScalingConst s δ / r ^ (2 + 2 * s)) * r ^ 2 =
        fracScalingConst s δ * r ^ (1 - 2 * s) := by
      have h1 : r ^ (1 - 2 * s) = r * r ^ (-(2 * s)) := by
        rw [show (1 : ℝ) - 2 * s = 1 + (-(2 * s)) by ring, Real.rpow_add hr_pos, Real.rpow_one]
      have h2 : r ^ (2 + 2 * s) = r ^ 2 * r ^ (2 * s) := by
        rw [Real.rpow_add hr_pos, Real.rpow_two]
      rw [h1, h2, Real.rpow_neg hr_pos.le]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      have hrs : r ^ (2 * s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr_pos _)
      field_simp
    calc
      r * (fracScalingConst s δ / r ^ (2 + 2 * s)) *
          (-((Real.pi / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
            2 * c 8 * x 0 + 6 * c 9 * x 1)) * r ^ 2)
          = -((Real.pi / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
            2 * c 8 * x 0 + 6 * c 9 * x 1)) *
            (r * (fracScalingConst s δ / r ^ (2 + 2 * s)) * r ^ 2) := by ring
      _ = -((Real.pi / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
            2 * c 8 * x 0 + 6 * c 9 * x 1)) * (fracScalingConst s δ * r ^ (1 - 2 * s)) := by
          rw [hrpow]
      _ = -(fracScalingConst s δ * Real.pi *
            ((2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
              2 * c 8 * x 0 + 6 * c 9 * x 1) / 2)) * r ^ (1 - 2 * s) := by ring
  rw [intervalIntegral.integral_congr hinner]
  rw [intervalIntegral.integral_const_mul, integral_rpow_annulus_one_sub_two_s hs]
  have hδpos : 0 < δ := lt_trans hε hεδ
  have hfac := fracScalingConst_mul_pi_mul_rpow_annulus hs hε hδpos
  calc
    -(fracScalingConst s δ * Real.pi *
        ((2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
          2 * c 8 * x 0 + 6 * c 9 * x 1) / 2)) *
        ((δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) / (2 - 2 * s))
        = -((1 / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
          2 * c 8 * x 0 + 6 * c 9 * x 1)) *
          (fracScalingConst s δ * (Real.pi * ((δ ^ (2 - 2 * s) - ε ^ (2 - 2 * s)) /
            (2 - 2 * s)))) := by ring
    _ = -((1 / 2 : ℝ) * (2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
          2 * c 8 * x 0 + 6 * c 9 * x 1)) * (1 - (ε / δ) ^ (2 - 2 * s)) := by
        rw [hfac]

/-- Exact polar-annulus integral for the Section 3.1 manufactured solution
`u(x) = x₀² x₁ + x₁²`:
`∫ y in B_δ(x) \ B_ε(x), fracKernel s δ x y * (u x - u y) = -(x₁ + 1) * (1 - (ε / δ)^{2 - 2s})`. -/
theorem integral_fracKernel_annulus_manufacturedSol
    {s ε δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hεδ : ε < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
        fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y) =
      -(x 1 + 1) * (1 - (ε / δ) ^ (2 - 2 * s)) := by
  let c : Fin 10 → ℝ := ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0]
  have hcubic := integral_fracKernel_annulus_cubic s ε δ hs hε hεδ c x
  have hpeq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      c 0 + c 1 * z 0 + c 2 * z 1 +
      c 3 * (z 0) ^ 2 + c 4 * (z 0 * z 1) + c 5 * (z 1) ^ 2 +
      c 6 * (z 0) ^ 3 + c 7 * ((z 0) ^ 2 * z 1) + c 8 * (z 0 * (z 1) ^ 2) + c 9 * (z 1) ^ 3) =
      fracDiffManufacturedSol := by
    funext z
    simp [c, fracDiffManufacturedSol_def]
    ring
  rw [hpeq] at hcubic
  convert hcubic using 2
  simp [c]
  ring

private lemma tendsto_rpow_annulus_factor
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ 1 - (ε / δ) ^ (2 - 2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h2s : 0 < 2 - 2 * s := by linarith [hs.2]
  have hdiv : Tendsto (fun ε : ℝ ↦ ε / δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 / δ)) :=
    (continuous_id.div_const δ).continuousWithinAt.tendsto
  rw [zero_div] at hdiv
  have hpow : Tendsto (fun ε : ℝ ↦ (ε / δ) ^ (2 - 2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ (2 - 2 * s)) = 0 := Real.zero_rpow h2s.ne'
    have hc : Tendsto (fun y : ℝ ↦ y ^ (2 - 2 * s)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - 2 * s))) :=
      (Real.continuous_rpow_const h2s.le).continuousAt.tendsto
    rw [h0] at hc
    exact hc.comp hdiv
  simpa using tendsto_const_nhds.sub hpow

/-- Cauchy principal-value limit of eq. (25) for the manufactured solution `u(x) = x₀² x₁ + x₁²`:
the integral without the leading factor of `2` from eq. (4) converges as `ε → 0⁺` to
`-(x₁ + 1) = (1 / 2) * fracDiffRhs x`. -/
theorem tendsto_fracDiff_manufacturedSol_eq_half
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
        fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * fracDiffRhs x)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ -(x 1 + 1) * (1 - (ε / δ) ^ (2 - 2 * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(x 1 + 1) * 1)) :=
    tendsto_const_nhds.mul (tendsto_rpow_annulus_factor hs)
  have hrw : -(x 1 + 1) * 1 = (1 / 2 : ℝ) * fracDiffRhs x := by
    simp [fracDiffRhs_def]
  rw [hrw] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact (integral_fracKernel_annulus_manufacturedSol hs hε.1 hε.2 x).symm

/-- For any `s ∈ (0, 1)`, `0 < δ`, and `x` with `x 0 ∈ (0, 1 / 2)` and `x 1 ∈ (0, 1 / 2)`, the
unscaled truncated fractional principal-value integral of `fracDiffManufacturedSol` converges as
`ε → 0⁺` to a limit strictly distinct from `fracDiffRhs x`. -/
theorem fracDiff_limit_ne_rhs_of_mem_unitHalfSquare
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 (1 / 2) ∧ x 1 ∈ Set.Ioo 0 (1 / 2)) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun ε ↦ ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
          fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
      L ≠ fracDiffRhs x := by
  refine ⟨(1 / 2 : ℝ) * fracDiffRhs x, tendsto_fracDiff_manufacturedSol_eq_half hs hδ x, ?_⟩
  rw [fracDiffRhs_def]
  linarith [hx.2.1]

/-- Restoring the leading factor of `2` from eq. (4), the truncated fractional operator
`2 ∫_{B_δ(x) \ B_ε(x)} γ^s_δ(x, y) (u(x) - u(y)) dy` converges as `ε → 0⁺` to
`fracDiffRhs x = -2(x₁ + 1)`. -/
theorem tendsto_two_mul_fracDiff_manufacturedSol
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : ℝ ↦ 2 * ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
        fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y))
      (𝓝[>] (0 : ℝ)) (𝓝 (fracDiffRhs x)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ (2 : ℝ) * ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
      fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) * ((1 / 2 : ℝ) * fracDiffRhs x))) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_fracDiff_manufacturedSol_eq_half hs hδ x)
  rwa [show (2 : ℝ) * ((1 / 2 : ℝ) * fracDiffRhs x) = fracDiffRhs x by ring] at hlim

/-- General cubic polynomial exactness for the truncated fractional diffusion operator:
for any cubic polynomial `p` with coefficients `c : Fin 10 → ℝ`, the principal-value integral
with leading factor `2` converges as `ε → 0⁺` to `-Δp(x)`. -/
theorem tendsto_two_mul_fracDiff_cubic
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (c : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      c 0 + c 1 * z 0 + c 2 * z 1 +
      c 3 * (z 0) ^ 2 + c 4 * (z 0 * z 1) + c 5 * (z 1) ^ 2 +
      c 6 * (z 0) ^ 3 + c 7 * ((z 0) ^ 2 * z 1) + c 8 * (z 0 * (z 1) ^ 2) + c 9 * (z 1) ^ 3
    Tendsto (fun ε : ℝ ↦ 2 * ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
        fracKernel s δ x y * (p x - p y))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
        2 * c 8 * x 0 + 6 * c 9 * x 1))) := by
  intro p
  let L := -(2 * c 3 + 2 * c 5 + 6 * c 6 * x 0 + 2 * c 7 * x 1 +
    2 * c 8 * x 0 + 6 * c 9 * x 1)
  have hlim : Tendsto (fun ε : ℝ ↦ L * (1 - (ε / δ) ^ (2 - 2 * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (L * 1)) :=
    tendsto_const_nhds.mul (tendsto_rpow_annulus_factor hs)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  filter_upwards [hmem] with ε hε
  have hcub := integral_fracKernel_annulus_cubic s ε δ hs hε.1 hε.2 c x
  dsimp only at hcub
  rw [hcub]
  simp only [L]
  ring

/-! ### 2. Bond-Based Peridynamics (Section 3.2, eqs. (26)–(28)) -/

/-- Scaling constant `c_δ = 3 / δ³` for the 2D linear bond-based peridynamics kernel. -/
noncomputable def peridynamicScalingConst (δ : ℝ) : ℝ :=
  3 / δ ^ 3

lemma peridynamicScalingConst_def (δ : ℝ) :
    peridynamicScalingConst δ = 3 / δ ^ 3 := rfl

/-- Rank-1 peridynamic orientation tensor `C(z) = z zᵀ / ‖z‖³` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def peridynamicTensor (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦ z i * z j / ‖z‖ ^ 3)

lemma peridynamicTensor_def (z : EuclideanSpace ℝ (Fin 2)) :
    peridynamicTensor z = Matrix.of (fun i j ↦ z i * z j / ‖z‖ ^ 3) := rfl

@[simp, grind =]
lemma peridynamicTensor_apply (z : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    peridynamicTensor z i j = z i * z j / ‖z‖ ^ 3 := rfl

/-- Linear bond-based peridynamic kernel matrix `c_δ C(x - y)`. -/
noncomputable def peridynamicKernel (δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  peridynamicScalingConst δ • peridynamicTensor (x - y)

lemma peridynamicKernel_def (δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    peridynamicKernel δ x y = peridynamicScalingConst δ • peridynamicTensor (x - y) := rfl

/-- Manufactured vector-valued displacement `u(x) = (x₁², x₀² x₁)` for Section 3.2. -/
def peridynamicManufacturedSol (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![(x 1) ^ 2, (x 0) ^ 2 * x 1]

lemma peridynamicManufacturedSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    peridynamicManufacturedSol x = ![(x 1) ^ 2, (x 0) ^ 2 * x 1] := rfl

/-- Right-hand side `f(x) = -P₀ u(x) = -(π/2)(1 + 2 x₀, x₁)` for Section 3.2. -/
noncomputable def peridynamicRhs (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![-(Real.pi / 2) * (1 + 2 * x 0), -(Real.pi / 2) * x 1]

lemma peridynamicRhs_def (x : EuclideanSpace ℝ (Fin 2)) :
    peridynamicRhs x = ![-(Real.pi / 2) * (1 + 2 * x 0), -(Real.pi / 2) * x 1] := rfl

/-- The peridynamic orientation tensor `C(z)` is symmetric (`C(z)ᵀ = C(z)`). -/
lemma peridynamicTensor_isSymm (z : EuclideanSpace ℝ (Fin 2)) :
    (peridynamicTensor z).IsSymm := by
  ext i j
  simp [peridynamicTensor_apply, mul_comm]

/-- The peridynamic orientation tensor `C(z)` is an even function of `z`: `C(-z) = C(z)`. -/
lemma peridynamicTensor_neg (z : EuclideanSpace ℝ (Fin 2)) :
    peridynamicTensor (-z) = peridynamicTensor z := by
  ext i j
  simp [peridynamicTensor_apply, norm_neg]

/-- The peridynamic orientation tensor `C(z)` is positive semidefinite:
`v ⬝ᵥ (C(z) *ᵥ v) ≥ 0` for all `v : Fin 2 → ℝ`. -/
lemma dotProduct_peridynamicTensor_mulVec_nonneg
    (z : EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → ℝ) :
    0 ≤ dotProduct v ((peridynamicTensor z).mulVec v) := by
  have hsum : dotProduct v ((peridynamicTensor z).mulVec v) =
      (v 0 * z 0 + v 1 * z 1) ^ 2 / ‖z‖ ^ 3 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, peridynamicTensor_apply]
    ring
  rw [hsum]
  positivity

/-- The local Navier operator `-P₀ u(x) = -(π / 4) Δu(x) - (π / 2) ∇(div u)(x)`, evaluated via
partial derivatives along coordinate slices on `peridynamicManufacturedSol`, equals
`peridynamicRhs`. -/
theorem neg_navierOp_peridynamicManufacturedSol_eq_rhs (x : EuclideanSpace ℝ (Fin 2)) :
    let divU : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      deriv (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![t, y 1]) 0) (y 0) +
      deriv (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![y 0, t]) 1) (y 1)
    let lapU : Fin 2 → ℝ := fun i ↦
      deriv (deriv (fun t : ℝ ↦
        peridynamicManufacturedSol (WithLp.toLp 2 ![t, x 1]) i)) (x 0) +
      deriv (deriv (fun t : ℝ ↦
        peridynamicManufacturedSol (WithLp.toLp 2 ![x 0, t]) i)) (x 1)
    let gradDivU : Fin 2 → ℝ :=
      ![deriv (fun t : ℝ ↦ divU (WithLp.toLp 2 ![t, x 1])) (x 0),
        deriv (fun t : ℝ ↦ divU (WithLp.toLp 2 ![x 0, t])) (x 1)]
    (-(Real.pi / 4)) • lapU - (Real.pi / 2) • gradDivU = peridynamicRhs x := by
  intro divU lapU gradDivU
  have hdiv : ∀ y : EuclideanSpace ℝ (Fin 2), divU y = (y 0) ^ 2 := by
    intro y
    have h0 : (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![t, y 1]) 0) =
        fun _ : ℝ ↦ (y 1) ^ 2 := by
      funext t
      simp [peridynamicManufacturedSol_def]
    have h1 : (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![y 0, t]) 1) =
        fun t : ℝ ↦ (y 0) ^ 2 * t := by
      funext t
      simp [peridynamicManufacturedSol_def]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (y 0) ^ 2 * t) ((y 0) ^ 2) (y 1) := by
      simpa using (hasDerivAt_id (y 1)).const_mul ((y 0) ^ 2)
    simp only [divU, h0, h1, deriv_const, hd1.deriv, zero_add]
  have hgrad0 : deriv (fun t : ℝ ↦ divU (WithLp.toLp 2 ![t, x 1])) (x 0) = 2 * x 0 := by
    have hf : (fun t : ℝ ↦ divU (WithLp.toLp 2 ![t, x 1])) = fun t : ℝ ↦ t ^ 2 := by
      funext t
      simp [hdiv]
    rw [hf]
    simp [(hasDerivAt_pow 2 (x 0)).deriv]
  have hgrad1 : deriv (fun t : ℝ ↦ divU (WithLp.toLp 2 ![x 0, t])) (x 1) = 0 := by
    have hf : (fun t : ℝ ↦ divU (WithLp.toLp 2 ![x 0, t])) = fun _ : ℝ ↦ (x 0) ^ 2 := by
      funext t
      simp [hdiv]
    rw [hf]
    exact deriv_const (x 1) ((x 0) ^ 2)
  have hlap0 : lapU 0 = 2 := by
    have hf0 : (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![t, x 1]) 0) =
        fun _ : ℝ ↦ (x 1) ^ 2 := by
      funext t
      simp [peridynamicManufacturedSol_def]
    have hf1 : (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![x 0, t]) 0) =
        fun t : ℝ ↦ t ^ 2 := by
      funext t
      simp [peridynamicManufacturedSol_def]
    have hd0 : deriv (fun _ : ℝ ↦ (x 1) ^ 2) = fun _ : ℝ ↦ (0 : ℝ) := by
      funext t
      exact deriv_const t ((x 1) ^ 2)
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
      funext t
      simp [(hasDerivAt_pow 2 t).deriv]
    have hd1' : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul (2 : ℝ)
    simp only [lapU, hf0, hf1, hd0, hd1, deriv_const, hd1'.deriv, zero_add]
  have hlap1 : lapU 1 = 2 * x 1 := by
    have hf0 : (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![t, x 1]) 1) =
        fun t : ℝ ↦ t ^ 2 * x 1 := by
      funext t
      simp [peridynamicManufacturedSol_def]
    have hf1 : (fun t : ℝ ↦ peridynamicManufacturedSol (WithLp.toLp 2 ![x 0, t]) 1) =
        fun t : ℝ ↦ (x 0) ^ 2 * t := by
      funext t
      simp [peridynamicManufacturedSol_def]
    have hd0 : deriv (fun t : ℝ ↦ t ^ 2 * x 1) = fun t : ℝ ↦ 2 * t * x 1 := by
      funext t
      simp [((hasDerivAt_pow 2 t).mul_const (x 1)).deriv]
    have hd0' : HasDerivAt (fun t : ℝ ↦ 2 * t * x 1) (2 * x 1) (x 0) := by
      simpa using ((hasDerivAt_id (x 0)).const_mul (2 : ℝ)).mul_const (x 1)
    have hd1 : deriv (fun t : ℝ ↦ (x 0) ^ 2 * t) = fun _ : ℝ ↦ (x 0) ^ 2 := by
      funext t
      simp
    simp only [lapU, hf0, hf1, hd0, hd1, hd0'.deriv, deriv_const, add_zero]
  ext i
  fin_cases i
  · change (-(Real.pi / 4)) * lapU 0 - (Real.pi / 2) * gradDivU 0 = peridynamicRhs x 0
    simp only [hlap0, gradDivU, hgrad0, peridynamicRhs_def, Matrix.cons_val_zero]
    ring
  · change (-(Real.pi / 4)) * lapU 1 - (Real.pi / 2) * gradDivU 1 = peridynamicRhs x 1
    simp only [hlap1, gradDivU, hgrad1, peridynamicRhs_def, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

private noncomputable def peridynamicPolarIntegrand
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : Fin 2 → ℝ :=
  let c := Real.cos q.2
  let s := Real.sin q.2
  let u₀ : ℝ := 2 * x 1 * q.1 * s - q.1 ^ 2 * s ^ 2
  let u₁ : ℝ := (2 * x 0 * x 1 * c + (x 0) ^ 2 * s) * q.1 -
    (x 1 * c ^ 2 + 2 * x 0 * c * s) * q.1 ^ 2 + c ^ 2 * s * q.1 ^ 3
  let p₀ : ℝ := peridynamicScalingConst δ * (c ^ 2 * u₀ + c * s * u₁)
  let p₁ : ℝ := peridynamicScalingConst δ * (c * s * u₀ + s ^ 2 * u₁)
  ![p₀, p₁]

private lemma continuous_peridynamicPolarIntegrand
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (peridynamicPolarIntegrand δ x) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> dsimp [peridynamicPolarIntegrand] <;> fun_prop

private lemma peridynamicPolarIntegrand_eq_of_pos
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • ((peridynamicScalingConst δ • peridynamicTensor
        (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol
            (x - WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]))) =
      peridynamicPolarIntegrand δ x (r, θ) := by
  have hnorm : ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] :
      EuclideanSpace ℝ (Fin 2))‖ = r := norm_polar_vec_of_nonneg hr.le θ
  have hr_ne : r ≠ 0 := hr.ne'
  ext i
  fin_cases i
  · have hlhs : (r • ((peridynamicScalingConst δ • peridynamicTensor
        (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol
            (x - WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])))) 0 =
        r * ((peridynamicScalingConst δ * (r * Real.cos θ * (r * Real.cos θ) / r ^ 3)) *
          ((x 1) ^ 2 - (x 1 - r * Real.sin θ) ^ 2) +
        (peridynamicScalingConst δ * (r * Real.cos θ * (r * Real.sin θ) / r ^ 3)) *
          ((x 0) ^ 2 * x 1 - (x 0 - r * Real.cos θ) ^ 2 * (x 1 - r * Real.sin θ))) := by
      simp [peridynamicTensor_apply, hnorm, peridynamicManufacturedSol_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (r • ((peridynamicScalingConst δ • peridynamicTensor
        (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol
            (x - WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])))) 0 =
        peridynamicPolarIntegrand δ x (r, θ) 0
    rw [hlhs]
    dsimp only [peridynamicPolarIntegrand, Matrix.cons_val_zero]
    field_simp [hr_ne]
    ring
  · have hlhs : (r • ((peridynamicScalingConst δ • peridynamicTensor
        (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol
            (x - WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])))) 1 =
        r * ((peridynamicScalingConst δ * (r * Real.sin θ * (r * Real.cos θ) / r ^ 3)) *
          ((x 1) ^ 2 - (x 1 - r * Real.sin θ) ^ 2) +
        (peridynamicScalingConst δ * (r * Real.sin θ * (r * Real.sin θ) / r ^ 3)) *
          ((x 0) ^ 2 * x 1 - (x 0 - r * Real.cos θ) ^ 2 * (x 1 - r * Real.sin θ))) := by
      simp [peridynamicTensor_apply, hnorm, peridynamicManufacturedSol_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (r • ((peridynamicScalingConst δ • peridynamicTensor
        (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol
            (x - WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])))) 1 =
        peridynamicPolarIntegrand δ x (r, θ) 1
    rw [hlhs]
    dsimp only [peridynamicPolarIntegrand, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hr_ne]
    ring

private lemma integrableOn_peridynamic_polar
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 •
      ((peridynamicKernel δ x (x - euclidFin2Prod.symm (polarCoord.symm p))).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol (x - euclidFin2Prod.symm (polarCoord.symm p)))))
      (Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
  have hsub : Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Icc 0 δ ×ˢ Set.Icc (-Real.pi) Real.pi :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self
  have hg_int : IntegrableOn (peridynamicPolarIntegrand δ x)
      (Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
    ((continuous_peridynamicPolarIntegrand δ x).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  refine hg_int.congr_fun (fun ⟨r, θ⟩ hq ↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioo)
  have hr0 : 0 < r := hq.1.1
  have h_pt : euclidFin2Prod.symm (polarCoord.symm (r, θ)) =
      WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
    rw [euclidFin2Prod_symm_apply, polarCoord_symm_apply]
  have hdiff : x - (x - euclidFin2Prod.symm (polarCoord.symm (r, θ))) =
      WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
    rw [sub_sub_cancel, h_pt]
  change peridynamicPolarIntegrand δ x (r, θ) =
      r • ((peridynamicKernel δ x (x - euclidFin2Prod.symm (polarCoord.symm (r, θ)))).mulVec
        (peridynamicManufacturedSol x -
          peridynamicManufacturedSol (x - euclidFin2Prod.symm (polarCoord.symm (r, θ)))))
  rw [peridynamicKernel_def, hdiff, h_pt]
  exact (peridynamicPolarIntegrand_eq_of_pos δ x hr0 θ).symm

private lemma peridynamic_angular_slice_zero
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ) 0 =
      -(peridynamicScalingConst δ * (Real.pi / 4) * (1 + 2 * x 0)) * r ^ 2 := by
  let c₀ : ℝ := peridynamicScalingConst δ
  have hexp : ∀ θ : ℝ, peridynamicPolarIntegrand δ x (r, θ) 0 =
      (2 * c₀ * x 1 * r + 2 * c₀ * x 0 * x 1 * r) * (Real.cos θ ^ 2 * Real.sin θ) +
      (c₀ * (x 0) ^ 2 * r) * (Real.sin θ ^ 2 * Real.cos θ) +
      (-c₀ * r ^ 2 - 2 * c₀ * x 0 * r ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
      (-c₀ * x 1 * r ^ 2) * (Real.cos θ ^ 3 * Real.sin θ) +
      (c₀ * r ^ 3) * (Real.cos θ ^ 3 * Real.sin θ ^ 2) := by
    intro θ; dsimp only [peridynamicPolarIntegrand, Matrix.cons_val_zero, c₀]; ring
  simp_rw [hexp]
  have hc1 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * Real.cos θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_sin.pow 2).mul Real.continuous_cos).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 3 * Real.sin θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 3).mul Real.continuous_sin).intervalIntegrable _ _
  have hc5 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 3 * Real.sin θ ^ 2) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 3).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hint_c3s2 : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 3 * Real.sin θ ^ 2 = 0 := by
    have hrew : (fun θ : ℝ ↦ Real.cos θ ^ 3 * Real.sin θ ^ 2) =
        fun θ ↦ Real.sin θ ^ 2 * Real.cos θ ^ (2 * 1 + 1) := by funext θ; ring
    rw [hrew, integral_sin_pow_mul_cos_pow_odd, Real.sin_pi, Real.sin_neg, Real.sin_pi,
      neg_zero, intervalIntegral.integral_same]
  rw [intervalIntegral.integral_add _ (hc5.const_mul _),
    intervalIntegral.integral_add _ (hc4.const_mul _),
    intervalIntegral.integral_add _ (hc3.const_mul _),
    intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _)]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_cos_sq_mul_sin_negPi_pi, integral_sin_sq_mul_cos_negPi_pi,
      integral_cos_sq_mul_sin_sq_negPi_pi, integral_cos_pow_three_mul_sin_negPi_pi, hint_c3s2]
    ring
  · exact (hc1.const_mul _).add (hc2.const_mul _)
  · exact ((hc1.const_mul _).add (hc2.const_mul _)).add (hc3.const_mul _)
  · exact (((hc1.const_mul _).add (hc2.const_mul _)).add (hc3.const_mul _)).add (hc4.const_mul _)

private lemma peridynamic_angular_slice_one
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ) 1 =
      -(peridynamicScalingConst δ * (Real.pi / 4) * x 1) * r ^ 2 := by
  let c₀ : ℝ := peridynamicScalingConst δ
  have hexp : ∀ θ : ℝ, peridynamicPolarIntegrand δ x (r, θ) 1 =
      (2 * c₀ * x 1 * r + 2 * c₀ * x 0 * x 1 * r) * (Real.sin θ ^ 2 * Real.cos θ) +
      (c₀ * (x 0) ^ 2 * r) * (Real.sin θ ^ 3) +
      (-c₀ * r ^ 2 - 2 * c₀ * x 0 * r ^ 2) * (Real.sin θ ^ 3 * Real.cos θ) +
      (-c₀ * x 1 * r ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
      (c₀ * r ^ 3) * (Real.cos θ ^ 2 * Real.sin θ ^ 3) := by
    intro θ; dsimp only [peridynamicPolarIntegrand, Matrix.cons_val_one, Matrix.cons_val_zero, c₀]
    ring
  simp_rw [hexp]
  have hc1 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * Real.cos θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_sin.pow 2).mul Real.continuous_cos).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 3) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.pow 3).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 3 * Real.cos θ) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_sin.pow 3).mul Real.continuous_cos).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hc5 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 3) volume
      (-Real.pi) Real.pi :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 3)).intervalIntegrable _ _
  have hint_c2s3 : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ 3 = 0 := by
    have hrew : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 3) =
        fun θ ↦ Real.sin θ ^ (2 * 1 + 1) * Real.cos θ ^ 2 := by funext θ; ring
    rw [hrew, integral_sin_pow_odd_mul_cos_pow, Real.cos_neg, intervalIntegral.integral_same]
  rw [intervalIntegral.integral_add _ (hc5.const_mul _),
    intervalIntegral.integral_add _ (hc4.const_mul _),
    intervalIntegral.integral_add _ (hc3.const_mul _),
    intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _)]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_sin_sq_mul_cos_negPi_pi, integral_sin_pow_three_negPi_pi,
      integral_sin_pow_three_mul_cos_negPi_pi, integral_cos_sq_mul_sin_sq_negPi_pi, hint_c2s3]
    ring
  · exact (hc1.const_mul _).add (hc2.const_mul _)
  · exact ((hc1.const_mul _).add (hc2.const_mul _)).add (hc3.const_mul _)
  · exact (((hc1.const_mul _).add (hc2.const_mul _)).add (hc3.const_mul _)).add (hc4.const_mul _)

/-- Exact integral for the Section 3.2 bond-based peridynamics operator without the leading factor
of `2` from eq. (4): for `0 < δ`,
`∫ y in B_δ(x), C_δ(x, y) (u(x) - u(y)) dy = (1 / 2) • peridynamicRhs x`. -/
theorem integral_peridynamic_manufacturedSol_eq_half
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in Metric.closedBall x δ,
        (peridynamicKernel δ x y).mulVec
          (peridynamicManufacturedSol x - peridynamicManufacturedSol y) =
      (1 / 2 : ℝ) • peridynamicRhs x := by
  let F : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z ↦
    (peridynamicScalingConst δ • peridynamicTensor z).mulVec
      (peridynamicManufacturedSol x - peridynamicManufacturedSol (x - z))
  have hF_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      (peridynamicKernel δ x y).mulVec
        (peridynamicManufacturedSol x - peridynamicManufacturedSol y) = F (x - y) := by
    intro y
    simp only [F, peridynamicKernel_def, sub_sub_cancel]
  simp_rw [hF_eq]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (euclidFin2Prod.symm (polarCoord.symm p)))
      (Set.Ioc 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    refine (integrableOn_peridynamic_polar δ x).congr_fun (fun ⟨r, θ⟩ _ ↦ ?_)
      (measurableSet_Ioc.prod measurableSet_Ioo)
    simp [F, peridynamicKernel_def]
  rw [setIntegral_closedBall_polar hδ x F hint]
  have h_ae_r : ∀ r ∈ Set.uIcc 0 δ,
      (fun θ : ℝ ↦ r • F (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])) =
        fun θ ↦ peridynamicPolarIntegrand δ x (r, θ) := by
    intro r hr
    rw [Set.uIcc_of_le hδ.le] at hr
    by_cases hr0 : r = 0
    · funext θ; subst hr0; ext i; fin_cases i <;> simp [peridynamicPolarIntegrand, F]
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      funext θ
      exact peridynamicPolarIntegrand_eq_of_pos δ x hrpos θ
  have houter_eq : ∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi,
        r • F (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      ∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [h_ae_r r hr]
  rw [houter_eq]
  have hint_g : ∀ r : ℝ,
      IntervalIntegrable (fun θ ↦ peridynamicPolarIntegrand δ x (r, θ)) volume
        (-Real.pi) Real.pi := fun r ↦
    ((continuous_peridynamicPolarIntegrand δ x).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint_outer : IntervalIntegrable
      (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ)) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    have hsub : Set.Ioc 0 δ ×ˢ Set.Ioc (-Real.pi) Real.pi ⊆
        Set.Icc 0 δ ×ˢ Set.Icc (-Real.pi) Real.pi :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ peridynamicPolarIntegrand δ x p)
        ((volume.prod volume).restrict (Set.Ioc 0 δ ×ˢ Set.Ioc (-Real.pi) Real.pi)) := by
      have h0 : IntegrableOn (peridynamicPolarIntegrand δ x)
          (Set.Icc 0 δ ×ˢ Set.Icc (-Real.pi) Real.pi) (volume : Measure (ℝ × ℝ)) :=
        (continuous_peridynamicPolarIntegrand δ x).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      simpa [IntegrableOn, Measure.volume_eq_prod] using h0.mono_set hsub
    have hg_prod : Integrable (Function.uncurry fun r θ ↦ peridynamicPolarIntegrand δ x (r, θ))
        ((volume.restrict (Set.Ioc 0 δ)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]; exact hcomp
    have hprod_left : Integrable
        (fun r ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, peridynamicPolarIntegrand δ x (r, θ))
        (volume.restrict (Set.Ioc 0 δ)) := hg_prod.integral_prod_left
    have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    have heq : (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ)) =
        fun r ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, peridynamicPolarIntegrand δ x (r, θ) := by
      funext r; exact intervalIntegral.integral_of_le hle
    change Integrable (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ))
      (volume.restrict (Set.Ioc 0 δ))
    rwa [heq]
  have h_eval : ∀ i : Fin 2,
      (∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi,
          peridynamicPolarIntegrand δ x (r, θ)) i =
        ((1 / 2 : ℝ) • peridynamicRhs x) i := by
    intro i
    have hi_outer : (∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi,
          peridynamicPolarIntegrand δ x (r, θ)) i =
        ∫ r in (0 : ℝ)..δ, (∫ θ in (-Real.pi)..Real.pi,
          peridynamicPolarIntegrand δ x (r, θ)) i := by
      have h1 : Integrable
          (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ))
          (volume.restrict (Set.Ioc 0 δ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hint_outer
      rw [intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le hδ.le]
      exact eval_integral (fun j ↦ h1.eval j) i
    rw [hi_outer]
    have hi_inner : ∀ r ∈ Set.uIcc 0 δ,
        (∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ)) i =
          ∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ) i := by
      intro r _
      have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
      have h1 : Integrable (fun θ ↦ peridynamicPolarIntegrand δ x (r, θ))
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hint_g r)
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      exact eval_integral (fun j ↦ h1.eval j) i
    rw [intervalIntegral.integral_congr hi_inner]
    fin_cases i
    · have hslice : ∀ r ∈ Set.uIcc 0 δ,
          (∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ) 0) =
            -(peridynamicScalingConst δ * (Real.pi / 4) * (1 + 2 * x 0)) * r ^ 2 :=
        fun r _ ↦ peridynamic_angular_slice_zero δ x r
      change ∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi,
          peridynamicPolarIntegrand δ x (r, θ) 0 = ((1 / 2 : ℝ) • peridynamicRhs x) 0
      rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_const_mul,
        integral_pow]
      simp [peridynamicScalingConst_def, peridynamicRhs_def]
      have hδ3 : δ ^ 3 ≠ 0 := pow_ne_zero 3 hδ.ne'
      field_simp [hδ3]; ring
    · have hslice : ∀ r ∈ Set.uIcc 0 δ,
          (∫ θ in (-Real.pi)..Real.pi, peridynamicPolarIntegrand δ x (r, θ) 1) =
            -(peridynamicScalingConst δ * (Real.pi / 4) * x 1) * r ^ 2 :=
        fun r _ ↦ peridynamic_angular_slice_one δ x r
      change ∫ r in (0 : ℝ)..δ, ∫ θ in (-Real.pi)..Real.pi,
          peridynamicPolarIntegrand δ x (r, θ) 1 = ((1 / 2 : ℝ) • peridynamicRhs x) 1
      rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_const_mul,
        integral_pow]
      simp [peridynamicScalingConst_def, peridynamicRhs_def]
      have hδ3 : δ ^ 3 ≠ 0 := pow_ne_zero 3 hδ.ne'
      field_simp [hδ3]; ring
  ext i
  exact h_eval i

/-- For any `0 < δ` and `x` with `x 0 ∈ (0, 1 / 2)` and `x 1 ∈ (0, 1 / 2)`, the unscaled
bond-based peridynamics integral of `peridynamicManufacturedSol` over `Metric.closedBall x δ`
differs from `peridynamicRhs x`. -/
theorem integral_peridynamic_manufacturedSol_ne_rhs_of_mem_unitHalfSquare
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 (1 / 2) ∧ x 1 ∈ Set.Ioo 0 (1 / 2)) :
    (∫ y in Metric.closedBall x δ,
        (peridynamicKernel δ x y).mulVec
          (peridynamicManufacturedSol x - peridynamicManufacturedSol y)) ≠
      peridynamicRhs x := by
  rw [integral_peridynamic_manufacturedSol_eq_half hδ x]
  intro h
  have h1 := congr_fun h 1
  simp only [Pi.smul_apply, smul_eq_mul, peridynamicRhs_def, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1
  nlinarith [hx.2.1, Real.pi_pos]

/-- Restoring the leading factor of `2` from eq. (4), the bond-based peridynamics operator
`2 ∫_{B_δ(x)} C_δ(x, y) (u(x) - u(y)) dy` equals `peridynamicRhs x = -(π/2)(1 + 2 x₀, x₁)`
for every `0 < δ`. -/
theorem two_mul_integral_peridynamic_manufacturedSol
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    (2 : ℝ) • ∫ y in Metric.closedBall x δ,
        (peridynamicKernel δ x y).mulVec
          (peridynamicManufacturedSol x - peridynamicManufacturedSol y) =
      peridynamicRhs x := by
  rw [integral_peridynamic_manufacturedSol_eq_half hδ x, smul_smul]
  norm_num

end Papers.arxiv_2207_03921
