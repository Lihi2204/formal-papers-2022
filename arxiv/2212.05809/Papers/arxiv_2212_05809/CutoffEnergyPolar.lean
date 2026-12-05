/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_05809.CutoffEnergyBasic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Annular Energy Flux Definitions and Polar-Coordinate Reduction

Defines the six annular energy flux integrals `I₁, …, I₆` appearing in `\eqref{eq: |Du+Db|L2}`
of `arXiv:2212.05809`, establishes their cylindrical coordinate evaluations on `O_R`, and proves
the polar-coordinate integration formula on the shell `O_R = (B_R \ B_{R-1}) × 𝕋`.

## Main declarations

* `Papers.arxiv_2212_05809.radialCompAt`, `Papers.arxiv_2212_05809.radialDerivVecAt`,
  `Papers.arxiv_2212_05809.gradRadialCutoffAt`:
  radial component, radial directional derivative, and radial cutoff gradient in Cartesian
  coordinates on `ℝ³ \ {x₁ = x₂ = 0}`.
* `Papers.arxiv_2212_05809.energyFluxI1` .. `Papers.arxiv_2212_05809.energyFluxI6`:
  the six boundary flux integrals `I₁, …, I₆` in `\eqref{eq: |Du+Db|L2}`.
* `Papers.arxiv_2212_05809.integral_slabAnnulus_eq_polar`:
  polar-coordinate integration formula `∫_{O_R} F(x) dx = ∫_{R-1}^R ∫_0^{2π} ∫_0^1 r F dr dθ dz`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3:
* Flux terms `I₁, …, I₆` in `\eqref{eq: |Du+Db|L2}`: `energyFluxI1` .. `energyFluxI6`.
* Cylindrical volume element `dx = r dr dθ dz` on `O_R`: `integral_slabAnnulus_eq_polar`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Interval

section CutoffEnergyPolar

/-- Radial component `u · e_r` on `ℝ³ \ {x₁ = x₂ = 0}`, equal to `cylRadialComp u r θ z` at
`x = cylPoint r θ z` (`r > 0`). -/
def radialCompAt
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u x 0 * x 0 + u x 1 * x 1) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

lemma radialCompAt_def
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    radialCompAt u x = (u x 0 * x 0 + u x 1 * x 1) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl

/-- Radial directional derivative `∂_r u = (x₁/r) ∂₁ u + (x₂/r) ∂₂ u` on
`ℝ³ \ {x₁ = x₂ = 0}`. -/
def radialDerivVecAt
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) • vecPartialDeriv 0 u x +
    (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) • vecPartialDeriv 1 u x

lemma radialDerivVecAt_def
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    radialDerivVecAt u x =
      (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) • vecPartialDeriv 0 u x +
        (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) • vecPartialDeriv 1 u x := rfl

/-- Gradient `∇φ_R(x) = -e_r` on the interior of the annular shell `O_R`. -/
def gradRadialCutoffAt (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) (-x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0

lemma gradRadialCutoffAt_def (x : EuclideanSpace ℝ (Fin 3)) :
    gradRadialCutoffAt x =
      vec3 (-x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) (-x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) 0 := rfl

/-- Annular boundary flux term `I₁ = -∫_{O_R} ∂_r φ_R (∂_r u · u) dx` (`\eqref{eq: |Du+Db|L2}`). -/
def energyFluxI1
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  ∫ x in slabAnnulus R, ⟪radialDerivVecAt u x, u x⟫_ℝ

lemma energyFluxI1_def
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    energyFluxI1 u R = ∫ x in slabAnnulus R, ⟪radialDerivVecAt u x, u x⟫_ℝ := rfl

/-- Annular kinetic+magnetic flux `I₂ = (1/2) ∫_{O_R} (|u|² + |b|²) u^r ∂_r φ_R dx`
(`\eqref{eq: |Du+Db|L2}`). -/
def energyFluxI2
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x in slabAnnulus R, (‖u x‖ ^ 2 + ‖b x‖ ^ 2) * radialCompAt u x

lemma energyFluxI2_def
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    energyFluxI2 u b R =
      -(1 / 2 : ℝ) * ∫ x in slabAnnulus R, (‖u x‖ ^ 2 + ‖b x‖ ^ 2) * radialCompAt u x := rfl

/-- Annular pressure flux `I₃ = ∫_{O_R} (p - p_R) u^r ∂_r φ_R dx` (`\eqref{eq: |Du+Db|L2}`). -/
def energyFluxI3
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) (pR R : ℝ) : ℝ :=
  -∫ x in slabAnnulus R, (p x - pR) * radialCompAt u x

lemma energyFluxI3_def
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) (pR R : ℝ) :
    energyFluxI3 u p pR R = -∫ x in slabAnnulus R, (p x - pR) * radialCompAt u x := rfl

/-- Annular Lorentz flux `I₄ = -∫_{O_R} (u · b) b^r ∂_r φ_R dx` (`\eqref{eq: |Du+Db|L2}`). -/
def energyFluxI4
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  ∫ x in slabAnnulus R, ⟪u x, b x⟫_ℝ * radialCompAt b x

lemma energyFluxI4_def
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    energyFluxI4 u b R = ∫ x in slabAnnulus R, ⟪u x, b x⟫_ℝ * radialCompAt b x := rfl

/-- Annular magnetic diffusive flux `I₅ = -∫_{O_R} ∂_r φ_R (∂_r b · b) dx`
(`\eqref{eq: |Du+Db|L2}`). -/
def energyFluxI5
    (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  ∫ x in slabAnnulus R, ⟪radialDerivVecAt b x, b x⟫_ℝ

lemma energyFluxI5_def
    (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    energyFluxI5 b R = ∫ x in slabAnnulus R, ⟪radialDerivVecAt b x, b x⟫_ℝ := rfl

/-- Annular Hall flux `I₆ = δ ∫_{O_R} ((∇ × b) × b) · (∇φ_R × b) dx`
(`\eqref{eq: |Du+Db|L2}`). -/
def energyFluxI6
    (δ : ℝ) (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  δ * ∫ x in slabAnnulus R,
    ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ

lemma energyFluxI6_def
    (δ : ℝ) (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    energyFluxI6 δ b R = δ * ∫ x in slabAnnulus R,
      ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ := rfl

lemma radialCompAt_cylPoint {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    radialCompAt u (cylPoint r θ z) = cylRadialComp u r θ z := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp only [radialCompAt_def, cylPoint_def, vec3_zero, vec3_one, hsq, Real.sqrt_sq hr.le,
    cylRadialComp_def]
  field_simp [hr.ne']

lemma radialDerivVecAt_cylPoint {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    radialDerivVecAt u (cylPoint r θ z) =
      Real.cos θ • vecPartialDeriv 0 u (cylPoint r θ z) +
        Real.sin θ • vecPartialDeriv 1 u (cylPoint r θ z) := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp only [radialDerivVecAt_def, cylPoint_def, vec3_zero, vec3_one, hsq, Real.sqrt_sq hr.le]
  have hc0 : r * Real.cos θ / r = Real.cos θ := by field_simp [hr.ne']
  have hc1 : r * Real.sin θ / r = Real.sin θ := by field_simp [hr.ne']
  rw [hc0, hc1]

lemma gradRadialCutoffAt_cylPoint {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    gradRadialCutoffAt (cylPoint r θ z) = -radialUnit θ := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  ext i; fin_cases i <;>
    simp [gradRadialCutoffAt_def, cylPoint_def, radialUnit_def, vec3_apply, hsq,
      Real.sqrt_sq hr.le] <;>
    field_simp [hr.ne']

/-- Measure-preserving measurable equivalence `(z, x₁, x₂) ↦ vec3 x₁ x₂ z` between
`ℝ × (ℝ × ℝ)` and `EuclideanSpace ℝ (Fin 3)`. -/
def slabCoordEquiv : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma slabCoordEquiv_apply (q : ℝ × (ℝ × ℝ)) :
    slabCoordEquiv q = vec3 q.2.1 q.2.2 q.1 := by
  ext i; fin_cases i <;> rfl

lemma slabCoordEquiv_measurePreserving :
    MeasurePreserving slabCoordEquiv (volume.prod (volume.prod volume)) volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
      (PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin 3 ↦ ℝ)).symm)

private lemma intervalIntegral_shift_two_pi {G : ℝ → ℝ} (hG : Continuous G)
    (hper : ∀ θ : ℝ, G (θ + 2 * Real.pi) = G θ) :
    ∫ θ in (-Real.pi)..Real.pi, G θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hG.intervalIntegrable (μ := volume) 0 Real.pi)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (μ := volume) 0 Real.pi)
    (hG.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hshift := intervalIntegral.integral_comp_add_right G (2 * Real.pi)
    (a := -Real.pi) (b := 0)
  have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi_eq, zero_add] at hshift
  have hper_fun : (fun x ↦ G (x + 2 * Real.pi)) = G := funext hper
  rw [hper_fun] at hshift
  linarith

private lemma intervalIntegral_swap_cont {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_param_int {α : Type*} [TopologicalSpace α]
    {F : α × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x : α ↦ ∫ y in a..b, F (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ F (x, y)) hF a b

/-- **Polar-coordinate integration on the annular shell `O_R`** (`R ≥ 2`): for any continuous
`F : ℝ³ → ℝ`, `∫_{O_R} F(x) dx = ∫_{R-1}^R ∫_0^{2π} ∫_0^1 r F(r cos θ, r sin θ, z) dz dθ dr`. -/
theorem integral_slabAnnulus_eq_polar {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : Continuous F) {R : ℝ} (hR : 2 ≤ R) :
    (∫ x in slabAnnulus R, F x) =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        r * F (cylPoint r θ z) := by
  have hS_eq : slabAnnulus R = {x : EuclideanSpace ℝ (Fin 3) |
      (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Icc (0 : ℝ) 1} := by
    ext x; simp only [slabAnnulus_def, Set.mem_ofPred_eq, mem_Icc]
  rw [hS_eq]
  have hpol : (∫ x in {x : EuclideanSpace ℝ (Fin 3) |
      (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Icc (0 : ℝ) 1}, F x) =
      ∫ z in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, ∫ r in (R - 1)..R,
        r * F (cylPoint r θ z) := by
    have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin 3) |
        (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Icc (0 : ℝ) 1} := by
      refine IsCompact.of_isClosed_subset
        ((isClosed_le
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2)
          continuous_const).inter (isClosed_Icc.preimage
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous) |> fun hc ↦
          Metric.isCompact_of_isClosed_isBounded hc ?_)
        ?_ (fun x hx ↦ ⟨hx.2.1, hx.2.2⟩)
      · rw [isBounded_iff_forall_norm_le]
        refine ⟨|R| + 1, fun x hx ↦ ?_⟩
        have hsq : ‖x‖ ^ 2 ≤ (|R| + 1) ^ 2 := by
          rw [← vec3_eta x, norm_sq_vec3]
          have hx01 : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 := hx.1
          have hx2_mem : x 2 ∈ Icc (0 : ℝ) 1 := hx.2
          have hx2 : x 2 ^ 2 ≤ 1 := by nlinarith [hx2_mem.1, hx2_mem.2]
          have hR2 : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
          nlinarith [abs_nonneg R]
        nlinarith [norm_nonneg x, abs_nonneg R]
      · exact (isClosed_le continuous_const
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2)).inter
          ((isClosed_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
            x 0 ^ 2 + x 1 ^ 2) continuous_const).inter
            (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
    let S := {x : EuclideanSpace ℝ (Fin 3) |
      (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Icc (0 : ℝ) 1}
    rw [← integral_indicator hcomp.measurableSet, ← slabCoordEquiv_measurePreserving.integral_comp']
    let g3 : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      if (R - 1) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ R ^ 2 ∧
        q.1 ∈ Icc (0 : ℝ) 1 then F (vec3 q.2.1 q.2.2 q.1) else 0
    have hg3 : (fun q ↦ S.indicator F (slabCoordEquiv q)) = g3 := by
      ext ⟨z, x₁, x₂⟩; rw [slabCoordEquiv_apply]; simp [S, g3, Set.indicator]
    rw [hg3]
    refine (MeasureTheory.integral_prod g3 (by
      rw [← hg3]; exact (slabCoordEquiv_measurePreserving.integrable_comp_emb
        slabCoordEquiv.measurableEmbedding).mpr
        ((hF.continuousOn.integrableOn_compact hcomp).integrable_indicator
          hcomp.measurableSet))).trans ?_
    have hz : (∫ z : ℝ, ∫ p : ℝ × ℝ, g3 (z, p)) =
        ∫ z in (0 : ℝ)..1, ∫ p : ℝ × ℝ,
          if (R - 1) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2
          then F (vec3 p.1 p.2 z) else 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)),
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz_mem : z ∈ Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hz_mem, g3, hz_mem, and_true]
      · simp only [Set.indicator_of_notMem hz_mem, g3, hz_mem, and_false, ↓reduceIte, integral_zero]
    refine hz.trans (intervalIntegral.integral_congr fun z _ ↦ ?_)
    rw [← integral_comp_polarCoord_symm]
    have hpol_eq : (∫ q in polarCoord.target, q.1 •
        (if (R - 1) ^ 2 ≤ (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ∧
            (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ≤ R ^ 2
         then F (vec3 (polarCoord.symm q).1 (polarCoord.symm q).2 z) else 0)) =
        ∫ q in polarCoord.target,
          if q.1 ∈ Icc (R - 1) R then q.1 * F (cylPoint q.1 q.2 z) else 0 := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
      have hr_pos : 0 < q.1 := hq.1
      have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
            = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
          _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem : (R - 1) ^ 2 ≤ q.1 ^ 2 ∧ q.1 ^ 2 ≤ R ^ 2 ↔ q.1 ∈ Icc (R - 1) R :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨(sq_le_sq₀ (by linarith) hr_pos.le).mp h1,
            (sq_le_sq₀ hr_pos.le (by linarith)).mp h2⟩,
         fun ⟨h1, h2⟩ ↦ ⟨(sq_le_sq₀ (by linarith) hr_pos.le).mpr h1,
            (sq_le_sq₀ hr_pos.le (by linarith)).mpr h2⟩⟩
      simp only [polarCoord_symm_apply, hsq, hmem, smul_eq_mul, cylPoint_def]
      split_ifs <;> ring
    rw [hpol_eq, polarCoord_target]
    have hcont_pol : Continuous (fun q : ℝ × ℝ ↦ q.1 * F (cylPoint q.1 q.2 z)) := by
      have hpt : Continuous (fun q : ℝ × ℝ ↦ cylPoint q.1 q.2 z) := by
        have heq : (fun q : ℝ × ℝ ↦ cylPoint q.1 q.2 z) =
            fun q ↦ (q.1 * Real.cos q.2) • EuclideanSpace.single 0 1 +
              (q.1 * Real.sin q.2) • EuclideanSpace.single 1 1 +
              z • EuclideanSpace.single 2 1 := by
          ext q i; fin_cases i <;> simp [cylPoint_def, vec3_apply, EuclideanSpace.single]
        rw [heq]; fun_prop
      exact continuous_fst.mul (hF.comp hpt)
    have hint_pol : IntegrableOn
        (fun q : ℝ × ℝ ↦ if q.1 ∈ Icc (R - 1) R then q.1 * F (cylPoint q.1 q.2 z) else 0)
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      have hind_int : Integrable (fun q : ℝ × ℝ ↦
          if q.1 ∈ Icc (R - 1) R then q.1 * F (cylPoint q.1 q.2 z) else 0)
          (volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (-Real.pi) Real.pi)) := by
        refine (integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Icc)).mp ?_
        have hsub : (Ioi (0 : ℝ) ×ˢ Icc (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ ↦ if q.1 ∈ Icc (R - 1) R then q.1 * F (cylPoint q.1 q.2 z) else 0) =
            (Icc (R - 1) R ×ˢ Icc (-Real.pi) Real.pi).indicator
              (fun q : ℝ × ℝ ↦ q.1 * F (cylPoint q.1 q.2 z)) := by
          ext ⟨r, θ⟩
          simp only [Set.indicator, Set.mem_prod, Set.mem_Ioi, Set.mem_Icc]
          by_cases hθ : -Real.pi ≤ θ ∧ θ ≤ Real.pi
          · by_cases hr : 0 < r
            · simp [hθ, hr]
            · have hnot : ¬(R - 1 ≤ r ∧ r ≤ R) := fun h ↦ by linarith [h.1]
              simp only [hθ, hr, false_and, ↓reduceIte, hnot]
          · simp [hθ]
        rw [hsub, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
        exact hcont_pol.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact IntegrableOn.mono_set hind_int (Set.prod_mono le_rfl Ioo_subset_Icc_self)
    refine (setIntegral_prod _ hint_pol).trans ?_
    dsimp only
    simp_rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a := -Real.pi) (b := Real.pi)),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have h_ind : (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi,
        if r ∈ Icc (R - 1) R then r * F (cylPoint r θ z) else 0) =
        (Icc (R - 1) R).indicator (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, r * F (cylPoint r θ z)) := by
      ext r; by_cases hr : r ∈ Icc (R - 1) R <;> simp [Set.indicator, hr]
    rw [h_ind, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hinter : Icc (R - 1) R ∩ Ioi (0 : ℝ) = Icc (R - 1) R :=
      inter_eq_left.mpr fun x hx ↦ show 0 < x by linarith [hx.1]
    rw [hinter, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : R - 1 ≤ R)]
    exact intervalIntegral_swap_cont (by linarith : R - 1 ≤ R)
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) hcont_pol
  rw [hpol]
  have hcont3 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * F (cylPoint p.1.1 p.1.2 p.2)) := by
    have hpt : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) =
          fun p ↦ (p.1.1 * Real.cos p.1.2) • EuclideanSpace.single 0 1 +
            (p.1.1 * Real.sin p.1.2) • EuclideanSpace.single 1 1 +
            p.2 • EuclideanSpace.single 2 1 := by
        ext p i; fin_cases i <;> simp [cylPoint_def, vec3_apply, EuclideanSpace.single]
      rw [heq]; fun_prop
    exact (continuous_fst.comp continuous_fst).mul (hF.comp hpt)
  have hshift_z (z : ℝ) :
      (∫ θ in (-Real.pi)..Real.pi, ∫ r in (R - 1)..R, r * F (cylPoint r θ z)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (R - 1)..R, r * F (cylPoint r θ z) := by
    refine intervalIntegral_shift_two_pi ?_ fun θ ↦ ?_
    · exact continuous_param_int
        (hcont3.comp ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)) (R - 1) R
    · refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hcp : cylPoint r (θ + 2 * Real.pi) z = cylPoint r θ z := by
        ext i; fin_cases i <;>
          simp [cylPoint_def, vec3_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hcp]
  simp_rw [hshift_z]
  have hswap1 : (∫ z in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ r in (R - 1)..R, r * F (cylPoint r θ z)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        ∫ r in (R - 1)..R, r * F (cylPoint r θ z) := by
    refine intervalIntegral_swap_cont zero_le_one (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (F := fun q : ℝ × ℝ ↦ ∫ r in (R - 1)..R, r * F (cylPoint r q.2 q.1)) ?_
    exact continuous_param_int
      (hcont3.comp ((continuous_snd.prodMk continuous_fst.snd).prodMk continuous_fst.fst))
      (R - 1) R
  rw [hswap1]
  have hswap2 (θ : ℝ) :
      (∫ z in (0 : ℝ)..1, ∫ r in (R - 1)..R, r * F (cylPoint r θ z)) =
        ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, r * F (cylPoint r θ z) :=
    intervalIntegral_swap_cont zero_le_one (by linarith : R - 1 ≤ R)
      (hcont3.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst))
  simp_rw [hswap2]
  exact intervalIntegral_swap_cont (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (by linarith : R - 1 ≤ R)
    (F := fun q : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..1, q.2 * F (cylPoint q.2 q.1 z))
    (continuous_param_int
      (hcont3.comp ((continuous_fst.snd.prodMk continuous_fst.fst).prodMk continuous_snd)) 0 1)


private lemma isCompact_slabAnnulus' (R : ℝ) : IsCompact (slabAnnulus R) := by
  have heq_ann : slabAnnulus R =
      {x : EuclideanSpace ℝ (Fin 3) | (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2} ∩
      ({x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2} ∩
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Icc (0 : ℝ) 1) := by
    ext x; simp [slabAnnulus_def]
  rw [heq_ann]
  refine IsCompact.of_isClosed_subset
    (Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)) ?_)
    ((isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
    (fun x hx ↦ hx.2)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|R| + 1, fun x hx ↦ ?_⟩
  have hx01 : x 0 ^ 2 + x 1 ^ 2 ≤ |R| ^ 2 := by
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 := hx.1
    have hR2 : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
    linarith
  have hx2_mem : x 2 ∈ Icc (0 : ℝ) 1 := hx.2
  have hx2 : x 2 ^ 2 ≤ 1 := by nlinarith [hx2_mem.1, hx2_mem.2]
  have hsq : ‖x‖ ^ 2 ≤ (|R| + 1) ^ 2 := by
    rw [← vec3_eta x, norm_sq_vec3]
    nlinarith [abs_nonneg R]
  nlinarith [norm_nonneg x, abs_nonneg R]

lemma energyFlux_sum_eq_integral
    {δ : ℝ} {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (pR R : ℝ) (hR : 2 ≤ R) :
    (∫ x in slabAnnulus R,
      (⟪radialDerivVecAt u x, u x⟫_ℝ +
       (-(1 / 2 : ℝ) * ((‖u x‖ ^ 2 + ‖b x‖ ^ 2) * radialCompAt u x)) +
       (-(p x - pR) * radialCompAt u x) +
       ⟪u x, b x⟫_ℝ * radialCompAt b x +
       ⟪radialDerivVecAt b x, b x⟫_ℝ +
       δ * ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ)) =
      energyFluxI1 u R + energyFluxI2 u b R + energyFluxI3 u p pR R +
        energyFluxI4 u b R + energyFluxI5 b R + energyFluxI6 δ b R := by
  have hann_comp := isCompact_slabAnnulus' R
  have hcont_ann : ∀ (g : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContinuousOn g (slabAnnulus R) → IntegrableOn g (slabAnnulus R) :=
    fun g hg ↦ hg.integrableOn_compact hann_comp
  have hr_pos_on : ∀ x ∈ slabAnnulus R, Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := fun x hx ↦ by
    have : 0 < x 0 ^ 2 + x 1 ^ 2 := by nlinarith [hx.1]
    exact (Real.sqrt_pos.mpr this).ne'
  have hu_comp : ∀ j : Fin 3, Continuous (fun x ↦ u x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hu.continuous
  have hb_comp : ∀ j : Fin 3, Continuous (fun x ↦ b x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hb.continuous
  have hc_rcomp_u : ContinuousOn (radialCompAt u) (slabAnnulus R) := by
    have heq : radialCompAt u = fun x ↦
        (u x 0 * x 0 + u x 1 * x 1) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := funext (radialCompAt_def u)
    rw [heq]
    exact (((hu_comp 0).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
      ((hu_comp 1).mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).continuousOn.div
      (by fun_prop) hr_pos_on
  have hc_rcomp_b : ContinuousOn (radialCompAt b) (slabAnnulus R) := by
    have heq : radialCompAt b = fun x ↦
        (b x 0 * x 0 + b x 1 * x 1) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := funext (radialCompAt_def b)
    rw [heq]
    exact (((hb_comp 0).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
      ((hb_comp 1).mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).continuousOn.div
      (by fun_prop) hr_pos_on
  have hc_gradcut : ∀ k : Fin 3, ContinuousOn (fun x ↦ gradRadialCutoffAt x k) (slabAnnulus R) :=
    fun k ↦ by
      fin_cases k <;>
        simp only [gradRadialCutoffAt_def, vec3_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (continuous_neg.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).continuousOn.div
          (by fun_prop) hr_pos_on
      · exact (continuous_neg.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).continuousOn.div
          (by fun_prop) hr_pos_on
      · exact continuousOn_const
  have hc_vp_u : ∀ i j : Fin 3, Continuous (fun x ↦ vecPartialDeriv i u x j) := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hc_vp_b : ∀ i j : Fin 3, Continuous (fun x ↦ vecPartialDeriv i b x j) := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hc1 : ContinuousOn (fun x ↦ ⟪radialDerivVecAt u x, u x⟫_ℝ) (slabAnnulus R) := by
    have heq : (fun x ↦ ⟪radialDerivVecAt u x, u x⟫_ℝ) = fun x ↦
        (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) *
          (vecPartialDeriv 0 u x 0 * u x 0 + vecPartialDeriv 0 u x 1 * u x 1 +
            vecPartialDeriv 0 u x 2 * u x 2) +
        (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) *
          (vecPartialDeriv 1 u x 0 * u x 0 + vecPartialDeriv 1 u x 1 * u x 1 +
            vecPartialDeriv 1 u x 2 * u x 2) := by
      funext x; simp only [radialDerivVecAt_def]
      rw [← vec3_eta (u x), ← vec3_eta (vecPartialDeriv 0 u x), ← vec3_eta (vecPartialDeriv 1 u x)]
      simp only [smul_vec3, vec3_add, inner_vec3, vec3_zero, vec3_one, vec3_two]
      ring
    rw [heq]
    have hs0 : Continuous (fun x ↦ vecPartialDeriv 0 u x 0 * u x 0 +
        vecPartialDeriv 0 u x 1 * u x 1 + vecPartialDeriv 0 u x 2 * u x 2) :=
      (((hc_vp_u 0 0).mul (hu_comp 0)).add ((hc_vp_u 0 1).mul (hu_comp 1))).add
        ((hc_vp_u 0 2).mul (hu_comp 2))
    have hs1 : Continuous (fun x ↦ vecPartialDeriv 1 u x 0 * u x 0 +
        vecPartialDeriv 1 u x 1 * u x 1 + vecPartialDeriv 1 u x 2 * u x 2) :=
      (((hc_vp_u 1 0).mul (hu_comp 0)).add ((hc_vp_u 1 1).mul (hu_comp 1))).add
        ((hc_vp_u 1 2).mul (hu_comp 2))
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn.div
      (by fun_prop) hr_pos_on).mul hs0.continuousOn).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousOn.div
        (by fun_prop) hr_pos_on).mul hs1.continuousOn)
  have hc2 : ContinuousOn (fun x ↦ -(1 / 2 : ℝ) * ((‖u x‖ ^ 2 + ‖b x‖ ^ 2) * radialCompAt u x))
      (slabAnnulus R) :=
    continuousOn_const.mul
      ((((hu.continuous.norm.pow 2).add (hb.continuous.norm.pow 2)).continuousOn).mul hc_rcomp_u)
  have hc3 : ContinuousOn (fun x ↦ -(p x - pR) * radialCompAt u x) (slabAnnulus R) :=
    (((hp.continuous.sub continuous_const).neg).continuousOn).mul hc_rcomp_u
  have hc4 : ContinuousOn (fun x ↦ ⟪u x, b x⟫_ℝ * radialCompAt b x) (slabAnnulus R) :=
    (hu.continuous.inner hb.continuous).continuousOn.mul hc_rcomp_b
  have hc5 : ContinuousOn (fun x ↦ ⟪radialDerivVecAt b x, b x⟫_ℝ) (slabAnnulus R) := by
    have heq : (fun x ↦ ⟪radialDerivVecAt b x, b x⟫_ℝ) = fun x ↦
        (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) *
          (vecPartialDeriv 0 b x 0 * b x 0 + vecPartialDeriv 0 b x 1 * b x 1 +
            vecPartialDeriv 0 b x 2 * b x 2) +
        (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) *
          (vecPartialDeriv 1 b x 0 * b x 0 + vecPartialDeriv 1 b x 1 * b x 1 +
            vecPartialDeriv 1 b x 2 * b x 2) := by
      funext x; simp only [radialDerivVecAt_def]
      rw [← vec3_eta (b x), ← vec3_eta (vecPartialDeriv 0 b x), ← vec3_eta (vecPartialDeriv 1 b x)]
      simp only [smul_vec3, vec3_add, inner_vec3, vec3_zero, vec3_one, vec3_two]
      ring
    rw [heq]
    have hs0 : Continuous (fun x ↦ vecPartialDeriv 0 b x 0 * b x 0 +
        vecPartialDeriv 0 b x 1 * b x 1 + vecPartialDeriv 0 b x 2 * b x 2) :=
      (((hc_vp_b 0 0).mul (hb_comp 0)).add ((hc_vp_b 0 1).mul (hb_comp 1))).add
        ((hc_vp_b 0 2).mul (hb_comp 2))
    have hs1 : Continuous (fun x ↦ vecPartialDeriv 1 b x 0 * b x 0 +
        vecPartialDeriv 1 b x 1 * b x 1 + vecPartialDeriv 1 b x 2 * b x 2) :=
      (((hc_vp_b 1 0).mul (hb_comp 0)).add ((hc_vp_b 1 1).mul (hb_comp 1))).add
        ((hc_vp_b 1 2).mul (hb_comp 2))
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn.div
      (by fun_prop) hr_pos_on).mul hs0.continuousOn).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousOn.div
        (by fun_prop) hr_pos_on).mul hs1.continuousOn)
  have hcurl_c : ∀ k : Fin 3, Continuous (fun x ↦ curl3 b x k) := fun k ↦ by
    have hpd : ∀ i j : Fin 3, Continuous (fun x ↦ partialDeriv i (fun y ↦ b y j) x) := fun i j ↦ by
      have heq : (fun x ↦ partialDeriv i (fun y ↦ b y j) x) =
          fun x ↦ vecPartialDeriv i b x j :=
        funext fun x ↦ (vecPartialDeriv_coord (hb.differentiable (by simp) x) i j).symm
      rw [heq]; exact hc_vp_b i j
    fin_cases k
    · change Continuous fun x ↦ curl3 b x 0
      have heq : (fun x ↦ curl3 b x 0) =
          fun x ↦ partialDeriv 1 (fun y ↦ b y 2) x - partialDeriv 2 (fun y ↦ b y 1) x := by
        funext x; simp [curl3_def]
      rw [heq]; exact (hpd 1 2).sub (hpd 2 1)
    · change Continuous fun x ↦ curl3 b x 1
      have heq : (fun x ↦ curl3 b x 1) =
          fun x ↦ partialDeriv 2 (fun y ↦ b y 0) x - partialDeriv 0 (fun y ↦ b y 2) x := by
        funext x; simp [curl3_def]
      rw [heq]; exact (hpd 2 0).sub (hpd 0 2)
    · change Continuous fun x ↦ curl3 b x 2
      have heq : (fun x ↦ curl3 b x 2) =
          fun x ↦ partialDeriv 0 (fun y ↦ b y 1) x - partialDeriv 1 (fun y ↦ b y 0) x := by
        funext x; simp [curl3_def]
      rw [heq]; exact (hpd 0 1).sub (hpd 1 0)
  have hc6 : ContinuousOn (fun x ↦
      δ * ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ) (slabAnnulus R) := by
    have heq : (fun x ↦
        δ * ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ) =
        fun x ↦ δ *
          ((curl3 b x 1 * b x 2 - curl3 b x 2 * b x 1) *
            (gradRadialCutoffAt x 1 * b x 2 - gradRadialCutoffAt x 2 * b x 1) +
           (curl3 b x 2 * b x 0 - curl3 b x 0 * b x 2) *
            (gradRadialCutoffAt x 2 * b x 0 - gradRadialCutoffAt x 0 * b x 2) +
           (curl3 b x 0 * b x 1 - curl3 b x 1 * b x 0) *
            (gradRadialCutoffAt x 0 * b x 1 - gradRadialCutoffAt x 1 * b x 0)) := by
      funext x; simp only [cross3_def, inner_vec3]
    rw [heq]
    exact continuousOn_const.mul
      ((((((hcurl_c 1).mul (hb_comp 2)).sub ((hcurl_c 2).mul (hb_comp 1))).continuousOn.mul
        (((hc_gradcut 1).mul (hb_comp 2).continuousOn).sub
          ((hc_gradcut 2).mul (hb_comp 1).continuousOn))).add
        (((((hcurl_c 2).mul (hb_comp 0)).sub ((hcurl_c 0).mul (hb_comp 2))).continuousOn.mul
          (((hc_gradcut 2).mul (hb_comp 0).continuousOn).sub
            ((hc_gradcut 0).mul (hb_comp 2).continuousOn))))).add
        (((((hcurl_c 0).mul (hb_comp 1)).sub ((hcurl_c 1).mul (hb_comp 0))).continuousOn.mul
          (((hc_gradcut 0).mul (hb_comp 1).continuousOn).sub
            ((hc_gradcut 1).mul (hb_comp 0).continuousOn)))))
  let f1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪radialDerivVecAt u x, u x⟫_ℝ
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ -(1 / 2 : ℝ) * ((‖u x‖ ^ 2 + ‖b x‖ ^ 2) * radialCompAt u x)
  let f3 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(p x - pR) * radialCompAt u x
  let f4 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪u x, b x⟫_ℝ * radialCompAt b x
  let f5 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪radialDerivVecAt b x, b x⟫_ℝ
  let f6 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ δ * ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ
  have h15 := integral_add (hcont_ann f1 hc1) (hcont_ann f2 hc2)
  have h153 := integral_add (hcont_ann (f1 + f2) (hc1.add hc2)) (hcont_ann f3 hc3)
  have h1534 := integral_add (hcont_ann ((f1 + f2) + f3) ((hc1.add hc2).add hc3)) (hcont_ann f4 hc4)
  have h15345 := integral_add
    (hcont_ann (((f1 + f2) + f3) + f4) (((hc1.add hc2).add hc3).add hc4)) (hcont_ann f5 hc5)
  have h153456 := integral_add
    (hcont_ann ((((f1 + f2) + f3) + f4) + f5) ((((hc1.add hc2).add hc3).add hc4).add hc5))
    (hcont_ann f6 hc6)
  simp only [Pi.add_apply] at h15 h153 h1534 h15345 h153456
  change (∫ x in slabAnnulus R, (f1 x + f2 x + f3 x + f4 x + f5 x) + f6 x) = _
  rw [h153456, h15345, h1534, h153, h15]
  simp only [f1, f2, f3, f4, f5, f6, energyFluxI1_def, energyFluxI2_def, energyFluxI3_def,
    energyFluxI4_def, energyFluxI5_def, energyFluxI6_def]
  rw [integral_const_mul, integral_const_mul]
  have h3_eq : (∫ x in slabAnnulus R, -(p x - pR) * radialCompAt u x) =
      -∫ x in slabAnnulus R, (p x - pR) * radialCompAt u x := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [h3_eq]


end CutoffEnergyPolar

end Papers.arxiv_2212_05809
