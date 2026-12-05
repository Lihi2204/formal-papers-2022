/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.Defs
public import Papers.arxiv_2203_16808.PeriodicBVP
public import Papers.arxiv_2203_16808.NearIdentityShift

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Compact Bounds and Lipschitz Estimates for the Shifted System (`arXiv:2203.16808v1`)

Uniform compact boundedness and Lipschitz continuity estimates for the transformed fast-time
vector fields `shiftedV1`, `shiftedV2`, `shiftedH1`, `shiftedH2` and remainder terms `shiftedV3`,
`shiftedH3` preceding Lemma B.2 (`\thlabel{lem:A}`) in Appendix B of Abdelgalil, Eldesoukey, and
Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking*
(`arXiv:2203.16808v1`, `3d_source_seeking.tex`).

## Main declarations

* `Papers.arxiv_2203_16808.IsRegularSingPert.exists_shifted_bounds`: uniform compact boundedness
  and Lipschitz bounds for `v₁, v₂, h₁, h₂` and remainder bounds `‖v₃‖ ≤ B_{v₃}`,
  `‖h₃‖ ≤ B_{h₃} + C_{h₃} ε⁻¹` uniformly in `t₀, τ ∈ ℝ` and `ε ∈ (0, ε₀]`.
* `Papers.arxiv_2203_16808.IsRegularSingPert.exists_shiftedV3_lipschitz`: compact Lipschitz
  continuity of `shiftedV3` for fixed `(ε, t₀, [a, b])`.
* `Papers.arxiv_2203_16808.IsRegularSingPert.exists_shifted_lipschitz`: compact Lipschitz
  continuity of both `shiftedV3` and `shiftedH3` for fixed `(ε, t₀, [a, b])` under one additional
  spatial derivative.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`, Appendix B):
  - Compact Lipschitz and remainder bounds preceding `\thlabel{lem:A}`:
    `Papers.arxiv_2203_16808.IsRegularSingPert.exists_shifted_bounds`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.exists_shiftedV3_lipschitz`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.exists_shifted_lipschitz`.

## Formalization Notes

1. In  (`arXiv:2203.16808v1`, line 388), `h₂` evaluates
   `∂_w g₁(x, w, τ)|_{w = φ₀(x)}` at `φ₀(x)` rather than `z + φ₀(x)`, leaving an
   `ε² (∂_w g₁(x, z + φ₀(x), θ) - ∂_w g₁(x, φ₀(x), θ)) φ₁(x, θ)` contribution in `ε³ h₃`;
   accordingly `‖h₃‖ ≤ B_{h₃} + C_{h₃} ε⁻¹` on compact sets.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2203_16808

universe u

/-! ### 4. Uniform Compact Bounds and Lipschitz Estimates -/

section IntegralTaylor

private lemma integral_fderiv_snd_taylor {E₀ F₀ G₀ : Type u}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀]
    {f : E₀ → F₀ → ℝ → G₀} (hf : ContDiffSpatial 2 f) (x : E₀) (y₀ φ₁ φ₂ : F₀) (ε θ : ℝ) :
    let δ := ε • φ₁ + (ε ^ 2) • φ₂
    f x (y₀ + δ) θ - f x y₀ θ - fderiv ℝ (fun w ↦ f x w θ) y₀ (ε • φ₁) =
      ε • (∫ s in (0 : ℝ)..1,
        (fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ f x w θ) y₀) φ₁) +
      (ε ^ 2) • (∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₂) := by
  intro δ
  have hdiff_y : ContDiff ℝ 1 (fun w ↦ f x w θ) :=
    ((hf.of_le (by decide)).contDiff θ).comp (contDiff_const.prodMk contDiff_id)
  have hC_eval (v : F₀) : Continuous (fun s : ℝ ↦ fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) v) := by
    have hmap : Continuous (fun s : ℝ ↦ ((x, y₀ + s • δ), θ)) :=
      (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).prodMk
        continuous_const
    exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F₀) (F := G₀)).continuous).comp
      (((hf.fderiv_snd.continuous).comp hmap).prodMk continuous_const)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ f x (y₀ + r • δ) θ)
      (fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) δ) s := fun s _ ↦
    (((hdiff_y.differentiable (by decide)).differentiableAt).hasFDerivAt).comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id' s).smul_const δ).const_add y₀)
  have hftc : f x (y₀ + δ) θ - f x y₀ θ =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) δ := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hC_eval δ).intervalIntegrable 0 1)).symm
  have hsplit : ∀ s : ℝ, fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) δ =
      ε • fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₁ +
        (ε ^ 2) • fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₂ := fun s ↦ by
    dsimp [δ]; rw [map_add, map_smul, map_smul]
  simp_rw [hftc, hsplit]
  rw [intervalIntegral.integral_add
    (f := fun s ↦ ε • fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₁)
    (g := fun s ↦ (ε ^ 2) • fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₂)
    ((continuous_const.smul (hC_eval φ₁)).intervalIntegrable 0 1)
    ((continuous_const.smul (hC_eval φ₂)).intervalIntegrable 0 1),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hconst_int : (fderiv ℝ (fun w ↦ f x w θ) y₀) (ε • φ₁) =
      ε • ∫ _ : ℝ in (0 : ℝ)..1, (fderiv ℝ (fun w ↦ f x w θ) y₀) φ₁ := by
    simp [intervalIntegral.integral_const, map_smul]
  rw [hconst_int, add_sub_right_comm, ← smul_sub,
    ← intervalIntegral.integral_sub ((hC_eval φ₁).intervalIntegrable 0 1) intervalIntegrable_const]
  simp only [sub_apply]

end IntegralTaylor

section UniformBoundsAndLipschitz

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private lemma shiftedV3_eq_taylor [CompleteSpace E] {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F}
    (hf₁ : ContDiffSpatial 2 f₁) {t₀ ε : ℝ} (hε : 0 < ε) (x : E) (z : F) (τ : ℝ) :
    let θ := τ + (ε ^ 2)⁻¹ * t₀; let y₀ := z + φ₀ x
    let φ₁ := reducedPhi1 φ₀ A T f₁ g₁ x θ; let φ₂ := reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x θ
    let δ := ε • φ₁ + (ε ^ 2) • φ₂
    shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ =
      ε⁻¹ • (∫ s in (0 : ℝ)..1, (reducedC f₁ x (y₀ + s • δ) θ - reducedC f₁ x y₀ θ) φ₁) +
      (∫ s in (0 : ℝ)..1, reducedC f₁ x (y₀ + s • δ) θ φ₂) +
      ε⁻¹ • (f₂ x (y₀ + δ) θ - f₂ x y₀ θ) + f₃ x (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ := by
  intro θ y₀ φ₁ φ₂ δ
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'; have hε3 : ε ^ 3 ≠ 0 := pow_ne_zero 3 hε.ne'
  have hsqrt : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hε.le]
  have htime : (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ) = θ := by
    dsimp [θ]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul, add_comm]
  have hy_eq : nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z θ = y₀ + δ := by
    simp only [nearIdY_def, y₀, δ, φ₁, φ₂]; abel
  have h2_1 : (ε ^ 2) * ε⁻¹ = ε := by rw [sq, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]
  have h3_2 : (ε ^ 3) * ε⁻¹ = ε ^ 2 := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]
  simp only [shiftedV3_def, exactTauRHSX_def, shiftedV1_def, shiftedV2_def, singPertTotalX_def,
    singPertFastVectorField_def]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hε).elim, hy_eq]
  simp only [hsqrt, inv_inv, htime, smul_add, smul_smul, h2_1]
  have hsub1 : ε • (f₁ x (y₀ + δ) θ - f₁ x y₀ θ - reducedC f₁ x y₀ θ (ε • φ₁)) =
      (ε ^ 3) • (ε⁻¹ •
        (∫ s in (0 : ℝ)..1, (reducedC f₁ x (y₀ + s • δ) θ - reducedC f₁ x y₀ θ) φ₁)) +
        (ε ^ 3) • (∫ s in (0 : ℝ)..1, reducedC f₁ x (y₀ + s • δ) θ φ₂) := by
    simp only [reducedC_def]
    rw [integral_fderiv_snd_taylor hf₁ x y₀ φ₁ φ₂ ε θ, smul_add,
      smul_smul, smul_smul, smul_smul, ← sq, ← pow_succ', h3_2]
  have hsub2 : (ε ^ 2) • (f₂ x (y₀ + δ) θ - f₂ x y₀ θ) =
      (ε ^ 3) • (ε⁻¹ • (f₂ x (y₀ + δ) θ - f₂ x y₀ θ)) := by rw [smul_smul, h3_2]
  have hinner : ε • f₁ x (y₀ + δ) θ + (ε ^ 2) • f₂ x (y₀ + δ) θ +
      (ε ^ 2 * ε) • f₃ x (y₀ + δ) (t₀ + ε ^ 2 * τ) (ε ^ 2)⁻¹ -
      (ε • f₁ x y₀ θ + (ε ^ 2) • (f₂ x y₀ θ + reducedC f₁ x y₀ θ φ₁)) =
      (ε ^ 3) • (ε⁻¹ •
          (∫ s in (0 : ℝ)..1, (reducedC f₁ x (y₀ + s • δ) θ - reducedC f₁ x y₀ θ) φ₁) +
        (∫ s in (0 : ℝ)..1, reducedC f₁ x (y₀ + s • δ) θ φ₂) +
        ε⁻¹ • (f₂ x (y₀ + δ) θ - f₂ x y₀ θ) + f₃ x (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹) := by
    calc _ = ε • (f₁ x (y₀ + δ) θ - f₁ x y₀ θ - reducedC f₁ x y₀ θ (ε • φ₁)) +
            (ε ^ 2) • (f₂ x (y₀ + δ) θ - f₂ x y₀ θ) +
            (ε ^ 3) • f₃ x (y₀ + δ) (t₀ + ε ^ 2 * τ) (ε ^ 2)⁻¹ := by
          rw [← pow_succ]; simp only [map_smul, smul_add, smul_sub, smul_smul, ← sq]; abel
      _ = _ := by
          conv_lhs => rw [hsub1, hsub2]
          simp only [← smul_add]
  dsimp only [θ, y₀, φ₁, φ₂] at hinner ⊢
  rw [smul_add (ε ^ 2) (f₂ x (z + φ₀ x) _) _] at hinner
  rw [hinner, smul_smul, inv_mul_cancel₀ hε3, one_smul]

private lemma shiftedH3_eq_taylor {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    (hg₁ : ContDiffSpatial 2 g₁) {t₀ ε : ℝ} (hε : 0 < ε) (x : E) (z : F) (τ : ℝ) :
    let θ := τ + (ε ^ 2)⁻¹ * t₀; let y₀ := z + φ₀ x
    let φ₁ := reducedPhi1 φ₀ A T f₁ g₁ x θ; let φ₂ := reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x θ
    let δ := ε • φ₁ + (ε ^ 2) • φ₂; let dx := exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε x z τ
    shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε x z τ =
      ε⁻¹ • (∫ s in (0 : ℝ)..1,
        (fderiv ℝ (fun w ↦ g₁ x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ g₁ x w θ) y₀) φ₁) +
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ g₁ x w θ) (y₀ + s • δ) φ₂) +
      ε⁻¹ • ((fderiv ℝ (fun w ↦ g₁ x w θ) y₀ - fderiv ℝ (fun w ↦ g₁ x w θ) (φ₀ x)) φ₁) +
      ε⁻¹ • (g₂ x (y₀ + δ) θ - g₂ x y₀ θ) -
      (ε ^ 3)⁻¹ • fderiv ℝ φ₀ x (dx - ε • f₁ x y₀ θ - (ε ^ 2) • f₂ x y₀ θ) -
      (ε ^ 2)⁻¹ • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x (dx - ε • f₁ x y₀ θ) -
      ε⁻¹ • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx +
      g₃ x (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ := by
  intro θ y₀ φ₁ φ₂ δ dx
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'; have hε3 : ε ^ 3 ≠ 0 := pow_ne_zero 3 hε.ne'
  have hsqrt : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hε.le]
  have htime : (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ) = θ := by
    dsimp [θ]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul, add_comm]
  have hy_eq : nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x z θ = y₀ + δ := by
    simp only [nearIdY_def, y₀, δ, φ₁, φ₂]; abel
  have hy_sub : (y₀ + δ) - φ₀ x = z + ε • φ₁ + (ε ^ 2) • φ₂ := by dsimp [y₀, δ]; abel
  have h1_c : (ε ^ 2) * ((ε ^ 2)⁻¹ * ε) = ε := by rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul]
  have h2_c : (ε ^ 2) * ε⁻¹ = ε := by rw [sq, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]
  have h3_2 : (ε ^ 3) * ε⁻¹ = ε ^ 2 := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]
  simp only [shiftedH3_def, exactTauRHSZ_def, shiftedH1_def, shiftedH2_def, singPertTotalY_def,
    singPertBoundaryVectorField_def]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hε).elim, hy_eq, hy_sub]
  simp only [hsqrt, htime, inv_inv, h1_c, h2_c, map_add, map_smul, smul_add, smul_smul,
    mul_inv_cancel₀ hε2, inv_mul_cancel₀ hε2, one_smul]
  have hsub1 : ε • (g₁ x (y₀ + δ) θ - g₁ x y₀ θ - fderiv ℝ (fun w ↦ g₁ x w θ) y₀ (ε • φ₁)) =
      (ε ^ 3) • (ε⁻¹ • (∫ s in (0 : ℝ)..1,
        (fderiv ℝ (fun w ↦ g₁ x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ g₁ x w θ) y₀) φ₁)) +
        (ε ^ 3) • (∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ g₁ x w θ) (y₀ + s • δ) φ₂) := by
    rw [integral_fderiv_snd_taylor hg₁ x y₀ φ₁ φ₂ ε θ, smul_add, smul_smul, smul_smul,
      smul_smul, ← sq, ← pow_succ', h3_2]
  have hsub_cg : (ε ^ 2) • (fderiv ℝ (fun w ↦ g₁ x w θ) y₀ φ₁ -
      fderiv ℝ (fun w ↦ g₁ x w θ) (φ₀ x) φ₁) = (ε ^ 3) • (ε⁻¹ •
        ((fderiv ℝ (fun w ↦ g₁ x w θ) y₀ - fderiv ℝ (fun w ↦ g₁ x w θ) (φ₀ x)) φ₁)) := by
    rw [smul_smul, h3_2, sub_apply]
  have hsub_g2 : (ε ^ 2) • (g₂ x (y₀ + δ) θ - g₂ x y₀ θ) =
      (ε ^ 3) • (ε⁻¹ • (g₂ x (y₀ + δ) θ - g₂ x y₀ θ)) := by rw [smul_smul, h3_2]
  have hsub_d0 : fderiv ℝ φ₀ x (dx - ε • f₁ x y₀ θ - (ε ^ 2) • f₂ x y₀ θ) = (ε ^ 3) •
      ((ε ^ 3)⁻¹ • fderiv ℝ φ₀ x (dx - ε • f₁ x y₀ θ - (ε ^ 2) • f₂ x y₀ θ)) := by
    rw [smul_smul, mul_inv_cancel₀ hε3, one_smul]
  have hsub_d1 : ε • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x (dx - ε • f₁ x y₀ θ) =
      (ε ^ 3) • ((ε ^ 2)⁻¹ • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x
        (dx - ε • f₁ x y₀ θ)) := by
    rw [smul_smul, pow_succ, mul_comm (ε ^ 2) ε, mul_assoc, mul_inv_cancel₀ hε2, mul_one]
  have hsub_d2 : (ε ^ 2) • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx =
      (ε ^ 3) • (ε⁻¹ • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx) := by
    rw [smul_smul, h3_2]
  have hinner : (A z + ε • A φ₁ + (ε ^ 2) • A φ₂) + ε • g₁ x (y₀ + δ) θ +
      (ε ^ 2) • g₂ x (y₀ + δ) θ + (ε ^ 2 * ε) • g₃ x (y₀ + δ) (t₀ + ε ^ 2 * τ) (ε ^ 2)⁻¹ -
      fderiv ℝ φ₀ x dx - ε • (A φ₁ + reducedB1 φ₀ f₁ g₁ x θ) -
      ε • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x dx -
      (ε ^ 2) • (A φ₂ + reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x θ) -
      (ε ^ 2) • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx -
      (A z + ε • (g₁ x y₀ θ - fderiv ℝ φ₀ x (f₁ x y₀ θ) - reducedB1 φ₀ f₁ g₁ x θ) +
        (ε ^ 2) • (g₂ x y₀ θ - fderiv ℝ φ₀ x (f₂ x y₀ θ) -
          fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x (f₁ x y₀ θ) +
          fderiv ℝ (fun w ↦ g₁ x w θ) (φ₀ x) φ₁ - reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x θ)) =
      (ε ^ 3) • (ε⁻¹ • (∫ s in (0 : ℝ)..1,
        (fderiv ℝ (fun w ↦ g₁ x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ g₁ x w θ) y₀) φ₁) +
        (∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ g₁ x w θ) (y₀ + s • δ) φ₂) +
        ε⁻¹ • ((fderiv ℝ (fun w ↦ g₁ x w θ) y₀ - fderiv ℝ (fun w ↦ g₁ x w θ) (φ₀ x)) φ₁) +
        ε⁻¹ • (g₂ x (y₀ + δ) θ - g₂ x y₀ θ) -
        (ε ^ 3)⁻¹ • fderiv ℝ φ₀ x (dx - ε • f₁ x y₀ θ - (ε ^ 2) • f₂ x y₀ θ) -
        (ε ^ 2)⁻¹ • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x (dx - ε • f₁ x y₀ θ) -
        ε⁻¹ • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx +
        g₃ x (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹) := by
    calc _ = ε • (g₁ x (y₀ + δ) θ - g₁ x y₀ θ - fderiv ℝ (fun w ↦ g₁ x w θ) y₀ (ε • φ₁)) +
            (ε ^ 2) • (fderiv ℝ (fun w ↦ g₁ x w θ) y₀ φ₁ - fderiv ℝ (fun w ↦ g₁ x w θ) (φ₀ x) φ₁) +
            (ε ^ 2) • (g₂ x (y₀ + δ) θ - g₂ x y₀ θ) -
            fderiv ℝ φ₀ x (dx - ε • f₁ x y₀ θ - (ε ^ 2) • f₂ x y₀ θ) -
            ε • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) x (dx - ε • f₁ x y₀ θ) -
            (ε ^ 2) • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) x dx +
            (ε ^ 3) • g₃ x (y₀ + δ) (t₀ + ε ^ 2 * τ) (ε ^ 2)⁻¹ := by
          rw [← pow_succ]; simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul, ← sq]; abel
      _ = _ := by
          conv_lhs => rw [hsub1, hsub_cg, hsub_g2, hsub_d0, hsub_d1, hsub_d2]
          simp only [← smul_add, ← smul_sub]
  dsimp only [θ, y₀, φ₁, φ₂, dx] at hinner ⊢
  rw [smul_add ε (A _) _, smul_add (ε ^ 2) (A _) _] at hinner
  rw [hinner, smul_smul, inv_mul_cancel₀ hε3, one_smul]

private noncomputable def chooseBound {P : ℝ → Prop} (h : ∃ x, P x) : {x : ℝ // P x} := by
  classical exact ⟨Classical.choose h, Classical.choose_spec h⟩

private lemma sub_add3 {G : Type*} [AddCommGroup G] (u₁ u₂ u₃ w₁ w₂ w₃ : G) :
    (u₁ + u₂ + u₃) - (w₁ + w₂ + w₃) = (u₁ - w₁) + (u₂ - w₂) + (u₃ - w₃) := by abel

private lemma norm_add3_le {G : Type*} [NormedAddCommGroup G] (a b c : G) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private lemma norm_add4_le {G : Type*} [NormedAddCommGroup G] (a b c d : G) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add3_le _ _ _) le_rfl)

private lemma norm_smul_le_of_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c B : ℝ} {u : G} (hc : 0 ≤ c) (h : ‖u‖ ≤ B) : ‖c • u‖ ≤ c * B := by
  rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left h hc

private lemma norm_smul_sub_smul_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c L d : ℝ} {u₁ u₂ : G} (hc : 0 ≤ c) (h : ‖u₁ - u₂‖ ≤ L * d) :
    ‖c • u₁ - c • u₂‖ ≤ (c * L) * d := by
  rw [← smul_sub]; exact (norm_smul_le_of_le hc h).trans_eq (by ring)

private lemma norm_clm_apply_sub_le {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (M₁ M₂ : G₁ →L[ℝ] G₂) (u₁ u₂ : G₁) :
    ‖M₁ u₁ - M₂ u₂‖ ≤ ‖M₁‖ * ‖u₁ - u₂‖ + ‖M₁ - M₂‖ * ‖u₂‖ := by
  calc ‖M₁ u₁ - M₂ u₂‖ = ‖M₁ (u₁ - u₂) + (M₁ - M₂) u₂‖ := by congr 1; simp [map_sub]
    _ ≤ ‖M₁‖ * ‖u₁ - u₂‖ + ‖M₁ - M₂‖ * ‖u₂‖ :=
      (norm_add_le _ _).trans (add_le_add (M₁.le_opNorm _) ((M₁ - M₂).le_opNorm _))

private lemma norm_inv_pow_smul_clm_apply_le {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    {M : G₁ →L[ℝ] G₂} {u : G₁} {ε B C : ℝ} (k : ℕ) (hε : 0 < ε) (hB0 : 0 ≤ B)
    (hM : ‖M‖ ≤ B) (hu : ‖u‖ ≤ (ε ^ k) * C) : ‖(ε ^ k)⁻¹ • M u‖ ≤ B * C := by
  have h1 := (ContinuousLinearMap.le_opNorm M u).trans (mul_le_mul hM hu (norm_nonneg u) hB0)
  exact (norm_smul_le_of_le (inv_nonneg.mpr (pow_nonneg hε.le k)) h1).trans_eq
    (by calc (ε ^ k)⁻¹ * (B * (ε ^ k * C)) = B * ((ε ^ k)⁻¹ * ε ^ k) * C := by ring
      _ = B * C := by rw [inv_mul_cancel₀ (pow_ne_zero k hε.ne'), mul_one])

private lemma norm_inv_smul_integral_fderiv_snd_sub_le {E₀ F₀ G₀ : Type*}
    [NormedAddCommGroup E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
    {f : E₀ → F₀ → ℝ → G₀} {K_tube : Set (E₀ × F₀)} {LC R_δ Bφ₁ ε : ℝ}
    (hLC0 : 0 ≤ LC) (hR0 : 0 ≤ R_δ) (hε : 0 < ε)
    (hLC : ∀ θ : ℝ, ∀ p ∈ K_tube, ∀ q ∈ K_tube,
      ‖fderiv ℝ (fun w ↦ f p.1 w θ) p.2 - fderiv ℝ (fun w ↦ f q.1 w θ) q.2‖ ≤ LC * ‖p - q‖)
    {x : E₀} {y₀ δ φ₁ : F₀} {θ : ℝ}
    (hy₀ : (x, y₀) ∈ K_tube) (hmem : ∀ s ∈ Icc (0 : ℝ) 1, (x, y₀ + s • δ) ∈ K_tube)
    (hδ : ‖δ‖ ≤ ε * R_δ) (hφ : ‖φ₁‖ ≤ Bφ₁) :
    ‖ε⁻¹ • ∫ s in (0 : ℝ)..1,
      (fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ f x w θ) y₀) φ₁‖ ≤
      LC * R_δ * Bφ₁ := by
  have hb : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖(fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ f x w θ) y₀) φ₁‖ ≤
        LC * (ε * R_δ) * Bφ₁ := by
    intro s hs; rw [uIoc_of_le zero_le_one] at hs
    have hds : ‖(x, y₀ + s • δ) - (x, y₀)‖ ≤ ε * R_δ := by
      rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _),
        Prod.snd_sub, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans (by simpa using hδ)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hLC θ (x, y₀ + s • δ) (hmem s ⟨hs.1.le, hs.2⟩) (x, y₀) hy₀).trans
        (mul_le_mul_of_nonneg_left hds hLC0)) hφ (norm_nonneg _)
        (mul_nonneg hLC0 (mul_nonneg hε.le hR0)))
  have hint : ‖∫ s in (0 : ℝ)..1,
      (fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) - fderiv ℝ (fun w ↦ f x w θ) y₀) φ₁‖ ≤
      LC * (ε * R_δ) * Bφ₁ :=
    (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by simp)
  exact (norm_smul_le_of_le (inv_nonneg.mpr hε.le) hint).trans_eq
    (by calc ε⁻¹ * (LC * (ε * R_δ) * Bφ₁) = (ε⁻¹ * ε) * (LC * R_δ * Bφ₁) := by ring
      _ = LC * R_δ * Bφ₁ := by rw [inv_mul_cancel₀ hε.ne', one_mul])

private lemma norm_integral_fderiv_snd_le {E₀ F₀ G₀ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
    {f : E₀ → F₀ → ℝ → G₀} {K_tube : Set (E₀ × F₀)} {BC Bφ₂ : ℝ} (hBC0 : 0 ≤ BC)
    (hBC : ∀ p ∈ K_tube, ∀ θ : ℝ, ‖fderiv ℝ (fun w ↦ f p.1 w θ) p.2‖ ≤ BC)
    {x : E₀} {y₀ δ φ₂ : F₀} {θ : ℝ}
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, (x, y₀ + s • δ) ∈ K_tube) (hφ : ‖φ₂‖ ≤ Bφ₂) :
    ‖∫ s in (0 : ℝ)..1, fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₂‖ ≤ BC * Bφ₂ := by
  have hb : ∀ s ∈ uIoc (0 : ℝ) 1, ‖fderiv ℝ (fun w ↦ f x w θ) (y₀ + s • δ) φ₂‖ ≤ BC * Bφ₂ := by
    intro s hs; rw [uIoc_of_le zero_le_one] at hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hBC (x, y₀ + s • δ) (hmem s ⟨hs.1.le, hs.2⟩) θ) hφ (norm_nonneg _) hBC0)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by simp)

private structure TubeBounds (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (K : Set (E × F)) where
  K_tube : Set (E × F)
  compact : IsCompact K_tube
  (Bφ₁ Bφ₂ R_δ L_Y : ℝ)
  hBφ₁0 : 0 ≤ Bφ₁
  hBφ₂0 : 0 ≤ Bφ₂
  hR_δ0 : 0 ≤ R_δ
  hLY0 : 0 ≤ L_Y
  hy₀_mem : ∀ {p}, p ∈ K → (p.1, p.2 + φ₀ p.1) ∈ K_tube
  hφ₀_mem : ∀ {p}, p ∈ K → (p.1, φ₀ p.1) ∈ K_tube
  hy1_mem : ∀ {ε}, ε ∈ Ioc (0 : ℝ) 1 → ∀ θ : ℝ, ∀ {p}, p ∈ K →
    (p.1, nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p.1 p.2 θ) ∈ K_tube
  hmem_s : ∀ {ε}, ε ∈ Ioc (0 : ℝ) 1 → ∀ θ : ℝ, ∀ {p}, p ∈ K → ∀ s ∈ Icc (0 : ℝ) 1,
    (p.1, (p.2 + φ₀ p.1) + s • (ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ +
      (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ)) ∈ K_tube
  hφ₁_le : ∀ θ : ℝ, ∀ {p}, p ∈ K → ‖reducedPhi1 φ₀ A T f₁ g₁ p.1 θ‖ ≤ Bφ₁
  hφ₂_le : ∀ θ : ℝ, ∀ {p}, p ∈ K → ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ‖ ≤ Bφ₂
  hδ_le : ∀ {ε}, ε ∈ Ioc (0 : ℝ) 1 → ∀ θ : ℝ, ∀ {p}, p ∈ K →
    ‖ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ +
      (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ‖ ≤ ε * R_δ
  hlip_y : ∀ {ε}, ε ∈ Ioc (0 : ℝ) 1 → ∀ θ : ℝ, ∀ {p q}, p ∈ K → q ∈ K →
    ‖(p.1, nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p.1 p.2 θ) -
      (q.1, nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε q.1 q.2 θ)‖ ≤ L_Y * ‖p - q‖

private noncomputable def mkTubeBounds [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) {K : Set (E × F)} (hK : IsCompact K) :
    TubeBounds φ₀ A T f₁ f₂ g₁ g₂ K := by
  obtain ⟨_, _, _, _, hT, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hKx : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  rcases chooseBound (hreg.contDiffParam_reducedPhi1.periodic_exists_norm_le
    hT hreg.reducedPhi1_periodic hKx) with ⟨Bφ₁, hBφ₁0, hBφ₁⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi2.periodic_exists_norm_le
    hT hreg.reducedPhi2_periodic hKx) with ⟨Bφ₂, hBφ₂0, hBφ₂⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi1.periodic_exists_lipschitzOn
    (by decide) hT hreg.reducedPhi1_periodic hKx) with ⟨Lφ₁, hLφ₁0, hLφ₁⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi2.periodic_exists_lipschitzOn
    le_rfl hT hreg.reducedPhi2_periodic hKx) with ⟨Lφ₂, hLφ₂0, hLφ₂⟩
  rcases chooseBound ((contDiffParam_const_time
    (hφ₀.of_le (show (1 : WithTop ℕ∞) ≤ 3 by decide))).periodic_exists_lipschitzOn
    le_rfl one_pos (fun _ _ ↦ rfl) hKx) with ⟨Lφ₀, hLφ₀0, hLφ₀⟩
  let R_δ : ℝ := Bφ₁ + Bφ₂; have hR_δ0 : 0 ≤ R_δ := add_nonneg hBφ₁0 hBφ₂0
  let K_base : Set (E × F) :=
    ((fun p : E × F ↦ (p.1, p.2 + φ₀ p.1)) '' K) ∪ ((fun p : E × F ↦ (p.1, φ₀ p.1)) '' K)
  have hK_base : IsCompact K_base := (hK.image (continuous_fst.prodMk
      (continuous_snd.add (hφ₀.continuous.comp continuous_fst)))).union
      (hK.image (continuous_fst.prodMk (hφ₀.continuous.comp continuous_fst)))
  let K_tube : Set (E × F) := K_base + closedBall (0 : E × F) R_δ
  let L_Y : ℝ := max 1 (1 + Lφ₀ + Lφ₁ + Lφ₂)
  have hδ_ε : ∀ {ε}, ε ∈ Ioc (0 : ℝ) 1 → ∀ θ : ℝ, ∀ {p}, p ∈ K →
      ‖ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ +
        (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ‖ ≤ ε * R_δ := fun {ε} hε θ {p} hp ↦ by
    calc _ ≤ ‖ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ‖ +
          ‖(ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ‖ := norm_add_le _ _
      _ = ε * ‖reducedPhi1 φ₀ A T f₁ g₁ p.1 θ‖ +
            ε * (ε * ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.1.le,
            Real.norm_of_nonneg (sq_nonneg ε), sq, mul_assoc]
      _ ≤ ε * Bφ₁ + ε * (1 * Bφ₂) := add_le_add
          (mul_le_mul_of_nonneg_left (hBφ₁ p.1 ⟨p, hp, rfl⟩ θ) hε.1.le)
          (mul_le_mul_of_nonneg_left (mul_le_mul hε.2 (hBφ₂ p.1 ⟨p, hp, rfl⟩ θ)
            (norm_nonneg _) zero_le_one) hε.1.le)
      _ = ε * R_δ := by dsimp [R_δ]; ring
  have hmem_s : ∀ {ε}, ε ∈ Ioc (0 : ℝ) 1 → ∀ θ : ℝ, ∀ {p}, p ∈ K → ∀ s ∈ Icc (0 : ℝ) 1,
      (p.1, (p.2 + φ₀ p.1) + s • (ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ +
        (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ)) ∈ K_tube := fun {ε} hε θ {p} hp s hs ↦ by
    refine ⟨(p.1, p.2 + φ₀ p.1), Or.inl ⟨p, hp, rfl⟩,
      (0, s • (ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ +
        (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ)), ?_, by simp⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans
      (by simpa using (hδ_ε hε θ hp).trans (mul_le_of_le_one_left hR_δ0 hε.2))
  refine ⟨K_tube, hK_base.add (isCompact_closedBall 0 R_δ), Bφ₁, Bφ₂, R_δ, L_Y,
    hBφ₁0, hBφ₂0, hR_δ0, by positivity,
    fun {p} hp ↦ by simpa using hmem_s ⟨zero_lt_one, le_rfl⟩ 0 hp 0 (left_mem_Icc.mpr zero_le_one),
    fun {p} hp ↦ ⟨(p.1, φ₀ p.1), Or.inr ⟨p, hp, rfl⟩, 0, mem_closedBall_self hR_δ0, add_zero _⟩,
    fun {ε} hε θ {p} hp ↦ ?_, hmem_s, fun θ {p} hp ↦ hBφ₁ p.1 ⟨p, hp, rfl⟩ θ,
    fun θ {p} hp ↦ hBφ₂ p.1 ⟨p, hp, rfl⟩ θ, hδ_ε, fun {ε} hε θ {p q} hp hq ↦ ?_⟩
  · have heq : (p.2 + φ₀ p.1) + (1 : ℝ) • (ε • reducedPhi1 φ₀ A T f₁ g₁ p.1 θ +
        (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ) =
        nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p.1 p.2 θ := by simp only [nearIdY_def, one_smul]; abel
    rw [← heq]; exact hmem_s hε θ hp 1 (right_mem_Icc.mpr zero_le_one)
  · have hε2_le : ε ^ 2 ≤ 1 := by nlinarith only [hε.1, hε.2]
    have hd_y : nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p.1 p.2 θ - nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε q.1 q.2 θ =
        (p.2 - q.2) + (φ₀ p.1 - φ₀ q.1) +
        ε • (reducedPhi1 φ₀ A T f₁ g₁ p.1 θ - reducedPhi1 φ₀ A T f₁ g₁ q.1 θ) +
        (ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ -
          reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ q.1 θ) := by simp only [nearIdY_def, smul_sub]; abel
    have ha : ‖p.2 - q.2‖ ≤ 1 * ‖p - q‖ := by simpa using norm_snd_le (p - q)
    have hb : ‖φ₀ p.1 - φ₀ q.1‖ ≤ Lφ₀ * ‖p - q‖ :=
      (hLφ₀ 0 p.1 ⟨p, hp, rfl⟩ q.1 ⟨q, hq, rfl⟩).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) hLφ₀0)
    have hc : ‖ε • (reducedPhi1 φ₀ A T f₁ g₁ p.1 θ - reducedPhi1 φ₀ A T f₁ g₁ q.1 θ)‖ ≤
        Lφ₁ * ‖p - q‖ :=
      (norm_smul_le_of_le hε.1.le ((hLφ₁ θ p.1 ⟨p, hp, rfl⟩ q.1 ⟨q, hq, rfl⟩).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) hLφ₁0))).trans
        ((mul_le_mul_of_nonneg_right hε.2 (mul_nonneg hLφ₁0 (norm_nonneg _))).trans_eq (one_mul _))
    have hd : ‖(ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p.1 θ -
        reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ q.1 θ)‖ ≤ Lφ₂ * ‖p - q‖ :=
      (norm_smul_le_of_le (sq_nonneg ε) ((hLφ₂ θ p.1 ⟨p, hp, rfl⟩ q.1 ⟨q, hq, rfl⟩).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) hLφ₂0))).trans
        ((mul_le_mul_of_nonneg_right hε2_le (mul_nonneg hLφ₂0 (norm_nonneg _))).trans_eq
          (one_mul _))
    have h2 : ‖nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p.1 p.2 θ -
        nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε q.1 q.2 θ‖ ≤ L_Y * ‖p - q‖ := by
      rw [hd_y]; exact ((norm_add4_le _ _ _ _).trans (by nlinarith only [ha, hb, hc, hd])).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]; exact max_le ((norm_fst_le (p - q)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))) h2

private lemma eps_inv_sq_ge_of_mem_Ioc {ω₀ ε : ℝ} (hω₀ : 0 < ω₀)
    (hε : ε ∈ Ioc (0 : ℝ) (min 1 (Real.sqrt ω₀)⁻¹)) : ε ≤ 1 ∧ ω₀ ≤ (ε ^ 2)⁻¹ := by
  refine ⟨hε.2.trans (min_le_left _ _), (le_inv_comm₀ hω₀ (sq_pos_of_pos hε.1)).mpr ?_⟩
  calc ε ^ 2 ≤ ((Real.sqrt ω₀)⁻¹) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hε.1, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hω₀))]
        exact hε.2.trans (min_le_right _ _))
    _ = ω₀⁻¹ := by rw [inv_pow, Real.sq_sqrt hω₀.le]

private structure PhiDerivNormBounds (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (Kx : Set E) where
  (BDφ₀ BDφ₁ BDφ₂ : ℝ)
  h0 : 0 ≤ BDφ₀
  h1 : 0 ≤ BDφ₁
  h2 : 0 ≤ BDφ₂
  b0 : ∀ x ∈ Kx, ‖fderiv ℝ φ₀ x‖ ≤ BDφ₀
  b1 : ∀ x ∈ Kx, ∀ τ : ℝ, ‖fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ) x‖ ≤ BDφ₁
  b2 : ∀ x ∈ Kx, ∀ τ : ℝ, ‖fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w τ) x‖ ≤ BDφ₂

private noncomputable def mkPhiDerivNormBounds
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) {Kx : Set E} (hKx : IsCompact Kx) :
    PhiDerivNormBounds φ₀ A T f₁ f₂ g₁ g₂ Kx := by
  obtain ⟨_, _, _, _, hT, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hper1 : ∀ (x : E) (τ : ℝ),
      fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w (τ + T)) x =
        fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ) x := fun x τ ↦ by
    rw [show (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w (τ + T)) =
      fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ from funext fun w ↦ hreg.reducedPhi1_periodic w τ]
  have hper2 : ∀ (x : E) (τ : ℝ),
      fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w (τ + T)) x =
        fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w τ) x := fun x τ ↦ by
    rw [show (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w (τ + T)) =
      fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w τ from funext fun w ↦ hreg.reducedPhi2_periodic w τ]
  rcases chooseBound ((contDiffParam_const_time
    (hφ₀.fderiv_right (show (2 : WithTop ℕ∞) + 1 ≤ 3 by decide))).periodic_exists_norm_le
    one_pos (fun _ _ ↦ rfl) hKx) with ⟨B0, h0, b0⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi1.fderiv_right.periodic_exists_norm_le hT
    hper1 hKx) with ⟨B1, h1, b1⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi2.fderiv_right.periodic_exists_norm_le hT
    hper2 hKx) with ⟨B2, h2, b2⟩
  exact ⟨B0, B1, B2, h0, h1, h2, fun x hx ↦ b0 x hx 0, b1, b2⟩

private structure FGTubeBounds (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F)
    (K_tube : Set (E × F)) where
  (Lf1 Lf2 Lg1 Lg2 Bf1 Bf2 : ℝ)
  hLf10 : 0 ≤ Lf1
  hLf20 : 0 ≤ Lf2
  hLg10 : 0 ≤ Lg1
  hLg20 : 0 ≤ Lg2
  hBf10 : 0 ≤ Bf1
  hBf20 : 0 ≤ Bf2
  hLf1 : ∀ θ : ℝ, ∀ p ∈ K_tube, ∀ q ∈ K_tube, ‖f₁ p.1 p.2 θ - f₁ q.1 q.2 θ‖ ≤ Lf1 * ‖p - q‖
  hLf2 : ∀ θ : ℝ, ∀ p ∈ K_tube, ∀ q ∈ K_tube, ‖f₂ p.1 p.2 θ - f₂ q.1 q.2 θ‖ ≤ Lf2 * ‖p - q‖
  hLg1 : ∀ θ : ℝ, ∀ p ∈ K_tube, ∀ q ∈ K_tube, ‖g₁ p.1 p.2 θ - g₁ q.1 q.2 θ‖ ≤ Lg1 * ‖p - q‖
  hLg2 : ∀ θ : ℝ, ∀ p ∈ K_tube, ∀ q ∈ K_tube, ‖g₂ p.1 p.2 θ - g₂ q.1 q.2 θ‖ ≤ Lg2 * ‖p - q‖
  hBf1 : ∀ p ∈ K_tube, ∀ θ : ℝ, ‖f₁ p.1 p.2 θ‖ ≤ Bf1
  hBf2 : ∀ p ∈ K_tube, ∀ θ : ℝ, ‖f₂ p.1 p.2 θ‖ ≤ Bf2

private noncomputable def mkFGTubeBounds [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {K_tube : Set (E × F)} (hK_tube : IsCompact K_tube) : FGTubeBounds f₁ f₂ g₁ g₂ K_tube := by
  obtain ⟨hf₁, hf₂, hg₁, hg₂, hT, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have pf1 := fun (q : E × F) θ ↦ (hper q.1 q.2 θ).1
  have pf2 := fun (q : E × F) θ ↦ (hper q.1 q.2 θ).2.1
  have pg1 := fun (q : E × F) θ ↦ (hper q.1 q.2 θ).2.2.1
  have pg2 := fun (q : E × F) θ ↦ (hper q.1 q.2 θ).2.2.2
  rcases chooseBound ((hf₁.of_le (by decide)).periodic_exists_lipschitzOn le_rfl hT pf1 hK_tube)
    with ⟨Lf1, hLf10, hLf1⟩
  rcases chooseBound (hf₂.periodic_exists_lipschitzOn le_rfl hT pf2 hK_tube) with ⟨Lf2, hLf20, hLf2⟩
  rcases chooseBound ((hg₁.of_le (by decide)).periodic_exists_lipschitzOn le_rfl hT pg1 hK_tube)
    with ⟨Lg1, hLg10, hLg1⟩
  rcases chooseBound (hg₂.periodic_exists_lipschitzOn le_rfl hT pg2 hK_tube) with ⟨Lg2, hLg20, hLg2⟩
  rcases chooseBound ((hf₁.of_le (Nat.zero_le 2)).periodic_exists_norm_le hT pf1 hK_tube) with
    ⟨Bf1, hBf10, hBf1⟩
  rcases chooseBound (hf₂.periodic_exists_norm_le hT pf2 hK_tube) with ⟨Bf2, hBf20, hBf2⟩
  exact ⟨Lf1, Lf2, Lg1, Lg2, Bf1, Bf2, hLf10, hLf20, hLg10, hLg20, hBf10, hBf20,
    hLf1, hLf2, hLg1, hLg2, hBf1, hBf2⟩

private structure ShiftedVH12Bounds (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (K : Set (E × F)) where
  (Lv1 Lv2 Lh1 Lh2 Bv1 Bv2 Bh1 Bh2 : ℝ)
  hLv10 : 0 ≤ Lv1
  hLv20 : 0 ≤ Lv2
  hLh10 : 0 ≤ Lh1
  hLh20 : 0 ≤ Lh2
  hBv10 : 0 ≤ Bv1
  hBv20 : 0 ≤ Bv2
  hBh10 : 0 ≤ Bh1
  hBh20 : 0 ≤ Bh2
  hLv1 : ∀ τ : ℝ, ∀ p ∈ K, ∀ q ∈ K,
    ‖shiftedV1 φ₀ f₁ p.1 p.2 τ - shiftedV1 φ₀ f₁ q.1 q.2 τ‖ ≤ Lv1 * ‖p - q‖
  hLv2 : ∀ τ : ℝ, ∀ p ∈ K, ∀ q ∈ K,
    ‖shiftedV2 φ₀ A T f₁ f₂ g₁ p.1 p.2 τ - shiftedV2 φ₀ A T f₁ f₂ g₁ q.1 q.2 τ‖ ≤ Lv2 * ‖p - q‖
  hLh1 : ∀ τ : ℝ, ∀ p ∈ K, ∀ q ∈ K,
    ‖shiftedH1 φ₀ f₁ g₁ p.1 p.2 τ - shiftedH1 φ₀ f₁ g₁ q.1 q.2 τ‖ ≤ Lh1 * ‖p - q‖
  hLh2 : ∀ τ : ℝ, ∀ p ∈ K, ∀ q ∈ K,
    ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p.1 p.2 τ -
      shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ q.1 q.2 τ‖ ≤ Lh2 * ‖p - q‖
  hBv1 : ∀ p ∈ K, ∀ τ : ℝ, ‖shiftedV1 φ₀ f₁ p.1 p.2 τ‖ ≤ Bv1
  hBv2 : ∀ p ∈ K, ∀ τ : ℝ, ‖shiftedV2 φ₀ A T f₁ f₂ g₁ p.1 p.2 τ‖ ≤ Bv2
  hBh1 : ∀ p ∈ K, ∀ τ : ℝ, ‖shiftedH1 φ₀ f₁ g₁ p.1 p.2 τ‖ ≤ Bh1
  hBh2 : ∀ p ∈ K, ∀ τ : ℝ, ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p.1 p.2 τ‖ ≤ Bh2

private noncomputable def mkShiftedVH12Bounds [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) {K : Set (E × F)} (hK : IsCompact K) :
    ShiftedVH12Bounds φ₀ A T f₁ f₂ g₁ g₂ K := by
  obtain ⟨_, _, _, _, hT, _, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have pv1 := fun (p : E × F) τ ↦ hreg.shiftedV1_periodic p.1 p.2 τ
  have pv2 := fun (p : E × F) τ ↦ hreg.shiftedV2_periodic p.1 p.2 τ
  have ph1 := fun (p : E × F) τ ↦ hreg.shiftedH1_periodic p.1 p.2 τ
  have ph2 := fun (p : E × F) τ ↦ hreg.shiftedH2_periodic p.1 p.2 τ
  rcases chooseBound (hreg.contDiffSpatial_shiftedV1.periodic_exists_lipschitzOn
    (by decide) hT pv1 hK) with ⟨Lv1, hLv10, hLv1⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedV2.periodic_exists_lipschitzOn
    le_rfl hT pv2 hK) with ⟨Lv2, hLv20, hLv2⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedH1.periodic_exists_lipschitzOn
    (by decide) hT ph1 hK) with ⟨Lh1, hLh10, hLh1⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedH2.periodic_exists_lipschitzOn
    le_rfl hT ph2 hK) with ⟨Lh2, hLh20, hLh2⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedV1.periodic_exists_norm_le hT pv1 hK) with
    ⟨Bv1, hBv10, hBv1⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedV2.periodic_exists_norm_le hT pv2 hK) with
    ⟨Bv2, hBv20, hBv2⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedH1.periodic_exists_norm_le hT ph1 hK) with
    ⟨Bh1, hBh10, hBh1⟩
  rcases chooseBound (hreg.contDiffSpatial_shiftedH2.periodic_exists_norm_le hT ph2 hK) with
    ⟨Bh2, hBh20, hBh2⟩
  exact ⟨Lv1, Lv2, Lh1, Lh2, Bv1, Bv2, Bh1, Bh2, hLv10, hLv20, hLh10, hLh20,
    hBv10, hBv20, hBh10, hBh20, hLv1, hLv2, hLh1, hLh2, hBv1, hBv2, hBh1, hBh2⟩

/-- **Uniform compact boundedness and Lipschitz estimates for the shifted system**:
under `IsRegularSingPert`, for any compact set `K : Set (E × F)`, there exist `ε₀ > 0` and
positive constants `L_v1, L_v2, L_h1, L_h2, B_v1, B_v2, B_h1, B_h2, B_v3, B_h3, C_h3` such that
for all `ε ∈ Ioc 0 ε₀`, `t₀ : ℝ`, `τ : ℝ`, `p₁ ∈ K`, `p₂ ∈ K`:
- `v₁, v₂, h₁, h₂` are uniformly Lipschitz and bounded in `(x, z)` uniformly in `τ : ℝ`,
- `‖shiftedV3 ... t₀ ε p₁.1 p₁.2 τ‖ ≤ B_v3` uniformly in `t₀, τ, ε`, and
- `‖shiftedH3 ... t₀ ε p₁.1 p₁.2 τ‖ ≤ B_h3 + C_h3 * ε⁻¹` uniformly in `t₀, τ, ε`. -/
theorem IsRegularSingPert.exists_shifted_bounds [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) {K : Set (E × F)} (hK : IsCompact K) :
    ∃ ε₀ > (0 : ℝ), ∃ L_v1 > (0 : ℝ), ∃ L_v2 > (0 : ℝ), ∃ L_h1 > (0 : ℝ), ∃ L_h2 > (0 : ℝ),
      ∃ B_v1 > (0 : ℝ), ∃ B_v2 > (0 : ℝ), ∃ B_h1 > (0 : ℝ), ∃ B_h2 > (0 : ℝ),
      ∃ B_v3 > (0 : ℝ), ∃ B_h3 > (0 : ℝ), ∃ C_h3 > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t₀ τ : ℝ, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
          ‖shiftedV1 φ₀ f₁ p₁.1 p₁.2 τ - shiftedV1 φ₀ f₁ p₂.1 p₂.2 τ‖ ≤ L_v1 * ‖p₁ - p₂‖ ∧
          ‖shiftedV2 φ₀ A T f₁ f₂ g₁ p₁.1 p₁.2 τ - shiftedV2 φ₀ A T f₁ f₂ g₁ p₂.1 p₂.2 τ‖ ≤
            L_v2 * ‖p₁ - p₂‖ ∧
          ‖shiftedH1 φ₀ f₁ g₁ p₁.1 p₁.2 τ - shiftedH1 φ₀ f₁ g₁ p₂.1 p₂.2 τ‖ ≤ L_h1 * ‖p₁ - p₂‖ ∧
          ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₁.1 p₁.2 τ -
              shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₂.1 p₂.2 τ‖ ≤ L_h2 * ‖p₁ - p₂‖ ∧
          ‖shiftedV1 φ₀ f₁ p₁.1 p₁.2 τ‖ ≤ B_v1 ∧ ‖shiftedV2 φ₀ A T f₁ f₂ g₁ p₁.1 p₁.2 τ‖ ≤ B_v2 ∧
          ‖shiftedH1 φ₀ f₁ g₁ p₁.1 p₁.2 τ‖ ≤ B_h1 ∧
          ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₁.1 p₁.2 τ‖ ≤ B_h2 ∧
          ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ‖ ≤ B_v3 ∧
          ‖shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε p₁.1 p₁.2 τ‖ ≤ B_h3 + C_h3 * ε⁻¹ := by
  obtain ⟨hf₁, _, hg₁, _, hT, hper, ⟨ω₀, hω₀, _, _, h3_bdd⟩, _, _, _⟩ :=
    isRegularSingPert_iff.mp hreg
  let vh := mkShiftedVH12Bounds hreg hK; let tb := mkTubeBounds hreg hK
  let pd := mkPhiDerivNormBounds hreg (hK.image continuous_fst)
  let fg := mkFGTubeBounds hreg tb.compact; obtain ⟨Bz_raw, hBz_raw⟩ :=
    (hK.image continuous_snd).exists_bound_of_continuousOn continuous_id.continuousOn
  let Bz : ℝ := max Bz_raw 0; have hBz0 : 0 ≤ Bz := le_max_right Bz_raw 0
  have hCf1_per : ∀ q : E × F, ∀ θ : ℝ, reducedC f₁ q.1 q.2 (θ + T) = reducedC f₁ q.1 q.2 θ :=
    fun q θ ↦ by simp only [reducedC_def, funext fun w ↦ (hper q.1 w θ).1]
  have hCg1_per : ∀ q : E × F, ∀ θ : ℝ,
      fderiv ℝ (fun w ↦ g₁ q.1 w (θ + T)) q.2 = fderiv ℝ (fun w ↦ g₁ q.1 w θ) q.2 :=
    fun q θ ↦ by rw [show (fun w ↦ g₁ q.1 w (θ + T)) = fun w ↦ g₁ q.1 w θ from
      funext fun w ↦ (hper q.1 w θ).2.2.1]
  obtain ⟨BCf1, hBCf10, hBCf1⟩ := hf₁.fderiv_snd.periodic_exists_norm_le hT hCf1_per tb.compact
  obtain ⟨BCg1, hBCg10, hBCg1⟩ := hg₁.fderiv_snd.periodic_exists_norm_le hT hCg1_per tb.compact
  obtain ⟨LCf1, hLCf10, hLCf1⟩ :=
    hf₁.fderiv_snd.periodic_exists_lipschitzOn le_rfl hT hCf1_per tb.compact
  obtain ⟨LCg1, hLCg10, hLCg1⟩ :=
    hg₁.fderiv_snd.periodic_exists_lipschitzOn le_rfl hT hCg1_per tb.compact
  obtain ⟨B3, hB3⟩ := h3_bdd tb.K_tube tb.compact
  let B3' := max B3 0; have hB3'0 : 0 ≤ B3' := le_max_right B3 0
  let Bv3_raw : ℝ := LCf1 * tb.R_δ * tb.Bφ₁ + BCf1 * tb.Bφ₂ + fg.Lf2 * tb.R_δ + B3'
  let Bh3_raw : ℝ := LCg1 * tb.R_δ * tb.Bφ₁ + BCg1 * tb.Bφ₂ + fg.Lg2 * tb.R_δ +
    pd.BDφ₀ * (fg.Lf2 * tb.R_δ + B3') + pd.BDφ₁ * (fg.Lf1 * tb.R_δ + fg.Bf2 + B3') +
    pd.BDφ₂ * (fg.Bf1 + fg.Bf2 + B3') + B3'
  let Ch3_raw : ℝ := LCg1 * tb.Bφ₁ * Bz + pd.BDφ₀ * (fg.Lf1 * tb.R_δ)
  have hBv3_pos : 0 < Bv3_raw + 1 := by
    have := tb.hR_δ0; have := tb.hBφ₁0; have := tb.hBφ₂0; have := fg.hLf20
    dsimp [Bv3_raw]; positivity
  have hBh3_pos : 0 < Bh3_raw + 1 := by
    have := tb.hR_δ0; have := tb.hBφ₁0; have := tb.hBφ₂0; have := fg.hLf10
    have := fg.hLf20; have := fg.hLg20; have := fg.hBf10; have := fg.hBf20
    have := pd.h0; have := pd.h1; have := pd.h2; dsimp [Bh3_raw]; positivity
  have hCh3_pos : 0 < Ch3_raw + 1 := by
    have := tb.hR_δ0; have := tb.hBφ₁0; have := fg.hLf10; have := pd.h0; dsimp [Ch3_raw]; positivity
  have hpos : ∀ {X : ℝ}, 0 ≤ X → 0 < X + 1 := fun h ↦ add_pos_of_nonneg_of_pos h zero_lt_one
  refine ⟨min 1 (Real.sqrt ω₀)⁻¹, lt_min zero_lt_one (inv_pos.mpr (Real.sqrt_pos.mpr hω₀)),
    vh.Lv1 + 1, hpos vh.hLv10, vh.Lv2 + 1, hpos vh.hLv20, vh.Lh1 + 1, hpos vh.hLh10,
    vh.Lh2 + 1, hpos vh.hLh20, vh.Bv1 + 1, hpos vh.hBv10, vh.Bv2 + 1, hpos vh.hBv20,
    vh.Bh1 + 1, hpos vh.hBh10, vh.Bh2 + 1, hpos vh.hBh20,
    Bv3_raw + 1, hBv3_pos, Bh3_raw + 1, hBh3_pos, Ch3_raw + 1, hCh3_pos,
    fun ε hε t₀ τ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  obtain ⟨hε_le1, hω_ge⟩ := eps_inv_sq_ge_of_mem_Ioc hω₀ hε
  let θ : ℝ := τ + (ε ^ 2)⁻¹ * t₀; let y₀ : F := p₁.2 + φ₀ p₁.1
  let φ₁ : F := reducedPhi1 φ₀ A T f₁ g₁ p₁.1 θ
  let φ₂ : F := reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ p₁.1 θ; let δ : F := ε • φ₁ + (ε ^ 2) • φ₂
  have hy₀_mem := tb.hy₀_mem hp₁; have hφ₀_mem := tb.hφ₀_mem hp₁
  have hmem_s := tb.hmem_s ⟨hε.1, hε_le1⟩ θ hp₁
  have hφ₁_le := tb.hφ₁_le θ hp₁; have hφ₂_le := tb.hφ₂_le θ hp₁
  have hδ_le := tb.hδ_le ⟨hε.1, hε_le1⟩ θ hp₁; have hy1_mem' : (p₁.1, y₀ + δ) ∈ tb.K_tube := by
    convert tb.hy1_mem ⟨hε.1, hε_le1⟩ θ hp₁ using 2; simp only [nearIdY_def, y₀, δ, φ₁, φ₂]; abel
  have hdiff_y : ‖(p₁.1, y₀ + δ) - (p₁.1, y₀)‖ ≤ ε * tb.R_δ := by
    rw [Prod.norm_def]; simpa [y₀, δ] using hδ_le
  have hf1_lip :=
    (fg.hLf1 θ _ hy1_mem' _ hy₀_mem).trans (mul_le_mul_of_nonneg_left hdiff_y fg.hLf10)
  have hf2_lip :=
    (fg.hLf2 θ _ hy1_mem' _ hy₀_mem).trans (mul_le_mul_of_nonneg_left hdiff_y fg.hLf20)
  have hg2_lip :=
    (fg.hLg2 θ _ hy1_mem' _ hy₀_mem).trans (mul_le_mul_of_nonneg_left hdiff_y fg.hLg20)
  have hf3_le :=
    (hB3 (ε ^ 2)⁻¹ hω_ge (t₀ + (ε ^ 2) * τ) (p₁.1, y₀ + δ) hy1_mem').1.trans (le_max_left B3 0)
  have hg3_le :=
    (hB3 (ε ^ 2)⁻¹ hω_ge (t₀ + (ε ^ 2) * τ) (p₁.1, y₀ + δ) hy1_mem').2.trans (le_max_left B3 0)
  have hCf1_int1 := norm_inv_smul_integral_fderiv_snd_sub_le (θ := θ) hLCf10 tb.hR_δ0 hε.1 hLCf1
    hy₀_mem hmem_s hδ_le hφ₁_le
  have hCf1_int2 := norm_integral_fderiv_snd_le (θ := θ) hBCf10 hBCf1 hmem_s hφ₂_le
  have hf2_t : ‖ε⁻¹ • (f₂ p₁.1 (y₀ + δ) θ - f₂ p₁.1 y₀ θ)‖ ≤ fg.Lf2 * tb.R_δ :=
    (norm_smul_le_of_le (inv_nonneg.mpr hε.1.le) hf2_lip).trans_eq
      (by calc ε⁻¹ * (fg.Lf2 * (ε * tb.R_δ)) = (ε⁻¹ * ε) * (fg.Lf2 * tb.R_δ) := by ring
        _ = fg.Lf2 * tb.R_δ := by rw [inv_mul_cancel₀ hε.1.ne', one_mul])
  have hv3_bound : ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ‖ ≤ Bv3_raw + 1 := by
    rw [shiftedV3_eq_taylor hf₁ hε.1]
    have h4 := norm_add4_le
      (ε⁻¹ • ∫ s in (0 : ℝ)..1, (reducedC f₁ p₁.1 (y₀ + s • δ) θ - reducedC f₁ p₁.1 y₀ θ) φ₁)
      (∫ s in (0 : ℝ)..1, reducedC f₁ p₁.1 (y₀ + s • δ) θ φ₂)
      (ε⁻¹ • (f₂ p₁.1 (y₀ + δ) θ - f₂ p₁.1 y₀ θ))
      (f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹)
    exact (h4.trans (add_le_add (add_le_add (add_le_add hCf1_int1 hCf1_int2) hf2_t) hf3_le)).trans
      (le_add_of_le_of_nonneg le_rfl zero_le_one)
  have hCg1_int1 := norm_inv_smul_integral_fderiv_snd_sub_le (θ := θ) hLCg10 tb.hR_δ0 hε.1 hLCg1
    hy₀_mem hmem_s hδ_le hφ₁_le
  have hCg1_int2 := norm_integral_fderiv_snd_le (θ := θ) hBCg10 hBCg1 hmem_s hφ₂_le
  have hCg1_z : ‖ε⁻¹ • ((fderiv ℝ (fun w ↦ g₁ p₁.1 w θ) y₀ -
      fderiv ℝ (fun w ↦ g₁ p₁.1 w θ) (φ₀ p₁.1)) φ₁)‖ ≤ (LCg1 * tb.Bφ₁ * Bz) * ε⁻¹ := by
    have hdz : ‖(p₁.1, y₀) - (p₁.1, φ₀ p₁.1)‖ ≤ Bz := by
      rw [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _),
        Prod.snd_sub]
      dsimp [y₀]; rw [add_sub_cancel_right]
      exact (hBz_raw p₁.2 ⟨p₁, hp₁, rfl⟩).trans (le_max_left Bz_raw 0)
    have hmul : ‖(fderiv ℝ (fun w ↦ g₁ p₁.1 w θ) y₀ -
        fderiv ℝ (fun w ↦ g₁ p₁.1 w θ) (φ₀ p₁.1)) φ₁‖ ≤ (LCg1 * Bz) * tb.Bφ₁ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hLCg1 θ _ hy₀_mem _ hφ₀_mem).trans
          (mul_le_mul_of_nonneg_left hdz hLCg10)) hφ₁_le (norm_nonneg _) (mul_nonneg hLCg10 hBz0))
    exact (norm_smul_le_of_le (inv_nonneg.mpr hε.1.le) hmul).trans_eq (by ring)
  have hg2_t : ‖ε⁻¹ • (g₂ p₁.1 (y₀ + δ) θ - g₂ p₁.1 y₀ θ)‖ ≤ fg.Lg2 * tb.R_δ :=
    (norm_smul_le_of_le (inv_nonneg.mpr hε.1.le) hg2_lip).trans_eq
      (by calc ε⁻¹ * (fg.Lg2 * (ε * tb.R_δ)) = (ε⁻¹ * ε) * (fg.Lg2 * tb.R_δ) := by ring
        _ = fg.Lg2 * tb.R_δ := by rw [inv_mul_cancel₀ hε.1.ne', one_mul])
  let dx := exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ
  have hdx_expand : dx = ε • f₁ p₁.1 (y₀ + δ) θ + (ε ^ 2) • f₂ p₁.1 (y₀ + δ) θ +
      (ε ^ 3) • f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ := by
    dsimp [dx]; rw [exactTauRHSX_def, singPertTotalX_apply]
    rw [show nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ = y₀ + δ by
      simp only [nearIdY_def, y₀, δ, φ₁, φ₂]; abel,
      show Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ by rw [Real.sqrt_inv, Real.sqrt_sq hε.1.le], inv_inv,
      show (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ) = θ by
        dsimp [θ]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε.1.ne'), one_mul,
          add_comm]]
    simp only [smul_add, smul_smul]; congr 1
    congr 1; congr 1; rw [sq, mul_assoc, mul_inv_cancel₀ hε.1.ne', mul_one]
  have h_e1 : ‖ε • (f₁ p₁.1 (y₀ + δ) θ - f₁ p₁.1 y₀ θ)‖ ≤ (ε ^ 2) * (fg.Lf1 * tb.R_δ) :=
    (norm_smul_le_of_le hε.1.le hf1_lip).trans_eq (by ring)
  have h_e3 : ‖(ε ^ 3) • f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹‖ ≤ (ε ^ 3) * B3' :=
    norm_smul_le_of_le (pow_nonneg hε.1.le 3) hf3_le
  have hd0_t : ‖(ε ^ 3)⁻¹ • fderiv ℝ φ₀ p₁.1 (dx - ε • f₁ p₁.1 y₀ θ - (ε ^ 2) • f₂ p₁.1 y₀ θ)‖ ≤
      pd.BDφ₀ * (fg.Lf2 * tb.R_δ + B3') + (pd.BDφ₀ * (fg.Lf1 * tb.R_δ)) * ε⁻¹ := by
    have hsub : dx - ε • f₁ p₁.1 y₀ θ - (ε ^ 2) • f₂ p₁.1 y₀ θ =
        ε • (f₁ p₁.1 (y₀ + δ) θ - f₁ p₁.1 y₀ θ) + (ε ^ 2) • (f₂ p₁.1 (y₀ + δ) θ - f₂ p₁.1 y₀ θ) +
          (ε ^ 3) • f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ := by
      rw [hdx_expand]; simp only [smul_sub]; abel
    have hb : ‖(ε ^ 2) • (f₂ p₁.1 (y₀ + δ) θ - f₂ p₁.1 y₀ θ)‖ ≤ (ε ^ 3) * (fg.Lf2 * tb.R_δ) :=
      (norm_smul_le_of_le (sq_nonneg ε) hf2_lip).trans_eq (by ring)
    have hnorm : ‖dx - ε • f₁ p₁.1 y₀ θ - (ε ^ 2) • f₂ p₁.1 y₀ θ‖ ≤
        (ε ^ 3) * ((fg.Lf2 * tb.R_δ + B3') + (fg.Lf1 * tb.R_δ) * ε⁻¹) := by
      rw [hsub]
      refine (norm_add3_le _ _ _).trans ((add_le_add (add_le_add h_e1 hb) h_e3).trans_eq ?_)
      calc (ε ^ 2) * (fg.Lf1 * tb.R_δ) + (ε ^ 3) * (fg.Lf2 * tb.R_δ) + (ε ^ 3) * B3'
          = (ε ^ 3) * (fg.Lf2 * tb.R_δ + B3') + ((ε ^ 2) * (ε * ε⁻¹)) * (fg.Lf1 * tb.R_δ) := by
              rw [mul_inv_cancel₀ hε.1.ne', mul_one]; ring
        _ = (ε ^ 3) * ((fg.Lf2 * tb.R_δ + B3') + (fg.Lf1 * tb.R_δ) * ε⁻¹) := by ring
    exact (norm_inv_pow_smul_clm_apply_le 3 hε.1 pd.h0
      (pd.b0 p₁.1 ⟨p₁, hp₁, rfl⟩) hnorm).trans_eq (by ring)
  have hd1_t : ‖(ε ^ 2)⁻¹ • fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w θ) p₁.1
      (dx - ε • f₁ p₁.1 y₀ θ)‖ ≤ pd.BDφ₁ * (fg.Lf1 * tb.R_δ + fg.Bf2 + B3') := by
    have hsub : dx - ε • f₁ p₁.1 y₀ θ = ε • (f₁ p₁.1 (y₀ + δ) θ - f₁ p₁.1 y₀ θ) +
        (ε ^ 2) • f₂ p₁.1 (y₀ + δ) θ +
        (ε ^ 3) • f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ := by
      rw [hdx_expand]; simp only [smul_sub]; abel
    have hb : ‖(ε ^ 2) • f₂ p₁.1 (y₀ + δ) θ‖ ≤ (ε ^ 2) * fg.Bf2 :=
      norm_smul_le_of_le (sq_nonneg ε) (fg.hBf2 _ hy1_mem' θ)
    have hc : ‖(ε ^ 3) • f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹‖ ≤ (ε ^ 2) * B3' :=
      h_e3.trans ((by ring : (ε ^ 3) * B3' = ε * ((ε ^ 2) * B3')) ▸
        mul_le_of_le_one_left (mul_nonneg (sq_nonneg ε) hB3'0) hε_le1)
    have hnorm : ‖dx - ε • f₁ p₁.1 y₀ θ‖ ≤ (ε ^ 2) * (fg.Lf1 * tb.R_δ + fg.Bf2 + B3') := by
      rw [hsub]; exact (norm_add3_le _ _ _).trans (by linarith only [h_e1, hb, hc])
    exact norm_inv_pow_smul_clm_apply_le 2 hε.1 pd.h1 (pd.b1 p₁.1 ⟨p₁, hp₁, rfl⟩ θ) hnorm
  have hd2_t : ‖ε⁻¹ • fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w θ) p₁.1 dx‖ ≤
      pd.BDφ₂ * (fg.Bf1 + fg.Bf2 + B3') := by
    have ha := norm_smul_le_of_le hε.1.le (fg.hBf1 _ hy1_mem' θ)
    have hb : ‖(ε ^ 2) • f₂ p₁.1 (y₀ + δ) θ‖ ≤ ε * fg.Bf2 :=
      (norm_smul_le_of_le (sq_nonneg ε) (fg.hBf2 _ hy1_mem' θ)).trans
        ((by ring : (ε ^ 2) * fg.Bf2 = ε * (ε * fg.Bf2)) ▸
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left fg.hBf20 hε_le1) hε.1.le)
    have hc : ‖(ε ^ 3) • f₃ p₁.1 (y₀ + δ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹‖ ≤ ε * B3' :=
      h_e3.trans ((by ring : (ε ^ 3) * B3' = ε * ((ε ^ 2) * B3')) ▸
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB3'0 (by nlinarith only [hε.1, hε_le1]))
          hε.1.le)
    have hnorm : ‖dx‖ ≤ (ε ^ 1) * (fg.Bf1 + fg.Bf2 + B3') := by
      rw [pow_one, hdx_expand]; exact (norm_add3_le _ _ _).trans (by linarith only [ha, hb, hc])
    simpa only [pow_one] using norm_inv_pow_smul_clm_apply_le 1 hε.1 pd.h2
      (pd.b2 p₁.1 ⟨p₁, hp₁, rfl⟩ θ) hnorm
  have hh3_bound : ‖shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε p₁.1 p₁.2 τ‖ ≤
      (Bh3_raw + 1) + (Ch3_raw + 1) * ε⁻¹ := by
    have hsum : ‖shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε p₁.1 p₁.2 τ‖ ≤
        Bh3_raw + Ch3_raw * ε⁻¹ := by
      rw [shiftedH3_eq_taylor hg₁ hε.1]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          (norm_add4_le _ _ _ _) hd0_t)) hd1_t)) hd2_t)) hg3_le)).trans
        (by dsimp [Bh3_raw, Ch3_raw]; linarith only [hCg1_int1, hCg1_int2, hCg1_z, hg2_t])
    have hch := mul_le_mul_of_nonneg_right (by linarith only : Ch3_raw ≤ Ch3_raw + 1)
      (inv_nonneg.mpr hε.1.le)
    linarith only [hsum, hch]
  have hL_le := fun {L : ℝ} ↦ mul_le_mul_of_nonneg_right (by linarith only : L ≤ L + 1)
    (norm_nonneg (p₁ - p₂))
  refine ⟨(vh.hLv1 τ p₁ hp₁ p₂ hp₂).trans hL_le, (vh.hLv2 τ p₁ hp₁ p₂ hp₂).trans hL_le,
    (vh.hLh1 τ p₁ hp₁ p₂ hp₂).trans hL_le, (vh.hLh2 τ p₁ hp₁ p₂ hp₂).trans hL_le,
    (vh.hBv1 p₁ hp₁ τ).trans (by linarith only), (vh.hBv2 p₁ hp₁ τ).trans (by linarith only),
    (vh.hBh1 p₁ hp₁ τ).trans (by linarith only), (vh.hBh2 p₁ hp₁ τ).trans (by linarith only),
    hv3_bound, hh3_bound⟩

private lemma exactTauRHSX_compact_bound_and_lip [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {K : Set (E × F)} (hK : IsCompact K) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (h3_lip : ∀ ω ≥ ω₀, ∀ K' : Set (E × F), IsCompact K' → ∀ a b : ℝ, ∃ L,
      ∀ t ∈ Icc a b, ∀ p₁ ∈ K', ∀ p₂ ∈ K',
        ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
        ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖)
    (h3_bdd : ∀ K' : Set (E × F), IsCompact K' → ∃ B,
      ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K', ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (Real.sqrt ω₀)⁻¹)) (t₀ a b : ℝ) :
    ∃ B_dx L_dx : ℝ, 0 ≤ B_dx ∧ 0 ≤ L_dx ∧
      ∀ τ ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₂.1 p₂.2 τ‖ ≤ B_dx ∧
        ‖exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ -
          exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₂.1 p₂.2 τ‖ ≤ L_dx * ‖p₁ - p₂‖ := by
  let tb := mkTubeBounds hreg hK; let fg := mkFGTubeBounds hreg tb.compact
  obtain ⟨B3, hB3⟩ := h3_bdd tb.K_tube tb.compact
  let B3' := max B3 0; have hB3'0 : 0 ≤ B3' := le_max_right B3 0
  obtain ⟨hε_le1, hω_ge⟩ := eps_inv_sq_ge_of_mem_Ioc hω₀ hε
  obtain ⟨L3, h3_l⟩ := h3_lip (ε ^ 2)⁻¹ hω_ge tb.K_tube tb.compact
    (t₀ + (ε ^ 2) * a) (t₀ + (ε ^ 2) * b)
  let L3' := max L3 0; have hL3'0 : 0 ≤ L3' := le_max_right L3 0; have hε0 : 0 < ε := hε.1
  have := fg.hBf10; have := fg.hBf20; have := fg.hLf10; have := fg.hLf20; have := tb.hLY0
  refine ⟨(ε ^ 2) * (ε⁻¹ * fg.Bf1 + fg.Bf2 + B3'),
    (ε ^ 2) * (ε⁻¹ * fg.Lf1 * tb.L_Y + fg.Lf2 * tb.L_Y + L3' * tb.L_Y),
    by positivity, by positivity, ?_⟩
  intro τ hτ p₁ hp₁ p₂ hp₂
  let θ : ℝ := τ + (ε ^ 2)⁻¹ * t₀
  have hsqrt : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hε.1.le]
  have ht_mem : t₀ + (ε ^ 2) * τ ∈ Icc (t₀ + (ε ^ 2) * a) (t₀ + (ε ^ 2) * b) :=
    ⟨add_le_add_right (mul_le_mul_of_nonneg_left hτ.1 (sq_nonneg ε)) t₀,
     add_le_add_right (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg ε)) t₀⟩
  have hy1 := tb.hy1_mem ⟨hε.1, hε_le1⟩ θ hp₁; have hy2 := tb.hy1_mem ⟨hε.1, hε_le1⟩ θ hp₂
  have hlipY := tb.hlip_y ⟨hε.1, hε_le1⟩ θ hp₁ hp₂
  refine ⟨?_, ?_⟩
  · rw [exactTauRHSX_def, singPertTotalX_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg ε),
      hsqrt, inv_inv]
    have ha := norm_smul_le_of_le (inv_nonneg.mpr hε.1.le)
      (fg.hBf1 _ hy2 ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)))
    have hc : ‖ε • f₃ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ)
        (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹‖ ≤ B3' :=
      (norm_smul_le_of_le hε.1.le ((hB3 _ hω_ge _ _ hy2).1.trans (le_max_left B3 0))).trans
        ((mul_le_mul_of_nonneg_right hε_le1 hB3'0).trans_eq (one_mul _))
    exact mul_le_mul_of_nonneg_left ((norm_add3_le _ _ _).trans
      (by linarith only [ha, fg.hBf2 _ hy2 ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)), hc])) (sq_nonneg ε)
  · rw [exactTauRHSX_def, exactTauRHSX_def, singPertTotalX_apply, singPertTotalX_apply,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg ε), hsqrt, inv_inv]
    have ha' : ‖ε⁻¹ • f₁ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ)
          ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)) -
        ε⁻¹ • f₁ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ)
          ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ))‖ ≤ (ε⁻¹ * fg.Lf1 * tb.L_Y) * ‖p₁ - p₂‖ :=
      (norm_smul_sub_smul_le (inv_nonneg.mpr hε.1.le)
        ((fg.hLf1 ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)) _ hy1 _ hy2).trans
          (mul_le_mul_of_nonneg_left hlipY fg.hLf10))).trans_eq (by ring)
    have hb : ‖f₂ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ)
          ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)) -
        f₂ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ)
          ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ))‖ ≤ (fg.Lf2 * tb.L_Y) * ‖p₁ - p₂‖ :=
      (fg.hLf2 _ _ hy1 _ hy2).trans ((mul_le_mul_of_nonneg_left hlipY fg.hLf20).trans_eq (by ring))
    have hc : ‖ε • f₃ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ)
          (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ -
        ε • f₃ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ)
          (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹‖ ≤ (L3' * tb.L_Y) * ‖p₁ - p₂‖ :=
      ((norm_smul_sub_smul_le hε.1.le ((h3_l _ ht_mem _ hy1 _ hy2).1.trans
        ((mul_le_mul_of_nonneg_right (le_max_left L3 0) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hlipY hL3'0)))).trans_eq
        (by dsimp [L3']; ring)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (mul_nonneg hL3'0 tb.hLY0) hε_le1)
          (norm_nonneg (p₁ - p₂)))
    rw [sub_add3]
    have htri := norm_add3_le
      (ε⁻¹ • f₁ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ) ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)) -
        ε⁻¹ • f₁ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ) ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)))
      (f₂ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ) ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)) -
        f₂ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ) ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ)))
      (ε • f₃ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹ -
        ε • f₃ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ) (t₀ + (ε ^ 2) * τ) (ε ^ 2)⁻¹)
    exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add (add_le_add ha' hb) hc))
      (sq_nonneg ε)).trans_eq (by ring)

/-- **Compact Lipschitz continuity of `shiftedV3`** for fixed `(ε, t₀, [a, b])` under
`IsRegularSingPert`. -/
theorem IsRegularSingPert.exists_shiftedV3_lipschitz [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) {K : Set (E × F)} (hK : IsCompact K) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t₀ a b : ℝ, ∃ L_v3 > (0 : ℝ),
      ∀ τ ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ -
          shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₂.1 p₂.2 τ‖ ≤ L_v3 * ‖p₁ - p₂‖ := by
  obtain ⟨_, _, _, _, _, _, ⟨ω₀, hω₀, _, h3_lip, h3_bdd⟩, _, _, _⟩ :=
    isRegularSingPert_iff.mp hreg
  let vh := mkShiftedVH12Bounds hreg hK
  refine ⟨min 1 (Real.sqrt ω₀)⁻¹, lt_min zero_lt_one (inv_pos.mpr (Real.sqrt_pos.mpr hω₀)),
    fun ε hε t₀ a b ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  obtain ⟨_, L_dx, _, hLdx0, hdx⟩ :=
    exactTauRHSX_compact_bound_and_lip hreg hK hω₀ h3_lip h3_bdd hε t₀ a b
  let L_v3 : ℝ := (ε ^ 3)⁻¹ * (L_dx + ε * vh.Lv1 + (ε ^ 2) * vh.Lv2) + 1
  have := vh.hLv10; have := vh.hLv20
  refine ⟨L_v3, by dsimp [L_v3]; positivity, fun τ hτ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  let θ : ℝ := τ + (ε ^ 2)⁻¹ * t₀; rw [shiftedV3_def, shiftedV3_def]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hε.1).elim, ite_eq_left_iff.mpr fun h ↦ (h hε.1).elim,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.1.le 3))]
  have hv1_l := norm_smul_sub_smul_le hε.1.le (vh.hLv1 θ p₁ hp₁ p₂ hp₂)
  have hv2_l := norm_smul_sub_smul_le (sq_nonneg ε) (vh.hLv2 θ p₁ hp₁ p₂ hp₂)
  have hnum : ‖(exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ -
        (ε • shiftedV1 φ₀ f₁ p₁.1 p₁.2 θ + (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ p₁.1 p₁.2 θ)) -
      (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₂.1 p₂.2 τ -
        (ε • shiftedV1 φ₀ f₁ p₂.1 p₂.2 θ + (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ p₂.1 p₂.2 θ))‖ ≤
      (L_dx + ε * vh.Lv1 + (ε ^ 2) * vh.Lv2) * ‖p₁ - p₂‖ := by
    rw [show ∀ u₁ u₂ u₃ w₁ w₂ w₃ : E,
      (u₁ - (u₂ + u₃)) - (w₁ - (w₂ + w₃)) = (u₁ - w₁) - (u₂ - w₂) - (u₃ - w₃) from fun _ _ _ _ _ _ ↦
        by abel]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hdx τ hτ p₁ hp₁ p₂ hp₂).2 hv1_l)) hv2_l)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (pow_nonneg hε.1.le 3))).trans ?_
  rw [show L_v3 * ‖p₁ - p₂‖ =
    (ε ^ 3)⁻¹ * ((L_dx + ε * vh.Lv1 + (ε ^ 2) * vh.Lv2) * ‖p₁ - p₂‖) + ‖p₁ - p₂‖ by
      dsimp [L_v3]; ring]
  exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)

private structure PhiLipBounds (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (Kx : Set E) where
  (LDφ₀ LDφ₁ LDφ₂ Lφ₀ Lφ₁ Lφ₂ Lb₁ Lb₂ : ℝ)
  hLDφ₀0 : 0 ≤ LDφ₀
  hLDφ₁0 : 0 ≤ LDφ₁
  hLDφ₂0 : 0 ≤ LDφ₂
  hLφ₀0 : 0 ≤ Lφ₀
  hLφ₁0 : 0 ≤ Lφ₁
  hLφ₂0 : 0 ≤ Lφ₂
  hLb₁0 : 0 ≤ Lb₁
  hLb₂0 : 0 ≤ Lb₂
  hLDφ₀ : ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx, ‖fderiv ℝ φ₀ x₁ - fderiv ℝ φ₀ x₂‖ ≤ LDφ₀ * ‖x₁ - x₂‖
  hLDφ₁ : ∀ s : ℝ, ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx,
    ‖fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w s) x₁ -
      fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w s) x₂‖ ≤ LDφ₁ * ‖x₁ - x₂‖
  hLDφ₂ : ∀ s : ℝ, ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx,
    ‖fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w s) x₁ -
      fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w s) x₂‖ ≤ LDφ₂ * ‖x₁ - x₂‖
  hLφ₀ : ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx, ‖φ₀ x₁ - φ₀ x₂‖ ≤ Lφ₀ * ‖x₁ - x₂‖
  hLφ₁ : ∀ s : ℝ, ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx,
    ‖reducedPhi1 φ₀ A T f₁ g₁ x₁ s - reducedPhi1 φ₀ A T f₁ g₁ x₂ s‖ ≤ Lφ₁ * ‖x₁ - x₂‖
  hLφ₂ : ∀ s : ℝ, ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx,
    ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x₁ s - reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x₂ s‖ ≤ Lφ₂ * ‖x₁ - x₂‖
  hLb₁ : ∀ s : ℝ, ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx,
    ‖reducedB1 φ₀ f₁ g₁ x₁ s - reducedB1 φ₀ f₁ g₁ x₂ s‖ ≤ Lb₁ * ‖x₁ - x₂‖
  hLb₂ : ∀ s : ℝ, ∀ x₁ ∈ Kx, ∀ x₂ ∈ Kx,
    ‖reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x₁ s - reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x₂ s‖ ≤ Lb₂ * ‖x₁ - x₂‖

private noncomputable def mkPhiLipBounds [ProperSpace E]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hf₁_3 : ContDiffSpatial 3 f₁) (hf₂_2 : ContDiffSpatial 2 f₂)
    (hg₁_3 : ContDiffSpatial 3 g₁) (hg₂_2 : ContDiffSpatial 2 g₂)
    (hφ₀_4 : ContDiff ℝ 4 φ₀) {Kx : Set E} (hKx : IsCompact Kx) :
    PhiLipBounds φ₀ A T f₁ f₂ g₁ g₂ Kx := by
  obtain ⟨_, _, _, _, hT, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hφ₀_3 : ContDiff ℝ 3 φ₀ := hφ₀_4.of_le (by decide)
  have hφ₀_2 : ContDiff ℝ 2 φ₀ := hφ₀_4.of_le (by decide)
  have hφ₁_3 : ContDiffParam 3 (reducedPhi1 φ₀ A T f₁ g₁) := ((hg₁_3.comp_snd hφ₀_3).sub
    ((contDiffParam_const_time (hφ₀_4.fderiv_right (by norm_num))).clm_apply
      (hf₁_3.comp_snd hφ₀_3))).periodicBVPSol A T
  have hφ₂_2 : ContDiffParam 2 (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂) :=
    ((((hg₂_2.comp_snd hφ₀_2).sub ((contDiffParam_const_time
      (hφ₀_3.fderiv_right (by norm_num))).clm_apply (hf₂_2.comp_snd hφ₀_2))).sub
      (hφ₁_3.fderiv_right.clm_apply ((hf₁_3.comp_snd hφ₀_3).of_le (by decide)))).add
      ((hg₁_3.fderiv_snd.comp_snd hφ₀_2).clm_apply (hφ₁_3.of_le (by decide)))).periodicBVPSol A T
  have hper1 : ∀ (x : E) (τ : ℝ),
      fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w (τ + T)) x =
        fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ) x := fun x τ ↦ by
    rw [show (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w (τ + T)) =
      fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w τ from funext fun w ↦ hreg.reducedPhi1_periodic w τ]
  have hper2 : ∀ (x : E) (τ : ℝ),
      fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w (τ + T)) x =
        fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w τ) x := fun x τ ↦ by
    rw [show (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w (τ + T)) =
      fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w τ from funext fun w ↦ hreg.reducedPhi2_periodic w τ]
  rcases chooseBound ((contDiffParam_const_time
    (hφ₀.fderiv_right (show (2 : WithTop ℕ∞) + 1 ≤ 3 by decide))).periodic_exists_lipschitzOn
    (by decide) one_pos (fun _ _ ↦ rfl) hKx) with ⟨LDφ₀, hLDφ₀0, hLDφ₀⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi1.fderiv_right.periodic_exists_lipschitzOn
    le_rfl hT hper1 hKx) with ⟨LDφ₁, hLDφ₁0, hLDφ₁⟩
  rcases chooseBound (hφ₂_2.fderiv_right.periodic_exists_lipschitzOn le_rfl hT
    hper2 hKx) with ⟨LDφ₂, hLDφ₂0, hLDφ₂⟩
  rcases chooseBound ((contDiffParam_const_time
    (hφ₀.of_le (show (1 : WithTop ℕ∞) ≤ 3 by decide))).periodic_exists_lipschitzOn
    le_rfl one_pos (fun _ _ ↦ rfl) hKx) with ⟨Lφ₀, hLφ₀0, hLφ₀⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi1.periodic_exists_lipschitzOn
    (by decide) hT hreg.reducedPhi1_periodic hKx) with ⟨Lφ₁, hLφ₁0, hLφ₁⟩
  rcases chooseBound (hreg.contDiffParam_reducedPhi2.periodic_exists_lipschitzOn
    le_rfl hT hreg.reducedPhi2_periodic hKx) with ⟨Lφ₂, hLφ₂0, hLφ₂⟩
  rcases chooseBound (hreg.contDiffParam_reducedB1.periodic_exists_lipschitzOn
    (by decide) hT hreg.reducedB1_periodic hKx) with ⟨Lb₁, hLb₁0, hLb₁⟩
  rcases chooseBound (hreg.contDiffParam_reducedB2.periodic_exists_lipschitzOn
    le_rfl hT hreg.reducedB2_periodic hKx) with ⟨Lb₂, hLb₂0, hLb₂⟩
  exact ⟨LDφ₀, LDφ₁, LDφ₂, Lφ₀, Lφ₁, Lφ₂, Lb₁, Lb₂, hLDφ₀0, hLDφ₁0, hLDφ₂0, hLφ₀0, hLφ₁0,
    hLφ₂0, hLb₁0, hLb₂0, hLDφ₀ 0, hLDφ₁, hLDφ₂, hLφ₀ 0, hLφ₁, hLφ₂, hLb₁, hLb₂⟩

/-- **Compact Lipschitz continuity of both `shiftedV3` and `shiftedH3`** for fixed `(ε, t₀, [a, b])`
under `IsRegularSingPert` with one additional spatial derivative (`ContDiffSpatial 3 f₁, g₁`,
`ContDiffSpatial 2 f₂, g₂`, `ContDiff ℝ 4 φ₀`, so `D_x φ₂` is `C^{1,0}` hence Lipschitz). -/
theorem IsRegularSingPert.exists_shifted_lipschitz [ProperSpace E] {f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hf₁_3 : ContDiffSpatial 3 f₁) (hf₂_2 : ContDiffSpatial 2 f₂)
    (hg₁_3 : ContDiffSpatial 3 g₁) (hg₂_2 : ContDiffSpatial 2 g₂)
    (hφ₀_4 : ContDiff ℝ 4 φ₀) {K : Set (E × F)} (hK : IsCompact K) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t₀ a b : ℝ, ∃ L_v3 > (0 : ℝ), ∃ L_h3 > (0 : ℝ),
      ∀ τ ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ -
          shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₂.1 p₂.2 τ‖ ≤ L_v3 * ‖p₁ - p₂‖ ∧
        ‖shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε p₁.1 p₁.2 τ -
          shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε p₂.1 p₂.2 τ‖ ≤ L_h3 * ‖p₁ - p₂‖ := by
  obtain ⟨_, _, _, _, _, _, ⟨ω₀, hω₀, _, h3_lip, h3_bdd⟩, _, _, _⟩ :=
    isRegularSingPert_iff.mp hreg
  have hKx : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  let tb := mkTubeBounds hreg hK; let pd := mkPhiDerivNormBounds hreg hKx
  let pl := mkPhiLipBounds hreg hf₁_3 hf₂_2 hg₁_3 hg₂_2 hφ₀_4 hKx
  let vh := mkShiftedVH12Bounds hreg hK; let fg := mkFGTubeBounds hreg tb.compact
  obtain ⟨ε₁, hε₁, hv3_lip⟩ := hreg.exists_shiftedV3_lipschitz hK
  refine ⟨min ε₁ (min 1 (Real.sqrt ω₀)⁻¹),
    lt_min hε₁ (lt_min zero_lt_one (inv_pos.mpr (Real.sqrt_pos.mpr hω₀))), fun ε hε t₀ a b ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  obtain ⟨L_v3, hLv3_pos, hv3_l⟩ := hv3_lip ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ t₀ a b
  have hε_sub : ε ∈ Ioc (0 : ℝ) (min 1 (Real.sqrt ω₀)⁻¹) := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  obtain ⟨hε_le1, hω_ge⟩ := eps_inv_sq_ge_of_mem_Ioc hω₀ hε_sub
  obtain ⟨B_dx, L_dx, hBdx0, hLdx0, hdx⟩ :=
    exactTauRHSX_compact_bound_and_lip hreg hK hω₀ h3_lip h3_bdd hε_sub t₀ a b
  obtain ⟨L3, h3_l⟩ := h3_lip (ε ^ 2)⁻¹ hω_ge tb.K_tube tb.compact
    (t₀ + (ε ^ 2) * a) (t₀ + (ε ^ 2) * b)
  let L3' := max L3 0; have hL3'0 : 0 ≤ L3' := le_max_right L3 0
  let L_sy : ℝ := (ε ^ 2)⁻¹ * (‖A‖ * (tb.L_Y + pl.Lφ₀)) + ε⁻¹ * fg.Lg1 * tb.L_Y +
    fg.Lg2 * tb.L_Y + ε * L3' * tb.L_Y
  let L_num : ℝ := (ε ^ 2) * L_sy + (pd.BDφ₀ * L_dx + pl.LDφ₀ * B_dx) +
    ε * (‖A‖ * pl.Lφ₁ + pl.Lb₁ + (pd.BDφ₁ * L_dx + pl.LDφ₁ * B_dx)) +
    (ε ^ 2) * (‖A‖ * pl.Lφ₂ + pl.Lb₂ + (pd.BDφ₂ * L_dx + pl.LDφ₂ * B_dx)) +
    (‖A‖ + ε * vh.Lh1 + (ε ^ 2) * vh.Lh2)
  let L_h3 : ℝ := (ε ^ 3)⁻¹ * L_num + 1
  have := tb.hLY0; have := pl.hLφ₀0; have := pl.hLφ₁0; have := pl.hLφ₂0
  have := pl.hLb₁0; have := pl.hLb₂0; have := pl.hLDφ₀0; have := pl.hLDφ₁0
  have := pl.hLDφ₂0; have := pd.h0; have := pd.h1; have := pd.h2
  have := fg.hLg10; have := fg.hLg20; have := vh.hLh10; have := vh.hLh20
  refine ⟨L_v3, hLv3_pos, L_h3, by dsimp [L_h3, L_num, L_sy]; positivity,
    fun τ hτ p₁ hp₁ p₂ hp₂ ↦ ⟨hv3_l τ hτ p₁ hp₁ p₂ hp₂, ?_⟩⟩
  let θ : ℝ := τ + (ε ^ 2)⁻¹ * t₀
  have hsqrt : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hε.1.le]
  have htime : (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ) = θ := by
    dsimp [θ]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε.1.ne'), one_mul,
      add_comm]
  have ht_mem : t₀ + (ε ^ 2) * τ ∈ Icc (t₀ + (ε ^ 2) * a) (t₀ + (ε ^ 2) * b) :=
    ⟨add_le_add_right (mul_le_mul_of_nonneg_left hτ.1 (sq_nonneg ε)) t₀,
     add_le_add_right (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg ε)) t₀⟩
  have hy1 := tb.hy1_mem ⟨hε.1, hε_le1⟩ θ hp₁; have hy2 := tb.hy1_mem ⟨hε.1, hε_le1⟩ θ hp₂
  have hlipY := tb.hlip_y ⟨hε.1, hε_le1⟩ θ hp₁ hp₂; obtain ⟨hdx_b, hdx_l⟩ := hdx τ hτ p₁ hp₁ p₂ hp₂
  have hclm : ∀ (M : E → ℝ → (E →L[ℝ] F)) {BM LM : ℝ}, 0 ≤ BM → 0 ≤ LM →
      (∀ x ∈ Prod.fst '' K, ∀ s : ℝ, ‖M x s‖ ≤ BM) →
      (∀ s : ℝ, ∀ x₁ ∈ Prod.fst '' K, ∀ x₂ ∈ Prod.fst '' K, ‖M x₁ s - M x₂ s‖ ≤ LM * ‖x₁ - x₂‖) →
      ∀ s : ℝ, ‖M p₁.1 s (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ) -
        M p₂.1 s (exactTauRHSX φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₂.1 p₂.2 τ)‖ ≤
        (BM * L_dx + LM * B_dx) * ‖p₁ - p₂‖ := by
    intro M BM LM hBM0 hLM0 hBM hLM s
    have h1 := (mul_le_mul (hBM p₁.1 ⟨p₁, hp₁, rfl⟩ s) hdx_l (norm_nonneg _) hBM0).trans_eq
      (by ring : BM * (L_dx * ‖p₁ - p₂‖) = (BM * L_dx) * ‖p₁ - p₂‖)
    have h2 := (mul_le_mul ((hLM s p₁.1 ⟨p₁, hp₁, rfl⟩ p₂.1 ⟨p₂, hp₂, rfl⟩).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) hLM0)) hdx_b (norm_nonneg _)
        (mul_nonneg hLM0 (norm_nonneg _))).trans_eq
      (by ring : LM * ‖p₁ - p₂‖ * B_dx = (LM * B_dx) * ‖p₁ - p₂‖)
    exact (norm_clm_apply_sub_le _ _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hlin_b : ∀ (φ b : E → ℝ → F) {Lφ Lb : ℝ}, 0 ≤ Lφ → 0 ≤ Lb →
      (∀ s : ℝ, ∀ x₁ ∈ Prod.fst '' K, ∀ x₂ ∈ Prod.fst '' K, ‖φ x₁ s - φ x₂ s‖ ≤ Lφ * ‖x₁ - x₂‖) →
      (∀ s : ℝ, ∀ x₁ ∈ Prod.fst '' K, ∀ x₂ ∈ Prod.fst '' K, ‖b x₁ s - b x₂ s‖ ≤ Lb * ‖x₁ - x₂‖) →
      ‖(A (φ p₁.1 θ) + b p₁.1 θ) - (A (φ p₂.1 θ) + b p₂.1 θ)‖ ≤ (‖A‖ * Lφ + Lb) * ‖p₁ - p₂‖ := by
    intro φ b Lφ Lb hLφ0 hLb0 hLφ hLb
    rw [show ∀ u₁ u₂ w₁ w₂ : F, (u₁ + u₂) - (w₁ + w₂) = (u₁ - w₁) + (u₂ - w₂) from fun _ _ _ _ ↦
      by abel, ← map_sub]
    have ha := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hLφ θ p₁.1 ⟨p₁, hp₁, rfl⟩ p₂.1 ⟨p₂, hp₂, rfl⟩).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) hLφ0)) (norm_nonneg A))
    have hb := (hLb θ p₁.1 ⟨p₁, hp₁, rfl⟩ p₂.1 ⟨p₂, hp₂, rfl⟩).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) hLb0)
    exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
  have hsy_l : ‖singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) p₁.1
        (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ) -
      singPertTotalY φ₀ A g₁ g₂ g₃ (ε ^ 2)⁻¹ (t₀ + (ε ^ 2) * τ) p₂.1
        (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ)‖ ≤ L_sy * ‖p₁ - p₂‖ := by
    simp only [singPertTotalY_apply, hsqrt, inv_inv, htime]
    have ha' : ‖A (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ - φ₀ p₁.1) -
        A (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ - φ₀ p₂.1)‖ ≤
        (‖A‖ * (tb.L_Y + pl.Lφ₀)) * ‖p₁ - p₂‖ := by
      rw [← map_sub]; have hd1 := (norm_snd_le _).trans hlipY
      have hd2 := (pl.hLφ₀ p₁.1 ⟨p₁, hp₁, rfl⟩ p₂.1 ⟨p₂, hp₂, rfl⟩).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) pl.hLφ₀0)
      refine (A.le_opNorm _).trans ?_
      rw [show (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ - φ₀ p₁.1) -
          (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ - φ₀ p₂.1) =
          (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ -
            nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ) - (φ₀ p₁.1 - φ₀ p₂.1) by abel]
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hd1 hd2))
        (norm_nonneg A)).trans_eq (by ring)
    have ha := norm_smul_sub_smul_le (inv_nonneg.mpr (sq_nonneg ε)) ha'
    have hb := norm_smul_sub_smul_le (inv_nonneg.mpr hε.1.le)
      ((fg.hLg1 θ _ hy1 _ hy2).trans (mul_le_mul_of_nonneg_left hlipY fg.hLg10))
    have hc : ‖g₂ p₁.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₁.1 p₁.2 θ) θ -
        g₂ p₂.1 (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε p₂.1 p₂.2 θ) θ‖ ≤ (fg.Lg2 * tb.L_Y) * ‖p₁ - p₂‖ :=
      (fg.hLg2 θ _ hy1 _ hy2).trans ((mul_le_mul_of_nonneg_left hlipY fg.hLg20).trans_eq (by ring))
    have hd := norm_smul_sub_smul_le hε.1.le ((h3_l _ ht_mem _ hy1 _ hy2).2.trans
      ((mul_le_mul_of_nonneg_right (le_max_left L3 0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hlipY hL3'0)))
    rw [show ∀ u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄ : F, (u₁ + u₂ + u₃ + u₄) - (w₁ + w₂ + w₃ + w₄) =
      (u₁ - w₁) + (u₂ - w₂) + (u₃ - w₃) + (u₄ - w₄) from fun _ _ _ _ _ _ _ _ ↦ by abel]
    exact (norm_add4_le _ _ _ _).trans ((add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans_eq
      (by dsimp [L_sy]; ring))
  have hd0_l := hclm (fun x _ ↦ fderiv ℝ φ₀ x) pd.h0 pl.hLDφ₀0 (fun x hx _ ↦ pd.b0 x hx)
    (fun _ x₁ hx₁ x₂ hx₂ ↦ pl.hLDφ₀ x₁ hx₁ x₂ hx₂) 0
  have hd1_l := hclm (fun x s ↦ fderiv ℝ (fun w ↦ reducedPhi1 φ₀ A T f₁ g₁ w s) x)
    pd.h1 pl.hLDφ₁0 pd.b1 pl.hLDφ₁ θ
  have hd2_l := hclm (fun x s ↦ fderiv ℝ (fun w ↦ reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ w s) x)
    pd.h2 pl.hLDφ₂0 pd.b2 pl.hLDφ₂ θ
  have hab1_l := hlin_b _ _ pl.hLφ₁0 pl.hLb₁0 pl.hLφ₁ pl.hLb₁
  have hab2_l := hlin_b _ _ pl.hLφ₂0 pl.hLb₂0 pl.hLφ₂ pl.hLb₂
  have hbase_l : ‖(A p₁.2 + ε • shiftedH1 φ₀ f₁ g₁ p₁.1 p₁.2 θ +
        (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₁.1 p₁.2 θ) -
      (A p₂.2 + ε • shiftedH1 φ₀ f₁ g₁ p₂.1 p₂.2 θ +
        (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₂.1 p₂.2 θ)‖ ≤
      (‖A‖ + ε * vh.Lh1 + (ε ^ 2) * vh.Lh2) * ‖p₁ - p₂‖ := by
    rw [show ∀ u₁ u₂ u₃ w₁ w₂ w₃ : F, (u₁ + u₂ + u₃) - (w₁ + w₂ + w₃) =
      (u₁ - w₁) + (u₂ - w₂) + (u₃ - w₃) from fun _ _ _ _ _ _ ↦ by abel, ← map_sub]
    have ha := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by simpa [Prod.snd_sub] using norm_snd_le (p₁ - p₂)) (norm_nonneg A))
    have hb := norm_smul_sub_smul_le hε.1.le (vh.hLh1 θ p₁ hp₁ p₂ hp₂)
    have hc := norm_smul_sub_smul_le (sq_nonneg ε) (vh.hLh2 θ p₁ hp₁ p₂ hp₂)
    exact ((norm_add3_le _ _ _).trans (add_le_add (add_le_add ha hb) hc)).trans_eq (by ring)
  rw [shiftedH3_def, shiftedH3_def, exactTauRHSZ_def, exactTauRHSZ_def,
    ite_eq_left_iff.mpr fun h ↦ (h hε.1).elim, ite_eq_left_iff.mpr fun h ↦ (h hε.1).elim,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.1.le 3)),
    show ∀ (u₁ u₂ u₃ u₄ u₅ u₆ u₇ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : F),
      (u₁ - u₂ - u₃ - u₄ - u₅ - u₆ - u₇) - (w₁ - w₂ - w₃ - w₄ - w₅ - w₆ - w₇) =
        (u₁ - w₁) - (u₂ - w₂) - (u₃ - w₃) - (u₄ - w₄) - (u₅ - w₅) - (u₆ - w₆) - (u₇ - w₇) from
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel]
  dsimp only [θ] at hsy_l hd1_l hd2_l hab1_l hab2_l hbase_l
  have hnum_le : ‖_‖ ≤ L_num * ‖p₁ - p₂‖ :=
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_smul_sub_smul_le (sq_nonneg ε) hsy_l) hd0_l))
          (norm_smul_sub_smul_le hε.1.le hab1_l))) (norm_smul_sub_smul_le hε.1.le hd1_l)))
        (norm_smul_sub_smul_le (sq_nonneg ε) hab2_l))) (norm_smul_sub_smul_le (sq_nonneg ε) hd2_l)))
      hbase_l)).trans_eq (by dsimp [L_num]; ring)
  refine (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr (pow_nonneg hε.1.le 3))).trans ?_
  rw [show L_h3 * ‖p₁ - p₂‖ = (ε ^ 3)⁻¹ * (L_num * ‖p₁ - p₂‖) + ‖p₁ - p₂‖ by dsimp [L_h3]; ring]
  exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)

end UniformBoundsAndLipschitz

end Papers.arxiv_2203_16808
