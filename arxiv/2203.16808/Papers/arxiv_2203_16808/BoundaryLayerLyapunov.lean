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
public import Papers.arxiv_2203_16808.NearIdentityShift
public import Papers.arxiv_2203_16808.NearIdentityBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.ODE.LocalStability

/-!
# Quadratic Lyapunov Boundary-Layer Decay (`arXiv:2203.16808v1`, Lemma B.2)

Quadratic Lyapunov estimate along compact tubes for the fast boundary-layer variable `z` in
Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired
3D Source Seeking* (`arXiv:2203.16808v1`, `3d_source_seeking.tex`,
Appendix B): since `A` is Hurwitz, `‖z(τ)‖ ≤ γ ‖z₀‖ exp(-λ τ) + α_z ε²`
with `γ ≥ 1, λ > 0` depending only on `A`.

## Main declarations

* `Papers.arxiv_2203_16808.shifted_fast_exp_bound`: uniform exponential boundary-layer decay
  `‖z(τ)‖ ≤ γ ‖z₀‖ exp(-λ τ) + α_z ε²` on compact tubes.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`, Appendix B,
  lines 452–468): Lyapunov estimate for `z(τ)`.

## Formalization notes

1. In Eq. (42) (`arXiv:2203.16808v1`, Appendix B), `h₂` evaluates
   `∂_w g₁(x, w, τ)|_{w = φ₀(x)}` at `φ₀(x)` rather than `z + φ₀(x)`, leaving an
   `O(ε⁻¹)` term in `h₃`; the `ε³ h₃` contribution to `dz/dτ` remains `O(ε²)` (`≤ C ε²`),
   which still yields `‖z(τ)‖ ≤ γ ‖z₀‖ exp(-λ τ) + α_z ε²`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2203_16808

open ODE

universe u

section HurwitzBoundaryLayer

/-- **Uniform Exponential Boundary-Layer Decay (`arXiv:2203.16808v1`, Appendix B)**: for a Hurwitz
operator `A`, there exist `λ > 0` and `γ ≥ 1` depending only on `A` such that on every compact
tube `K_x × closedBall 0 R_z`, solutions of the shifted fast-time system satisfy
`‖z(τ)‖ ≤ γ ‖z₀‖ exp(-λ τ) + α_z ε²` for all sufficiently small `ε > 0`. -/
theorem shifted_fast_exp_bound {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {A : F →L[ℝ] F} (hA : A.IsHurwitzStable) :
    ∃ lam > (0 : ℝ), ∃ gam ≥ (1 : ℝ),
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
        {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
        {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
        {φ₀ : E → F} {T : ℝ},
        IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T →
        ∀ {K_x : Set E}, IsCompact K_x → ∀ {R_z : ℝ}, 0 < R_z →
          ∃ eps_fast > (0 : ℝ), ∃ α_z > (0 : ℝ),
            ∀ ε ∈ Ioc (0 : ℝ) eps_fast, ∀ t₀ τ₁ : ℝ, 0 ≤ τ₁ →
              ∀ {X : Set E} {x₀ : E} {z₀ : F} {x : ℝ → E} {z : ℝ → F},
                IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ x z →
                (∀ τ ∈ Icc (0 : ℝ) τ₁, x τ ∈ K_x ∧ z τ ∈ closedBall (0 : F) R_z) →
                ∀ τ ∈ Icc (0 : ℝ) τ₁,
                  ‖z τ‖ ≤ gam * ‖z₀‖ * Real.exp (-lam * τ) + α_z * ε ^ 2 := by
  let d : ℕ := Module.finrank ℝ F
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (e.toContinuousLinearMap.comp A).comp e.symm.toContinuousLinearMap
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
  obtain ⟨c₁, c₂, hc₁, hc₂, hquad⟩ := hB.exists_lyapunovQuadratic_bounds
  obtain ⟨c₃, hc₃, hbil⟩ := hB.exists_abs_lyapunovBilinForm_le
  let Ne : ℝ := ‖(e : F →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1
  let Nes : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] F)‖ + 1
  have hNe : 0 < Ne := by dsimp [Ne]; positivity
  have hNes : 0 < Nes := by dsimp [Nes]; positivity
  have he_le : ∀ z : F, ‖e z‖ ≤ Ne * ‖z‖ := fun z ↦
    ((e : F →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (by dsimp [Ne]; linarith) (norm_nonneg z))
  have hz_le : ∀ z : F, ‖z‖ ≤ Nes * ‖e z‖ := fun z ↦ by
    calc ‖z‖ = ‖e.symm (e z)‖ := by simp
      _ ≤ ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] F)‖ * ‖e z‖ :=
          (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] F).le_opNorm (e z)
      _ ≤ Nes * ‖e z‖ := mul_le_mul_of_nonneg_right (by dsimp [Nes]; linarith) (norm_nonneg _)
  let α₁ : ℝ := c₁ / Nes ^ 2
  let α₂ : ℝ := c₂ * Ne ^ 2
  let α₃ : ℝ := 1 / Nes ^ 2
  let α₄ : ℝ := 2 * c₃ * Ne ^ 2
  have hα₁ : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₂ : 0 < α₂ := by dsimp [α₂]; positivity
  have hα₃ : 0 < α₃ := by dsimp [α₃]; positivity
  have hα₄ : 0 < α₄ := by dsimp [α₄]; positivity
  let lam : ℝ := α₃ / (4 * α₂)
  let gam : ℝ := Real.sqrt (α₂ / α₁) + 1
  refine ⟨lam, by dsimp [lam]; positivity, gam,
    by dsimp [gam]; linarith [Real.sqrt_nonneg (α₂ / α₁)], ?_⟩
  intro E _ _ _ f₁ f₂ f₃ g₁ g₂ g₃ φ₀ T hreg K_x hKx R_z hRz
  let K : Set (E × F) := K_x ×ˢ closedBall (0 : F) R_z
  have hK : IsCompact K := hKx.prod (isCompact_closedBall (0 : F) R_z)
  obtain ⟨ε₀, hε₀, _, _, _, _, L_h1, hLh1, L_h2, hLh2, _, _, _, _, _, _, _, _,
    _, _, B_h3, hBh3, C_h3, hCh3, hbounds⟩ := hreg.exists_shifted_bounds hK
  let C_rem : ℝ := α₄ ^ 2 * (B_h3 + C_h3) ^ 2 / α₃ + 1
  have hCrem : 0 < C_rem := by dsimp [C_rem]; positivity
  let α_z : ℝ := Real.sqrt (C_rem / (2 * lam * α₁)) + 1
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let eps_fast : ℝ := min ε₀ (min 1 (α₃ / (4 * α₄ * (L_h1 + L_h2) + 1)))
  refine ⟨eps_fast, by dsimp [eps_fast]; positivity, α_z,
    by dsimp [α_z]; linarith [Real.sqrt_nonneg (C_rem / (2 * lam * α₁))], ?_⟩
  intro ε hε t₀ τ₁ hτ₁ X x₀ z₀ x z hsol hmemK τ hτ
  have hε0 : 0 < ε := hε.1
  have hε_le_ε0 : ε ≤ ε₀ := hε.2.trans (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_small : ε ≤ α₃ / (4 * α₄ * (L_h1 + L_h2) + 1) :=
    hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let W : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (e (z s))
  have hV_low : ∀ v : F, α₁ * ‖v‖ ^ 2 ≤ B.lyapunovQuadratic (e v) := fun v ↦ by
    have h1 := (hquad (e v)).1
    have h2 : ‖v‖ ^ 2 ≤ Nes ^ 2 * ‖e v‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) (hz_le v) 2; rwa [mul_pow] at this
    dsimp [α₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hNes)]
    calc c₁ * ‖v‖ ^ 2 ≤ c₁ * (Nes ^ 2 * ‖e v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hc₁.le
      _ = (c₁ * ‖e v‖ ^ 2) * Nes ^ 2 := by ring
      _ ≤ B.lyapunovQuadratic (e v) * Nes ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hV_up : ∀ v : F, B.lyapunovQuadratic (e v) ≤ α₂ * ‖v‖ ^ 2 := fun v ↦ by
    have h1 := (hquad (e v)).2
    have h2 : ‖e v‖ ^ 2 ≤ Ne ^ 2 * ‖v‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg (e v)) (he_le v) 2; rwa [mul_pow] at this
    dsimp [α₂]
    calc B.lyapunovQuadratic (e v) ≤ c₂ * ‖e v‖ ^ 2 := h1
      _ ≤ c₂ * (Ne ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hc₂.le
      _ = c₂ * Ne ^ 2 * ‖v‖ ^ 2 := by ring
  have hW_deriv : ∀ s ∈ Icc (0 : ℝ) τ₁,
      HasDerivWithinAt W
        (2 * B.lyapunovBilinForm (e (z s))
          (B (e (z s)) +
            e (ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
              (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
              (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s)))
        (Icc 0 τ₁) s ∧
      2 * B.lyapunovBilinForm (e (z s))
        (B (e (z s)) +
          e (ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
            (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
            (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s)) ≤
        -(2 * lam) * W s + C_rem * ε ^ 4 := by
    intro s hs
    let θ := s + (ε ^ 2)⁻¹ * t₀
    let rem := ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) θ +
      (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) θ +
      (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s
    have hzd := (hsol.2.2 s hs).2.2
    have hezd : HasDerivWithinAt (fun r ↦ e (z r)) (B (e (z s)) + e rem) (Icc 0 τ₁) s := by
      refine ((e : F →L[ℝ] EuclideanSpace ℝ (Fin d)).hasFDerivAt.comp_hasDerivWithinAt
        s hzd).congr_deriv ?_
      rw [add_assoc (A (z s)), add_assoc (A (z s)), map_add]; congr 1; simp [B]
    have hwd := hB.hasDerivWithinAt_lyapunovQuadratic_comp hezd
    refine ⟨hwd, ?_⟩
    rw [hB.lyapunovBilinForm_add_right, mul_add, hB.two_mul_lyapunovBilinForm_apply]
    have hpsK : (x s, z s) ∈ K := ⟨(hmemK s hs).1, (hmemK s hs).2⟩
    have h0K : (x s, (0 : F)) ∈ K :=
      ⟨(hmemK s hs).1, mem_closedBall.mpr (by simp [hRz.le])⟩
    have hbnd_θ := hbounds ε ⟨hε0, hε_le_ε0⟩ t₀ θ (x s, z s) hpsK (x s, 0) h0K
    have hbnd_s := hbounds ε ⟨hε0, hε_le_ε0⟩ t₀ s (x s, z s) hpsK (x s, 0) h0K
    have hh1_le : ‖shiftedH1 φ₀ f₁ g₁ (x s) (z s) θ‖ ≤ L_h1 * ‖z s‖ := by
      have h1 := hbnd_θ.2.2.1
      rw [shiftedH1_zero, sub_zero] at h1
      refine h1.trans ?_
      have hd : ‖((x s, z s) : E × F) - (x s, 0)‖ = ‖z s‖ := by simp [Prod.norm_def]
      rw [hd]
    have hh2_le : ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) θ‖ ≤ L_h2 * ‖z s‖ := by
      have h2 := hbnd_θ.2.2.2.1
      rw [shiftedH2_zero, sub_zero] at h2
      refine h2.trans ?_
      have hd : ‖((x s, z s) : E × F) - (x s, 0)‖ = ‖z s‖ := by simp [Prod.norm_def]
      rw [hd]
    have hh3_le : ‖(ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s‖ ≤
        (B_h3 + C_h3) * ε ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le 3)]
      have h3 := hbnd_s.2.2.2.2.2.2.2.2.2
      calc ε ^ 3 * ‖shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s‖
          ≤ ε ^ 3 * (B_h3 + C_h3 * ε⁻¹) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hε0.le 3)
        _ = (B_h3 * ε + C_h3) * ε ^ 2 := by
            have he2 : ε ^ 3 = ε ^ 2 * ε := by ring
            rw [he2, mul_add, mul_assoc (ε ^ 2) ε (C_h3 * ε⁻¹), ← mul_assoc ε C_h3 ε⁻¹,
              mul_comm ε C_h3, mul_assoc C_h3 ε ε⁻¹, mul_inv_cancel₀ hε0.ne', mul_one]
            ring
        _ ≤ (B_h3 + C_h3) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_right hBh3.le hε_le1])
              (sq_nonneg ε)
    have hrem_le : ‖rem‖ ≤ ε * (L_h1 + L_h2) * ‖z s‖ + (B_h3 + C_h3) * ε ^ 2 := by
      have h1 : ‖ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) θ‖ ≤ ε * L_h1 * ‖z s‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε0.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left hh1_le hε0.le
      have h2 : ‖(ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) θ‖ ≤ ε * L_h2 * ‖z s‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
        have hεsq : ε ^ 2 ≤ ε := (sq ε).symm ▸ mul_le_of_le_one_right hε0.le hε_le1
        calc ε ^ 2 * ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) θ‖
            ≤ ε * (L_h2 * ‖z s‖) := mul_le_mul hεsq hh2_le (norm_nonneg _) hε0.le
          _ = ε * L_h2 * ‖z s‖ := by ring
      have htri : ‖rem‖ ≤
          ‖ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) θ‖ +
            ‖(ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) θ‖ +
            ‖(ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hsum := htri.trans (add_le_add (add_le_add h1 h2) hh3_le)
      linarith [show ε * L_h1 * ‖z s‖ + ε * L_h2 * ‖z s‖ = ε * (L_h1 + L_h2) * ‖z s‖ by ring]
    have hbil_le : 2 * B.lyapunovBilinForm (e (z s)) (e rem) ≤
        α₄ * ‖z s‖ * (ε * (L_h1 + L_h2) * ‖z s‖ + (B_h3 + C_h3) * ε ^ 2) := by
      calc 2 * B.lyapunovBilinForm (e (z s)) (e rem)
          ≤ 2 * |B.lyapunovBilinForm (e (z s)) (e rem)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
        _ ≤ 2 * (c₃ * ‖e (z s)‖ * ‖e rem‖) :=
            mul_le_mul_of_nonneg_left (hbil (e (z s)) (e rem)) zero_le_two
        _ ≤ 2 * (c₃ * (Ne * ‖z s‖) * (Ne * ‖rem‖)) := by
            gcongr
            · exact he_le (z s)
            · exact he_le rem
        _ = α₄ * ‖z s‖ * ‖rem‖ := by dsimp [α₄]; ring
        _ ≤ α₄ * ‖z s‖ * (ε * (L_h1 + L_h2) * ‖z s‖ + (B_h3 + C_h3) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hrem_le (by positivity)
    have hquad_neg : -(‖e (z s)‖ ^ 2) ≤ -α₃ * ‖z s‖ ^ 2 := by
      have h1 : ‖z s‖ ^ 2 ≤ Nes ^ 2 * ‖e (z s)‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg (z s)) (hz_le (z s)) 2; rwa [mul_pow] at this
      have h2 : α₃ * ‖z s‖ ^ 2 ≤ ‖e (z s)‖ ^ 2 := by
        dsimp [α₃]; rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hNes)]
        linarith [show 1 * ‖z s‖ ^ 2 = ‖z s‖ ^ 2 by ring,
          show Nes ^ 2 * ‖e (z s)‖ ^ 2 = ‖e (z s)‖ ^ 2 * Nes ^ 2 by ring]
      linarith
    have hlin_damp : α₄ * ‖z s‖ * (ε * (L_h1 + L_h2) * ‖z s‖) ≤ (α₃ / 4) * ‖z s‖ ^ 2 := by
      have hε_bound : α₄ * ε * (L_h1 + L_h2) ≤ α₃ / 4 := by
        have h1 : ε * (4 * α₄ * (L_h1 + L_h2) + 1) ≤ α₃ :=
          (le_div_iff₀ (by positivity)).mp hε_small
        have h2 : 4 * (α₄ * ε * (L_h1 + L_h2)) ≤ α₃ := by
          linarith [show ε * (4 * α₄ * (L_h1 + L_h2) + 1) =
            4 * (α₄ * ε * (L_h1 + L_h2)) + ε by ring]
        linarith
      calc α₄ * ‖z s‖ * (ε * (L_h1 + L_h2) * ‖z s‖)
          = (α₄ * ε * (L_h1 + L_h2)) * ‖z s‖ ^ 2 := by ring
        _ ≤ (α₃ / 4) * ‖z s‖ ^ 2 := mul_le_mul_of_nonneg_right hε_bound (sq_nonneg _)
    have hamgm : α₄ * ‖z s‖ * ((B_h3 + C_h3) * ε ^ 2) ≤
        (α₃ / 4) * ‖z s‖ ^ 2 + C_rem * ε ^ 4 := by
      have hsq : 0 ≤ (α₃ / 2 * ‖z s‖ - α₄ * (B_h3 + C_h3) * ε ^ 2) ^ 2 := sq_nonneg _
      have hexp : 0 ≤ α₃ ^ 2 / 4 * ‖z s‖ ^ 2 - α₃ * (α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖) +
          α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4 := by
        linarith [show (α₃ / 2 * ‖z s‖ - α₄ * (B_h3 + C_h3) * ε ^ 2) ^ 2 =
          α₃ ^ 2 / 4 * ‖z s‖ ^ 2 - α₃ * (α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖) +
          α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4 by ring]
      have hdiv : α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖ ≤
          (α₃ / 4) * ‖z s‖ ^ 2 + (α₄ ^ 2 * (B_h3 + C_h3) ^ 2 / α₃) * ε ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hα₃.le)
        have h1 : (α₃ ^ 2 / 4 * ‖z s‖ ^ 2) * α₃⁻¹ = (α₃ / 4) * ‖z s‖ ^ 2 := by
          field_simp [hα₃.ne']
        have h2 : (α₃ * (α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖)) * α₃⁻¹ =
            α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖ := by field_simp [hα₃.ne']
        have h3 : (α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4) * α₃⁻¹ =
            α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4 / α₃ := div_eq_mul_inv _ _
        have hle' : α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖ ≤
            (α₃ / 4) * ‖z s‖ ^ 2 + α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4 / α₃ := by
          linarith [show (α₃ ^ 2 / 4 * ‖z s‖ ^ 2 - α₃ * (α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖) +
            α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4) * α₃⁻¹ =
            (α₃ ^ 2 / 4 * ‖z s‖ ^ 2) * α₃⁻¹ - (α₃ * (α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖)) * α₃⁻¹ +
            (α₄ ^ 2 * (B_h3 + C_h3) ^ 2 * ε ^ 4) * α₃⁻¹ by ring]
        exact hle'.trans_eq (by ring)
      have hcrem_le : (α₄ ^ 2 * (B_h3 + C_h3) ^ 2 / α₃) * ε ^ 4 ≤ C_rem * ε ^ 4 := by
        dsimp [C_rem]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (pow_nonneg hε0.le 4)
      linarith [show α₄ * ‖z s‖ * ((B_h3 + C_h3) * ε ^ 2) =
        α₄ * (B_h3 + C_h3) * ε ^ 2 * ‖z s‖ by ring]
    have hW_bound : -(2 * lam) * W s ≥ -(α₃ / 2) * ‖z s‖ ^ 2 := by
      have hup := hV_up (z s)
      have h2lam : 2 * lam * W s ≤ (α₃ / 2) * ‖z s‖ ^ 2 := by
        calc 2 * lam * W s ≤ 2 * lam * (α₂ * ‖z s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hup (by positivity)
          _ = (α₃ / 2) * ‖z s‖ ^ 2 := by dsimp [lam]; field_simp [hα₂.ne']; ring
      linarith
    linarith [show α₄ * ‖z s‖ * (ε * (L_h1 + L_h2) * ‖z s‖ + (B_h3 + C_h3) * ε ^ 2) =
      α₄ * ‖z s‖ * (ε * (L_h1 + L_h2) * ‖z s‖) + α₄ * ‖z s‖ * ((B_h3 + C_h3) * ε ^ 2) by ring]
  let u : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * W s
  let v : ℝ → ℝ := fun s ↦ (C_rem * ε ^ 4 / (2 * lam)) * Real.exp (2 * lam * s)
  have huv_deriv : ∀ s ∈ Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun r ↦ u r - v r)
        ((2 * lam * Real.exp (2 * lam * s) * W s +
          Real.exp (2 * lam * s) *
            (2 * B.lyapunovBilinForm (e (z s))
              (B (e (z s)) +
                e (ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
                  (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
                  (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s)))) -
          (C_rem * ε ^ 4) * Real.exp (2 * lam * s))
        (Icc 0 τ) s := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) τ₁ := ⟨hs.1, hs.2.trans hτ.2⟩
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * lam * r))
        (2 * lam * Real.exp (2 * lam * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * lam * r) (2 * lam) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * lam)
      exact ((Real.hasDerivAt_exp (2 * lam * s)).comp s hlin).congr_deriv (by ring)
    have hu_d : HasDerivWithinAt u
        (2 * lam * Real.exp (2 * lam * s) * W s + Real.exp (2 * lam * s) * _) (Icc 0 τ) s :=
      (hexp_d.hasDerivWithinAt).mul ((hW_deriv s hs1).1.mono (Icc_subset_Icc_right hτ.2))
    have hv_d : HasDerivWithinAt v ((C_rem * ε ^ 4) * Real.exp (2 * lam * s)) (Icc 0 τ) s := by
      refine (hexp_d.hasDerivWithinAt.const_mul (C_rem * ε ^ 4 / (2 * lam))).congr_deriv ?_
      field_simp [hlam.ne']
    exact hu_d.sub hv_d
  have hmono : MonotoneOn (fun r ↦ v r - u r) (Icc 0 τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
      (fun s hs ↦ ((huv_deriv s hs).neg.congr (f₁ := fun r ↦ v r - u r)
        (fun r _ ↦ by dsimp; ring) (by dsimp; ring)).continuousWithinAt)
      (fun s hs ↦ ((huv_deriv s (interior_subset hs)).neg.congr (f₁ := fun r ↦ v r - u r)
        (fun r _ ↦ by dsimp; ring) (by dsimp; ring)).mono interior_subset)
      (fun s hs ↦ ?_)
    have hs1 : s ∈ Icc (0 : ℝ) τ₁ := ⟨(interior_subset hs).1, (interior_subset hs).2.trans hτ.2⟩
    have hb := (hW_deriv s hs1).2
    have hexp_pos : 0 < Real.exp (2 * lam * s) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hb hexp_pos.le
    linarith [show -(2 * lam * Real.exp (2 * lam * s) * W s +
        Real.exp (2 * lam * s) * (2 * B.lyapunovBilinForm (e (z s))
          (B (e (z s)) + e (ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
            (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
            (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s))) -
        (C_rem * ε ^ 4) * Real.exp (2 * lam * s)) =
      Real.exp (2 * lam * s) * (-(2 * lam) * W s + C_rem * ε ^ 4) -
        Real.exp (2 * lam * s) * (2 * B.lyapunovBilinForm (e (z s))
          (B (e (z s)) + e (ε • shiftedH1 φ₀ f₁ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
            (ε ^ 2) • shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
            (ε ^ 3) • shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x s) (z s) s))) by ring]
  have hdiff_le : v 0 - u 0 ≤ v τ - u τ := hmono ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
  have hv0_pos : 0 ≤ v 0 := by dsimp [v]; positivity
  have hu0_eq : u 0 = W 0 := by simp [u]
  have huτ_le : u τ ≤ W 0 + v τ := by linarith
  have hWτ_le : W τ ≤ Real.exp (-2 * lam * τ) * W 0 + C_rem * ε ^ 4 / (2 * lam) := by
    have hexp_neg : 0 < Real.exp (-2 * lam * τ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left huτ_le hexp_neg.le
    have h1 : Real.exp (-2 * lam * τ) * u τ = W τ := by
      dsimp [u]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have h2 : Real.exp (-2 * lam * τ) * v τ = C_rem * ε ^ 4 / (2 * lam) := by
      dsimp [v]; rw [mul_comm (C_rem * ε ^ 4 / (2 * lam)), ← mul_assoc, ← Real.exp_add]
      ring_nf; simp
    rw [h1, mul_add, h2] at hmul; exact hmul
  have hz_sq_le : ‖z τ‖ ^ 2 ≤
      (Real.sqrt (α₂ / α₁) * ‖z₀‖ * Real.exp (-lam * τ) +
        Real.sqrt (C_rem / (2 * lam * α₁)) * ε ^ 2) ^ 2 := by
    have hlow := hV_low (z τ)
    have hup0 : W 0 ≤ α₂ * ‖z₀‖ ^ 2 := by simpa [W, hsol.2.1] using hV_up (z 0)
    have hdiv : ‖z τ‖ ^ 2 ≤ (α₂ / α₁) * ‖z₀‖ ^ 2 * Real.exp (-2 * lam * τ) +
        (C_rem / (2 * lam * α₁)) * ε ^ 4 := by
      have hα_mul : α₁ * ‖z τ‖ ^ 2 ≤
          α₁ * ((α₂ / α₁) * ‖z₀‖ ^ 2 * Real.exp (-2 * lam * τ) +
            (C_rem / (2 * lam * α₁)) * ε ^ 4) := by
        have h1 : α₁ * ((α₂ / α₁) * ‖z₀‖ ^ 2 * Real.exp (-2 * lam * τ)) =
            Real.exp (-2 * lam * τ) * (α₂ * ‖z₀‖ ^ 2) := by
          field_simp [hα₁.ne']
        have h2 : α₁ * ((C_rem / (2 * lam * α₁)) * ε ^ 4) = C_rem * ε ^ 4 / (2 * lam) := by
          field_simp [hα₁.ne', hlam.ne']
        rw [mul_add, h1, h2]
        have h3 := mul_le_mul_of_nonneg_left hup0 (Real.exp_pos (-2 * lam * τ)).le
        linarith
      exact (mul_le_mul_iff_of_pos_left hα₁).mp hα_mul
    have hsq1 : (Real.sqrt (α₂ / α₁) * ‖z₀‖ * Real.exp (-lam * τ)) ^ 2 =
        (α₂ / α₁) * ‖z₀‖ ^ 2 * Real.exp (-2 * lam * τ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hα₂.le hα₁.le), ← Real.exp_nat_mul]
      ring_nf
    have hsq2 : (Real.sqrt (C_rem / (2 * lam * α₁)) * ε ^ 2) ^ 2 =
        (C_rem / (2 * lam * α₁)) * ε ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hcross : 0 ≤ 2 * (Real.sqrt (α₂ / α₁) * ‖z₀‖ * Real.exp (-lam * τ)) *
        (Real.sqrt (C_rem / (2 * lam * α₁)) * ε ^ 2) := by positivity
    linarith [add_sq (Real.sqrt (α₂ / α₁) * ‖z₀‖ * Real.exp (-lam * τ))
      (Real.sqrt (C_rem / (2 * lam * α₁)) * ε ^ 2)]
  have hz_abs : ‖z τ‖ ≤ Real.sqrt (α₂ / α₁) * ‖z₀‖ * Real.exp (-lam * τ) +
      Real.sqrt (C_rem / (2 * lam * α₁)) * ε ^ 2 :=
    le_of_sq_le_sq hz_sq_le (by positivity)
  have h1 : Real.sqrt (α₂ / α₁) * ‖z₀‖ * Real.exp (-lam * τ) ≤
      gam * ‖z₀‖ * Real.exp (-lam * τ) := by
    have hgam : Real.sqrt (α₂ / α₁) ≤ gam := by dsimp [gam]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgam (norm_nonneg z₀))
      (Real.exp_pos (-lam * τ)).le
  have h2 : Real.sqrt (C_rem / (2 * lam * α₁)) * ε ^ 2 ≤ α_z * ε ^ 2 := by
    have haz : Real.sqrt (C_rem / (2 * lam * α₁)) ≤ α_z := by dsimp [α_z]; linarith
    exact mul_le_mul_of_nonneg_right haz (sq_nonneg ε)
  linarith

end HurwitzBoundaryLayer

end Papers.arxiv_2203_16808
