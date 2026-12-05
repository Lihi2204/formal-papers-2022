module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06986.LinearCaseBasic
public import Papers.arxiv_2209_06986.ReducedUniqueness

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unique Isochronous Periodic Surface for `μ < 0` and Full Proposition 1.3

This file completes the proof of Proposition 1.3 (Section 4.1, Case 3) of Castañeda and
Rebollo-Perdomo (`arXiv:2209.06986`):
- Affine rescaling homeomorphism `PhiVmuToVred β hβ` conjugating `Vmu (-β^2)` to `Vred` with
  positive time scaling `τ = √β · t`.
- Transfer of two-sided escape, periodic orbits, periodic surfaces, and isochronous periodic
  surfaces along `PhiVmuToVred` and `PhiToVmu`.
- Existence and strict uniqueness of the isochronous periodic surface `periodicSurface` for
  `μ < 0`, together with two-sided escape on its complement (`prop_1_3_part2c`).
- Assembly of the complete `proposition_1_3` covering parts 1, 2(a), 2(b), and 2(c), plus
  concrete non-vacuity witnesses for all parameter regimes.

All proofs rely solely on standard Lean axioms.
-/

namespace Papers.arxiv_2209_06986

open Polynomial Set Filter Topology Real

public section

noncomputable section

/-! ### 1. Affine Rescaling Between `Vmu (-β^2)` and `Vred` -/

/-- Affine homeomorphism mapping `Vmu (-β^2)` to `Vred` with time scaling `τ = √β · t`:
`(X, Y, Z) ↦ (X / √β, Y / β + 1, Z / (β √β))`. -/
def PhiVmuToVred (β : ℝ) (hβ : 0 < β) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun q := ![q 0 / Real.sqrt β, q 1 / β + 1, q 2 / (β * Real.sqrt β)]
  invFun r := ![Real.sqrt β * r 0, β * (r 1 - 1), β * Real.sqrt β * r 2]
  left_inv q := by
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hs_ne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
    ext i; fin_cases i
    · change Real.sqrt β * (q 0 / Real.sqrt β) = q 0; field_simp
    · change β * (q 1 / β + 1 - 1) = q 1; field_simp; ring
    · change β * Real.sqrt β * (q 2 / (β * Real.sqrt β)) = q 2; field_simp
  right_inv r := by
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hs_ne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
    ext i; fin_cases i
    · change Real.sqrt β * r 0 / Real.sqrt β = r 0; field_simp
    · change β * (r 1 - 1) / β + 1 = r 1; field_simp; ring
    · change β * Real.sqrt β * r 2 / (β * Real.sqrt β) = r 2; field_simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).div_const _
    · exact ((continuous_apply 1).div_const _).add continuous_const
    · exact (continuous_apply 2).div_const _
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (continuous_apply 0)
    · exact continuous_const.mul ((continuous_apply 1).sub continuous_const)
    · exact continuous_const.mul (continuous_apply 2)

@[simp] theorem PhiVmuToVred_apply_zero (β : ℝ) (hβ : 0 < β) (q : Fin 3 → ℝ) :
    PhiVmuToVred β hβ q 0 = q 0 / Real.sqrt β := by unfold PhiVmuToVred; rfl

@[simp] theorem PhiVmuToVred_apply_one (β : ℝ) (hβ : 0 < β) (q : Fin 3 → ℝ) :
    PhiVmuToVred β hβ q 1 = q 1 / β + 1 := by unfold PhiVmuToVred; rfl

@[simp] theorem PhiVmuToVred_apply_two (β : ℝ) (hβ : 0 < β) (q : Fin 3 → ℝ) :
    PhiVmuToVred β hβ q 2 = q 2 / (β * Real.sqrt β) := by unfold PhiVmuToVred; rfl

@[simp] theorem PhiVmuToVred_symm_apply_zero (β : ℝ) (hβ : 0 < β) (r : Fin 3 → ℝ) :
    (PhiVmuToVred β hβ).symm r 0 = Real.sqrt β * r 0 := by unfold PhiVmuToVred; rfl

@[simp] theorem PhiVmuToVred_symm_apply_one (β : ℝ) (hβ : 0 < β) (r : Fin 3 → ℝ) :
    (PhiVmuToVred β hβ).symm r 1 = β * (r 1 - 1) := by unfold PhiVmuToVred; rfl

@[simp] theorem PhiVmuToVred_symm_apply_two (β : ℝ) (hβ : 0 < β) (r : Fin 3 → ℝ) :
    (PhiVmuToVred β hβ).symm r 2 = β * Real.sqrt β * r 2 := by unfold PhiVmuToVred; rfl

private theorem hasDerivAt_PhiVmuToVred_comp {β : ℝ} (hβ : 0 < β)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ (Vmu (-(β ^ 2)) (γ t)) t) :
    HasDerivAt (fun s => PhiVmuToVred β hβ (γ s))
      (Real.sqrt β • Vred (PhiVmuToVred β hβ (γ t))) t := by
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hs_ne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (le_of_lt hβ)
  rw [hasDerivAt_pi] at hγ ⊢
  intro i
  fin_cases i
  · have h := (hγ 0).div_const (Real.sqrt β)
    change HasDerivAt (fun s => PhiVmuToVred β hβ (γ s) 0)
      ((Real.sqrt β • Vred (PhiVmuToVred β hβ (γ t))) 0) t
    simp only [PhiVmuToVred_apply_zero]
    convert h using 1
    simp only [Pi.smul_apply, smul_eq_mul, Vred_apply_zero, PhiVmuToVred_apply_one,
      Vmu_apply_zero]
    field_simp; rw [hsq]; ring
  · have h := ((hγ 1).div_const β).add_const (1 : ℝ)
    change HasDerivAt (fun s => PhiVmuToVred β hβ (γ s) 1)
      ((Real.sqrt β • Vred (PhiVmuToVred β hβ (γ t))) 1) t
    simp only [PhiVmuToVred_apply_one]
    convert h using 1
    simp only [Pi.smul_apply, smul_eq_mul, Vred_apply_one, PhiVmuToVred_apply_two,
      Vmu_apply_one]
    field_simp
  · have h := (hγ 2).div_const (β * Real.sqrt β)
    change HasDerivAt (fun s => PhiVmuToVred β hβ (γ s) 2)
      ((Real.sqrt β • Vred (PhiVmuToVred β hβ (γ t))) 2) t
    simp only [PhiVmuToVred_apply_two]
    convert h using 1
    simp only [Pi.smul_apply, smul_eq_mul, Vred_apply_two, PhiVmuToVred_apply_one,
      Vmu_apply_two]
    field_simp; rw [hsq]; ring

private theorem hasDerivAt_PhiVmuToVred_symm_comp {β : ℝ} (hβ : 0 < β)
    {η : ℝ → Fin 3 → ℝ} {t : ℝ} (hη : HasDerivAt η (Vred (η t)) t) :
    HasDerivAt (fun s => (PhiVmuToVred β hβ).symm (η s))
      ((Real.sqrt β)⁻¹ • Vmu (-(β ^ 2)) ((PhiVmuToVred β hβ).symm (η t))) t := by
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hs_ne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (le_of_lt hβ)
  rw [hasDerivAt_pi] at hη ⊢
  intro i
  fin_cases i
  · have h := (hη 0).const_mul (Real.sqrt β)
    change HasDerivAt (fun s => (PhiVmuToVred β hβ).symm (η s) 0)
      (((Real.sqrt β)⁻¹ • Vmu (-(β ^ 2)) ((PhiVmuToVred β hβ).symm (η t))) 0) t
    simp only [PhiVmuToVred_symm_apply_zero]
    convert h using 1
    simp only [Pi.smul_apply, smul_eq_mul, Vmu_apply_zero, PhiVmuToVred_symm_apply_one,
      Vred_apply_zero]
    field_simp; rw [hsq]
  · have h := ((hη 1).sub_const 1).const_mul β
    change HasDerivAt (fun s => (PhiVmuToVred β hβ).symm (η s) 1)
      (((Real.sqrt β)⁻¹ • Vmu (-(β ^ 2)) ((PhiVmuToVred β hβ).symm (η t))) 1) t
    simp only [PhiVmuToVred_symm_apply_one]
    convert h using 1
    simp only [Pi.smul_apply, smul_eq_mul, Vmu_apply_one, PhiVmuToVred_symm_apply_two,
      Vred_apply_one]
    field_simp
  · have h := (hη 2).const_mul (β * Real.sqrt β)
    change HasDerivAt (fun s => (PhiVmuToVred β hβ).symm (η s) 2)
      (((Real.sqrt β)⁻¹ • Vmu (-(β ^ 2)) ((PhiVmuToVred β hβ).symm (η t))) 2) t
    simp only [PhiVmuToVred_symm_apply_two]
    convert h using 1
    simp only [Pi.smul_apply, smul_eq_mul, Vmu_apply_two, PhiVmuToVred_symm_apply_one,
      Vred_apply_two]
    field_simp; rw [hsq]; ring

/-! ### 2. Transfer of Escape and Periodic Surfaces Under Positive Time-Scaled Conjugacy -/

private theorem escapesToInfinityBoth_iff_of_pos_timeScaled_diffeo
    {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : 0 < α)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (α⁻¹ • v (Φ.symm (η t))) t)
    (p : Fin 3 → ℝ) :
    EscapesToInfinityBoth v p ↔ EscapesToInfinityBoth w (Φ p) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hI : ∀ t, t ∈ maxInterval v p ↔ α * t ∈ maxInterval w (Φ p) :=
    mem_maxInterval_iff_of_timeScaled_diffeo Φ hα_ne hΦ hΦinv p
  have htr : ∀ t, t ∈ maxInterval v p → Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) (α * t) :=
    fun t ht => maxTrajectory_comp_of_timeScaled_diffeo hw Φ hα_ne hΦ p ht
  have hcomp_bound : ∀ (f : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (R : ℝ),
      ∃ M : ℝ, ∀ x : Fin 3 → ℝ, M + 1 ≤ ‖x‖ → R ≤ ‖f x‖ := fun f R => by
    have hcomp : IsCompact (f.symm '' Metric.closedBall (0 : Fin 3 → ℝ) (max R 0)) :=
      (isCompact_closedBall _ _).image f.symm.continuous
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    refine ⟨M, fun x hx => ?_⟩
    by_contra hlt; push Not at hlt
    have hmem : f x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (le_of_lt hlt) (le_max_left R 0)
    have hmem2 : x ∈ f.symm '' Metric.closedBall (0 : Fin 3 → ℝ) (max R 0) :=
      ⟨f x, hmem, f.symm_apply_apply x⟩
    have hle : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem2
    linarith
  rw [escapesToInfinityBoth_iff, escapesToInfinityBoth_iff,
    escapesToInfinityForward_iff, escapesToInfinityBackward_iff,
    escapesToInfinityForward_iff, escapesToInfinityBackward_iff]
  constructor
  · rintro ⟨hf, hb⟩
    refine ⟨fun R => ?_, fun R => ?_⟩
    · obtain ⟨M, hM⟩ := hcomp_bound Φ R
      obtain ⟨T, hT, hge⟩ := hf (M + 1)
      refine ⟨α * T, (hI T).mp hT, fun s hs hTs => ?_⟩
      have hsa : s / α ∈ maxInterval v p := (hI (s / α)).mpr (by rwa [mul_div_cancel₀ _ hα_ne])
      have hle : T ≤ s / α := (le_div_iff₀' hα).mpr hTs
      have h1 := hM _ (hge (s / α) hsa hle)
      rwa [htr (s / α) hsa, mul_div_cancel₀ _ hα_ne] at h1
    · obtain ⟨M, hM⟩ := hcomp_bound Φ R
      obtain ⟨T, hT, hge⟩ := hb (M + 1)
      refine ⟨α * T, (hI T).mp hT, fun s hs hsT => ?_⟩
      have hsa : s / α ∈ maxInterval v p := (hI (s / α)).mpr (by rwa [mul_div_cancel₀ _ hα_ne])
      have hle : s / α ≤ T := (div_le_iff₀' hα).mpr hsT
      have h1 := hM _ (hge (s / α) hsa hle)
      rwa [htr (s / α) hsa, mul_div_cancel₀ _ hα_ne] at h1
  · rintro ⟨hf, hb⟩
    refine ⟨fun R => ?_, fun R => ?_⟩
    · obtain ⟨M, hM⟩ := hcomp_bound Φ.symm R
      obtain ⟨T, hT, hge⟩ := hf (M + 1)
      have hTa : T / α ∈ maxInterval v p := (hI (T / α)).mpr (by rwa [mul_div_cancel₀ _ hα_ne])
      refine ⟨T / α, hTa, fun t ht hTt => ?_⟩
      have h1 := hM _ (hge (α * t) ((hI t).mp ht) ((div_le_iff₀' hα).mp hTt))
      rwa [← htr t ht, Φ.symm_apply_apply] at h1
    · obtain ⟨M, hM⟩ := hcomp_bound Φ.symm R
      obtain ⟨T, hT, hge⟩ := hb (M + 1)
      have hTa : T / α ∈ maxInterval v p := (hI (T / α)).mpr (by rwa [mul_div_cancel₀ _ hα_ne])
      refine ⟨T / α, hTa, fun t ht htT => ?_⟩
      have h1 := hM _ (hge (α * t) ((hI t).mp ht) ((le_div_iff₀' hα).mp htT))
      rwa [← htr t ht, Φ.symm_apply_apply] at h1

private theorem isPeriodicOrbitWithPeriod_iff_of_pos_timeScaled_diffeo
    {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : 0 < α)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (α⁻¹ • v (Φ.symm (η t))) t)
    (p : Fin 3 → ℝ) (T : ℝ) :
    IsPeriodicOrbitWithPeriod v p T ↔ IsPeriodicOrbitWithPeriod w (Φ p) (α * T) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hI : ∀ t, t ∈ maxInterval v p ↔ α * t ∈ maxInterval w (Φ p) :=
    mem_maxInterval_iff_of_timeScaled_diffeo Φ hα_ne hΦ hΦinv p
  have htr : ∀ t, t ∈ maxInterval v p → Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) (α * t) :=
    fun t ht => maxTrajectory_comp_of_timeScaled_diffeo hw Φ hα_ne hΦ p ht
  rw [isPeriodicOrbitWithPeriod_iff, isPeriodicOrbitWithPeriod_iff]
  constructor
  · rintro ⟨hT, hIv, hadd, hmin⟩
    have hIw : maxInterval w (Φ p) = univ := by
      ext s; simp only [mem_univ, iff_true]
      have := (hI (s / α)).mp (hIv ▸ mem_univ _)
      rwa [mul_div_cancel₀ _ hα_ne] at this
    refine ⟨mul_pos hα hT, hIw, fun s => ?_, fun s hs0 hsT heq => ?_⟩
    · have h1 := htr (s / α + T) (hIv ▸ mem_univ _)
      have h2 := htr (s / α) (hIv ▸ mem_univ _)
      rw [hadd (s / α), h2] at h1
      rw [show α * (s / α + T) = s + α * T by field_simp [hα_ne]] at h1
      rw [mul_div_cancel₀ _ hα_ne] at h1
      exact h1.symm
    · have h1 := htr (s / α) (hIv ▸ mem_univ _)
      rw [mul_div_cancel₀ _ hα_ne, heq] at h1
      exact hmin (s / α) (div_pos hs0 hα) ((div_lt_iff₀' hα).mpr hsT) (Φ.injective h1)
  · rintro ⟨hαT, hIw, hadd, hmin⟩
    have hT : 0 < T := by nlinarith
    have hIv : maxInterval v p = univ := by
      ext t; simp only [mem_univ, iff_true]
      exact (hI t).mpr (hIw ▸ mem_univ _)
    refine ⟨hT, hIv, fun t => ?_, fun t ht0 htT heq => ?_⟩
    · apply Φ.injective
      rw [htr (t + T) (hIv ▸ mem_univ _), htr t (hIv ▸ mem_univ _), mul_add, hadd]
    · have h1 := htr t (hIv ▸ mem_univ _)
      rw [heq] at h1
      exact hmin (α * t) (mul_pos hα ht0) (mul_lt_mul_of_pos_left htT hα) h1.symm

private theorem isPeriodicSurface_iff_of_pos_timeScaled_diffeo
    {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : 0 < α)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (α⁻¹ • v (Φ.symm (η t))) t)
    (S : Set (Fin 3 → ℝ)) :
    IsPeriodicSurface v S ↔ IsPeriodicSurface w (Φ '' S) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have htr : ∀ p t, t ∈ maxInterval v p →
      Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) (α * t) :=
    fun p t ht => maxTrajectory_comp_of_timeScaled_diffeo hw Φ hα_ne hΦ p ht
  have hI : ∀ p t, t ∈ maxInterval v p ↔ α * t ∈ maxInterval w (Φ p) :=
    mem_maxInterval_iff_of_timeScaled_diffeo Φ hα_ne hΦ hΦinv
  have hper : ∀ p T, IsPeriodicOrbitWithPeriod v p T ↔
      IsPeriodicOrbitWithPeriod w (Φ p) (α * T) :=
    isPeriodicOrbitWithPeriod_iff_of_pos_timeScaled_diffeo hw Φ hα hΦ hΦinv
  let eS : S ≃ₜ (Φ '' S : Set (Fin 3 → ℝ)) :=
    { toFun := fun p => ⟨Φ p.1, mem_image_of_mem Φ p.2⟩
      invFun := fun q => ⟨Φ.symm q.1, by
        rcases q.2 with ⟨p, hp, hpeq⟩
        rwa [← hpeq, Φ.symm_apply_apply]⟩
      left_inv := fun p => Subtype.ext (Φ.symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext (Φ.apply_symm_apply q.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk (fun q => by
        rcases q.2 with ⟨p, hp, hpeq⟩
        change Φ.symm q.1 ∈ S
        rwa [← hpeq, Φ.symm_apply_apply]) }
  rw [isPeriodicSurface_iff, isPeriodicSurface_iff]
  constructor
  · rintro ⟨⟨hhomeo⟩, hclosed, hinv, hperS⟩
    refine ⟨⟨hhomeo.trans eS⟩, Φ.isClosed_image.mpr hclosed, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ s
      obtain ⟨T, hTp⟩ := hperS p hp
      have hIv : maxInterval v p = univ := (isPeriodicOrbitWithPeriod_iff.mp hTp).2.1
      have hmem := hinv p hp (s / α)
      have h1 := htr p (s / α) (hIv ▸ mem_univ _)
      rw [mul_div_cancel₀ _ hα_ne] at h1
      rw [← h1]
      exact mem_image_of_mem Φ hmem
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨T, hTp⟩ := hperS p hp
      exact ⟨α * T, (hper p T).mp hTp⟩
  · rintro ⟨⟨hhomeo⟩, hclosed, hinv, hperS⟩
    refine ⟨⟨hhomeo.trans eS.symm⟩, Φ.isClosed_image.mp hclosed, ?_, ?_⟩
    · intro p hp t
      obtain ⟨T', hTp'⟩ := hperS (Φ p) (mem_image_of_mem Φ hp)
      have hIw : maxInterval w (Φ p) = univ := (isPeriodicOrbitWithPeriod_iff.mp hTp').2.1
      have hIv : t ∈ maxInterval v p := (hI p t).mpr (hIw ▸ mem_univ _)
      have hmem := hinv (Φ p) (mem_image_of_mem Φ hp) (α * t)
      rw [← htr p t hIv] at hmem
      rcases hmem with ⟨q, hq, hqeq⟩
      exact Φ.injective hqeq ▸ hq
    · intro p hp
      obtain ⟨T', hTp'⟩ := hperS (Φ p) (mem_image_of_mem Φ hp)
      refine ⟨T' / α, (hper p (T' / α)).mpr ?_⟩
      rwa [mul_div_cancel₀ _ hα_ne]

private theorem isIsochronousPeriodicSurface_iff_of_pos_timeScaled_diffeo
    {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : 0 < α)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (α⁻¹ • v (Φ.symm (η t))) t)
    (S : Set (Fin 3 → ℝ)) (T : ℝ) :
    IsIsochronousPeriodicSurface v S T ↔ IsIsochronousPeriodicSurface w (Φ '' S) (α * T) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have htr : ∀ p t, t ∈ maxInterval v p →
      Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) (α * t) :=
    fun p t ht => maxTrajectory_comp_of_timeScaled_diffeo hw Φ hα_ne hΦ p ht
  have hI : ∀ p t, t ∈ maxInterval v p ↔ α * t ∈ maxInterval w (Φ p) :=
    mem_maxInterval_iff_of_timeScaled_diffeo Φ hα_ne hΦ hΦinv
  have hper : ∀ p, IsPeriodicOrbitWithPeriod v p T ↔
      IsPeriodicOrbitWithPeriod w (Φ p) (α * T) := fun p =>
    isPeriodicOrbitWithPeriod_iff_of_pos_timeScaled_diffeo hw Φ hα hΦ hΦinv p T
  let eS : S ≃ₜ (Φ '' S : Set (Fin 3 → ℝ)) :=
    { toFun := fun p => ⟨Φ p.1, mem_image_of_mem Φ p.2⟩
      invFun := fun q => ⟨Φ.symm q.1, by
        rcases q.2 with ⟨p, hp, hpeq⟩
        rwa [← hpeq, Φ.symm_apply_apply]⟩
      left_inv := fun p => Subtype.ext (Φ.symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext (Φ.apply_symm_apply q.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk (fun q => by
        rcases q.2 with ⟨p, hp, hpeq⟩
        change Φ.symm q.1 ∈ S
        rwa [← hpeq, Φ.symm_apply_apply]) }
  rw [isIsochronousPeriodicSurface_iff, isIsochronousPeriodicSurface_iff]
  constructor
  · rintro ⟨⟨hhomeo⟩, hclosed, hinv, hperS⟩
    refine ⟨⟨hhomeo.trans eS⟩, Φ.isClosed_image.mpr hclosed, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ s
      have hIv : maxInterval v p = univ := (isPeriodicOrbitWithPeriod_iff.mp (hperS p hp)).2.1
      have h1 := htr p (s / α) (hIv ▸ mem_univ _)
      rw [mul_div_cancel₀ _ hα_ne] at h1
      rw [← h1]
      exact mem_image_of_mem Φ (hinv p hp (s / α))
    · rintro _ ⟨p, hp, rfl⟩
      exact (hper p).mp (hperS p hp)
  · rintro ⟨⟨hhomeo⟩, hclosed, hinv, hperS⟩
    refine ⟨⟨hhomeo.trans eS.symm⟩, Φ.isClosed_image.mp hclosed, ?_, ?_⟩
    · intro p hp t
      have hIw : maxInterval w (Φ p) = univ :=
        (isPeriodicOrbitWithPeriod_iff.mp (hperS (Φ p) (mem_image_of_mem Φ hp))).2.1
      have hIv : t ∈ maxInterval v p := (hI p t).mpr (hIw ▸ mem_univ _)
      have hmem := hinv (Φ p) (mem_image_of_mem Φ hp) (α * t)
      rw [← htr p t hIv] at hmem
      rcases hmem with ⟨q, hq, hqeq⟩
      exact Φ.injective hqeq ▸ hq
    · intro p hp
      exact (hper p).mpr (hperS (Φ p) (mem_image_of_mem Φ hp))

/-! ### 3. Proposition 1.3 Part 2(c) and Full Proposition 1.3 -/

/-- The unique isochronous periodic surface `𝒮_μ` of `S.F` when `deg P₁ = deg P₂ = 1`,
`deg A₁ = 2`, and `μ < 0`. -/
def periodicSurface (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : S.mu < 0) : Set (Fin 3 → ℝ) :=
  (PhiToVmu S hd₁ hd₂ hA₁) ⁻¹'
    ((PhiVmuToVred (Real.sqrt (-S.mu)) (Real.sqrt_pos.mpr (neg_pos.mpr hμ))) ⁻¹' cylSurface cStar)

/-- The common minimal period `T(c*) / (-μ)^{1/4}` of all periodic orbits on `periodicSurface`. -/
def periodicSurfacePeriod (S : NilpotentVectorField) : ℝ :=
  periodFun cStar / Real.sqrt (Real.sqrt (-S.mu))

theorem periodicSurface_def (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : S.mu < 0) :
    periodicSurface S hd₁ hd₂ hA₁ hμ =
      (PhiToVmu S hd₁ hd₂ hA₁) ⁻¹'
        ((PhiVmuToVred (Real.sqrt (-S.mu)) (Real.sqrt_pos.mpr (neg_pos.mpr hμ))) ⁻¹'
          cylSurface cStar) := by
  unfold periodicSurface; rfl

theorem periodicSurfacePeriod_def (S : NilpotentVectorField) :
    periodicSurfacePeriod S = periodFun cStar / Real.sqrt (Real.sqrt (-S.mu)) := by
  unfold periodicSurfacePeriod; rfl

/-- Proposition 1.3, Part 2(c): when `deg P₁ = deg P₂ = 1`, `deg A₁ = 2`, and `μ < 0`,
`S.F` admits a unique isochronous periodic surface `𝒮_μ` (in fact, unique periodic surface),
with common minimal period `T(c*) / (-μ)^{1/4}`, and every trajectory in `ℝ³ \ 𝒮_μ` escapes to
infinity in both forward and backward time. -/
theorem prop_1_3_part2c (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : S.mu < 0) :
    (∃! Sμ : Set (Fin 3 → ℝ), IsPeriodicSurface S.F Sμ) ∧
    IsIsochronousPeriodicSurface S.F (periodicSurface S hd₁ hd₂ hA₁ hμ)
      (periodicSurfacePeriod S) ∧
    (∀ p ∉ periodicSurface S hd₁ hd₂ hA₁ hμ, EscapesToInfinityBoth S.F p) := by
  set β := Real.sqrt (-S.mu)
  have hβ : 0 < β := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hα : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hμ_eq : S.mu = -(β ^ 2) := by
    have hsq : β ^ 2 = -S.mu := Real.sq_sqrt (le_of_lt (neg_pos.mpr hμ))
    linarith
  set Φ₁ := PhiToVmu S hd₁ hd₂ hA₁
  set Φ₂ := PhiVmuToVred β hβ
  set Φ := Φ₁.trans Φ₂
  have hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (S.F (γ t)) t →
      HasDerivAt (fun s => Φ (γ s)) (Real.sqrt β • Vred (Φ (γ t))) t := fun γ t hγ => by
    have h1 := hasDerivAt_PhiToVmu_comp S hd₁ hd₂ hA₁ hγ
    rw [hμ_eq] at h1
    simpa only [Φ, Φ₁, Φ₂, Homeomorph.trans_apply] using hasDerivAt_PhiVmuToVred_comp hβ h1
  have hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (Vred (η t)) t →
      HasDerivAt (fun s => Φ.symm (η s)) ((Real.sqrt β)⁻¹ • S.F (Φ.symm (η t))) t := by
    intro η t hη
    have hfun : (fun x => Φ₁.symm (Φ₂.symm (η (Real.sqrt β * (x / Real.sqrt β))))) =
        fun x => Φ.symm (η x) := by
      funext x
      have hx : Real.sqrt β * (x / Real.sqrt β) = x := by field_simp [ne_of_gt hα]
      simp [Φ, hx]
    have h2' : HasDerivAt (fun s => Φ₂.symm (η (Real.sqrt β * s)))
        (Vmu S.mu (Φ₂.symm (η (Real.sqrt β * (t / Real.sqrt β))))) (t / Real.sqrt β) := by
      have h1' := hasDerivAt_PhiVmuToVred_symm_comp hβ (t := t) hη
      have ht_eq : Real.sqrt β * (t / Real.sqrt β) = t := by field_simp [ne_of_gt hα]
      have h1'' : HasDerivAt (fun s => Φ₂.symm (η s))
          ((Real.sqrt β)⁻¹ • Vmu (-(β ^ 2)) (Φ₂.symm (η (Real.sqrt β * (t / Real.sqrt β)))))
          (Real.sqrt β * (t / Real.sqrt β)) := by rwa [ht_eq]
      have hc := h1''.scomp (t / Real.sqrt β)
        ((hasDerivAt_id (t / Real.sqrt β)).const_mul (Real.sqrt β))
      have hsmul : Real.sqrt β • (Real.sqrt β)⁻¹ •
          Vmu (-(β ^ 2)) (Φ₂.symm (η (Real.sqrt β * (t / Real.sqrt β)))) =
          Vmu S.mu (Φ₂.symm (η (Real.sqrt β * (t / Real.sqrt β)))) := by
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hα), one_smul, ← hμ_eq]
      simpa [Function.comp_def, hsmul] using hc
    have h3' := hasDerivAt_PhiToVmu_symm_comp S hd₁ hd₂ hA₁ h2'
    have hcomp := h3'.scomp t ((hasDerivAt_id t).div_const (Real.sqrt β))
    have hdiv : Real.sqrt β * (t / Real.sqrt β) = t := by field_simp [ne_of_gt hα]
    simp only [Function.comp_def, id_eq] at hcomp
    change HasDerivAt (fun x => Φ₁.symm (Φ₂.symm (η (Real.sqrt β * (x / Real.sqrt β)))))
      ((1 / Real.sqrt β) • S.F (Φ₁.symm (Φ₂.symm (η (Real.sqrt β * (t / Real.sqrt β)))))) t at hcomp
    rw [hfun, hdiv] at hcomp
    simpa only [Φ, Homeomorph.symm_trans_apply, one_div] using hcomp
  obtain ⟨⟨_, _, hS₀_uniq⟩, hS₀_iso, hS₀_esc⟩ :=
    existsUnique_isIsochronousPeriodicSurface_Vred
  have himg_eq : Φ '' periodicSurface S hd₁ hd₂ hA₁ hμ = cylSurface cStar := by
    rw [periodicSurface_def]
    ext q
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hq
      refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
      change Φ (Φ.symm q) ∈ cylSurface cStar
      rwa [Φ.apply_symm_apply]
  have hiso : IsIsochronousPeriodicSurface S.F (periodicSurface S hd₁ hd₂ hA₁ hμ)
      (periodicSurfacePeriod S) := by
    rw [isIsochronousPeriodicSurface_iff_of_pos_timeScaled_diffeo contDiff_Vred Φ hα hΦ hΦinv,
      himg_eq, periodicSurfacePeriod_def, mul_div_cancel₀ _ (ne_of_gt hα)]
    exact hS₀_iso
  have hper : IsPeriodicSurface S.F (periodicSurface S hd₁ hd₂ hA₁ hμ) := by
    rw [isIsochronousPeriodicSurface_iff] at hiso
    rw [isPeriodicSurface_iff]
    exact ⟨hiso.1, hiso.2.1, hiso.2.2.1, fun p hp => ⟨periodicSurfacePeriod S, hiso.2.2.2 p hp⟩⟩
  refine ⟨⟨periodicSurface S hd₁ hd₂ hA₁ hμ, hper, fun T hT => ?_⟩, hiso, fun p hp => ?_⟩
  · have hT_img : IsPeriodicSurface Vred (Φ '' T) :=
      (isPeriodicSurface_iff_of_pos_timeScaled_diffeo contDiff_Vred Φ hα hΦ hΦinv T).mp hT
    have heq_img : Φ '' T = cylSurface cStar := by
      have h1 := hS₀_uniq (Φ '' T) hT_img
      have h2 := hS₀_uniq (cylSurface cStar) (by
        rw [← himg_eq]
        exact (isPeriodicSurface_iff_of_pos_timeScaled_diffeo contDiff_Vred Φ hα hΦ hΦinv _).mp
          hper)
      exact h1.trans h2.symm
    ext p
    rw [periodicSurface_def]
    change p ∈ T ↔ Φ p ∈ cylSurface cStar
    rw [← heq_img]
    exact ⟨fun hpT => mem_image_of_mem Φ hpT, fun ⟨q, hqT, hqeq⟩ => Φ.injective hqeq ▸ hqT⟩
  · rw [escapesToInfinityBoth_iff_of_pos_timeScaled_diffeo contDiff_Vred Φ hα hΦ hΦinv]
    apply hS₀_esc
    intro hmem
    exact hp hmem

/-- **Proposition 1.3** (`resultados-caso-d1=d2=1`, `arxiv.tex:237-252`):
Complete global classification of the continuous dynamics of system (5) when
`deg P₁ = deg P₂ = 1`:
1. If `deg A₁ ≤ 1`, every nontrivial trajectory escapes to infinity in forward and backward time.
2. If `deg A₁ = 2` and `μ = A₃ a₁₂ p_{d₂} p_{d₁}²`:
   - (a) if `μ > 0`, every trajectory escapes to infinity in forward and backward time;
   - (b) if `μ = 0`, there is a unique closed flow-invariant cuspidal surface `𝒮₀` separating
     bounded-in-one-direction trajectories from trajectories escaping in both directions, and
     every trajectory in `ℝ³ \ 𝒮₀` escapes to infinity in forward and backward time;
   - (c) if `μ < 0`, there is a unique isochronous periodic surface `𝒮_μ` (in fact unique
     periodic surface) and every trajectory in `ℝ³ \ 𝒮_μ` escapes to infinity in forward and
     backward time. -/
theorem proposition_1_3 (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) :
    (S.A₁.natDegree ≤ 1 → ∀ p : Fin 3 → ℝ, S.F p ≠ 0 → EscapesToInfinityBoth S.F p) ∧
    (∀ hA₁ : S.A₁.natDegree = 2,
      (0 < S.mu → ∀ p : Fin 3 → ℝ, EscapesToInfinityBoth S.F p) ∧
      (S.mu = 0 →
        (∃! S₀ : Set (Fin 3 → ℝ),
          IsClosed S₀ ∧
          (∀ p ∈ S₀, ∀ t ∈ maxInterval S.F p, maxTrajectory S.F p t ∈ S₀) ∧
          (∀ p ∈ S₀, ¬ EscapesToInfinityBoth S.F p) ∧
          (∀ p ∉ S₀, EscapesToInfinityBoth S.F p)) ∧
        (∀ p ∉ cuspidalSurface S hd₁ hd₂ hA₁, EscapesToInfinityBoth S.F p)) ∧
      (S.mu < 0 →
        (∃! Sμ : Set (Fin 3 → ℝ), IsPeriodicSurface S.F Sμ) ∧
        (∃ Sμ : Set (Fin 3 → ℝ), ∃ T > 0,
          IsIsochronousPeriodicSurface S.F Sμ T ∧
          ∀ p ∉ Sμ, EscapesToInfinityBoth S.F p))) := by
  refine ⟨fun hA₁ p hp => prop_1_3_part1 S hd₁ hd₂ hA₁ p hp, fun hA₁ => ?_⟩
  refine ⟨fun hμ p => prop_1_3_part2a S hd₁ hd₂ hA₁ hμ p,
    fun hμ => ⟨(prop_1_3_part2b S hd₁ hd₂ hA₁ hμ).1, (prop_1_3_part2b S hd₁ hd₂ hA₁ hμ).2.1⟩,
    fun hμ => ?_⟩
  obtain ⟨huniq, hiso, hesc⟩ := prop_1_3_part2c S hd₁ hd₂ hA₁ hμ
  have hTpos : 0 < periodicSurfacePeriod S := by
    rw [periodicSurfacePeriod_def]
    exact div_pos (periodFun_pos cStar_mem) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hμ)))
  exact ⟨huniq, periodicSurface S hd₁ hd₂ hA₁ hμ, periodicSurfacePeriod S, hTpos, hiso, hesc⟩

/-! ### 4. Non-Vacuity Witnesses -/

/-- Concrete linear-`A₁` nilpotent vector field with `P₁(s) = s`, `P₂(s) = s`, `A₁(x) = x`,
`A₂(x) = 0`, `A₃ = 1`. -/
def witnessLinearA1 : NilpotentVectorField where
  P₁ := X
  P₂ := X
  hP₁ := by simp
  hP₂ := by simp
  a₁₀ := 0
  a₁₁ := 1
  a₁₂ := 0
  a₂₀ := 0
  a₂₁ := 0
  A₃ := 1
  hd₂ := by simp

/-- Concrete quadratic-`A₁` nilpotent vector field with `P₁(s) = s`, `P₂(s) = s`, `A₁(x) = x²`,
`A₂(x) = 0`, and configurable `A₃ = μ` (so `S.mu = μ`). -/
def witnessQuadraticA1 (μ : ℝ) : NilpotentVectorField where
  P₁ := X
  P₂ := X
  hP₁ := by simp
  hP₂ := by simp
  a₁₀ := 0
  a₁₁ := 0
  a₁₂ := 1
  a₂₀ := 0
  a₂₁ := 0
  A₃ := μ
  hd₂ := by simp

/-- Non-vacuity witness for Proposition 1.3 Part 1 (and Theorem 1(1) / Theorem 2). -/
theorem nonvacuity_prop_1_3_part1 :
    ∃ S : NilpotentVectorField,
      S.P₁.natDegree = 1 ∧ S.P₂.natDegree = 1 ∧ S.A₁.natDegree = 1 := by
  refine ⟨witnessLinearA1, by simp [witnessLinearA1], by simp [witnessLinearA1], ?_⟩
  have hA : witnessLinearA1.A₁ = (X : Polynomial ℝ) := by
    rw [witnessLinearA1.A₁_def]; simp [witnessLinearA1]
  rw [hA]; simp

/-- Non-vacuity witnesses for Proposition 1.3 Parts 2(a), 2(b), and 2(c) (and Theorem 1(2)). -/
theorem nonvacuity_prop_1_3_part2 :
    (∃ S : NilpotentVectorField,
      S.P₁.natDegree = 1 ∧ S.P₂.natDegree = 1 ∧ S.A₁.natDegree = 2 ∧ 0 < S.mu) ∧
    (∃ S : NilpotentVectorField,
      S.P₁.natDegree = 1 ∧ S.P₂.natDegree = 1 ∧ S.A₁.natDegree = 2 ∧ S.mu = 0) ∧
    (∃ S : NilpotentVectorField,
      S.P₁.natDegree = 1 ∧ S.P₂.natDegree = 1 ∧ S.A₁.natDegree = 2 ∧ S.mu < 0) := by
  have hdeg : ∀ μ : ℝ, (witnessQuadraticA1 μ).P₁.natDegree = 1 ∧
      (witnessQuadraticA1 μ).P₂.natDegree = 1 ∧
      (witnessQuadraticA1 μ).A₁.natDegree = 2 ∧
      (witnessQuadraticA1 μ).mu = μ := fun μ => by
    refine ⟨by simp [witnessQuadraticA1], by simp [witnessQuadraticA1],
      (witnessQuadraticA1 μ).natDegree_A₁_eq_two_iff.mpr (by simp [witnessQuadraticA1]), ?_⟩
    rw [(witnessQuadraticA1 μ).mu_eq, (witnessQuadraticA1 μ).p₁_eq, (witnessQuadraticA1 μ).p₂_eq]
    simp [witnessQuadraticA1]
  refine ⟨⟨witnessQuadraticA1 1, ?_⟩, ⟨witnessQuadraticA1 0, ?_⟩, ⟨witnessQuadraticA1 (-1), ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hdeg 1; exact ⟨h1, h2, h3, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hdeg 0; exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hdeg (-1); exact ⟨h1, h2, h3, by linarith⟩

end

end

end Papers.arxiv_2209_06986
