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
public import Papers.arxiv_2203_16808.SecondOrderAveraging

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Periodic Linear Boundary Value Problems and Reduced Vector Field Regularity (`arXiv:2203.16808v1`)

Existence, uniqueness, differentiability, and `C^{k,0}` spatial-parametric regularity for the linear
non-homogeneous `T`-periodic boundary value problems
`∂_τ φ_i(x, τ) = A φ_i(x, τ) + b_i(x, τ)`, `φ_i(x, τ) = φ_i(x, τ + T)` (`i ∈ {1, 2}`) in
Appendix B (`\thlabel{lem:B}`) of Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging
with Application to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`,
`3d_source_seeking.tex`), together with the resulting regularity,
periodicity, and zero-mean properties of `reducedTildeF1` and `reducedTildeF2`.

## Main declarations

* `Papers.arxiv_2203_16808.isUnit_periodicBVPMatrix`,
  `Papers.arxiv_2203_16808.periodicBVPMatrix_mul_inverse`,
  `Papers.arxiv_2203_16808.inverse_mul_periodicBVPMatrix`.
* `Papers.arxiv_2203_16808.periodicBVPSol_periodic`,
  `Papers.arxiv_2203_16808.hasDerivAt_periodicBVPSol`,
  `Papers.arxiv_2203_16808.eq_periodicBVPSol_of_periodic_hasDerivAt`,
  `Papers.arxiv_2203_16808.ContDiffParam.periodicBVPSol`.
* `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedPhi1`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.reducedPhi1_periodic`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.hasDerivAt_reducedPhi1`.
* `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedPhi2`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.reducedPhi2_periodic`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.hasDerivAt_reducedPhi2`.
* `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedTildeF1`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedTildeF2`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.reducedTildeF1_periodic`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.reducedTildeF2_periodic`,
  `Papers.arxiv_2203_16808.IsRegularSingPert.reducedTildeF1_integral_zero`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`):
  - , , `\thlabel{lem:B}`:
    `Papers.arxiv_2203_16808.isUnit_periodicBVPMatrix`,
    `Papers.arxiv_2203_16808.periodicBVPSol_periodic`,
    `Papers.arxiv_2203_16808.hasDerivAt_periodicBVPSol`,
    `Papers.arxiv_2203_16808.eq_periodicBVPSol_of_periodic_hasDerivAt`,
    `Papers.arxiv_2203_16808.ContDiffParam.periodicBVPSol`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedPhi1`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.hasDerivAt_reducedPhi1`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedPhi2`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.hasDerivAt_reducedPhi2`.
  - –:
    `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedTildeF1`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.contDiffParam_reducedTildeF2`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.reducedTildeF1_periodic`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.reducedTildeF2_periodic`,
    `Papers.arxiv_2203_16808.IsRegularSingPert.reducedTildeF1_integral_zero`.

## Formalization Notes

1. In `\thlabel{lem:B}` (`arXiv:2203.16808v1`, line 408), the domain of `\bm{\varphi}_i` is printed
   as `\mathcal{C}^{3-i}(\mathbb{R}^n; \mathbb{R}^m)` omitting the time variable
   `\tau \in \mathbb{R}` even though `\bm{\varphi}_i(\mathbf{x}, \tau)` is a function of both
   `\mathbf{x}` and `\tau` (`C^{3-i,0}` in `(x, τ)` and `C^1` in `τ`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology

namespace Papers.arxiv_2203_16808

open ODE

/-! ### 1. Invertibility of the Periodic Monodromy Defect `Id - exp(T • A)` -/

section MonodromyInvertibility

universe u
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma exp_smul_pow [CompleteSpace F] (A : F →L[ℝ] F) (T : ℝ) (n : ℕ) :
    (NormedSpace.exp (T • A)) ^ n = NormedSpace.exp (((n : ℝ) * T) • A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext v
    rw [pow_succ, mul_apply_eq_comp, ih, ← ContinuousLinearMap.exp_add_smul_apply]
    congr 2; push_cast; rw [add_mul, one_mul, add_smul]

private lemma commute_exp_smul_self [CompleteSpace F] (A : F →L[ℝ] F) (s : ℝ) :
    Commute A (NormedSpace.exp (s • A)) := by
  ext v
  change A (NormedSpace.exp (s • A) v) = NormedSpace.exp (s • A) (A v)
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) v)
      (A (NormedSpace.exp (s • A) v)) s := by
    simpa only [mul_apply_eq_comp, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s v)
  have hd' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) v)
      (NormedSpace.exp (s • A) (A v)) s := by
    simpa only [mul_apply_eq_comp, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const A s).clm_apply (hasDerivAt_const s v)
  exact hd.unique hd'

private lemma geom_sum_mul_one_sub {R : Type*} [Ring R] (B : R) (n : ℕ) :
    (∑ k ∈ Finset.range n, B ^ k) * (1 - B) = 1 - B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (B : R) (n : ℕ) :
    (1 - B) * (∑ k ∈ Finset.range n, B ^ k) = 1 - B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

/-- For a Hurwitz-stable operator `A` on a finite-dimensional real normed space `F` and `0 < T`,
the periodic monodromy defect operator `periodicBVPMatrix A T = Id - exp(T • A)` is a unit. -/
theorem isUnit_periodicBVPMatrix [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) :
    IsUnit (periodicBVPMatrix A T) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_exp_decay
  let B : F →L[ℝ] F := NormedSpace.exp (T • A)
  have ht : Tendsto (fun n : ℕ ↦ K * Real.exp (-α * ((n : ℝ) * T))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ (-α * T) * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith)
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-α * ((n : ℝ) * T))) atTop (𝓝 0) := by
      have hcomp := Real.tendsto_exp_atBot.comp hlin
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_def]; congr 1; ring
    simpa only [mul_zero] using hexp.const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 1 zero_lt_one)
  have hBN : ‖B ^ N‖ < 1 := by
    rw [show B ^ N = NormedSpace.exp (((N : ℝ) * T) • A) from exp_smul_pow A T N]
    exact (hdecay ((N : ℝ) * T) (by positivity)).trans_lt (hN N le_rfl)
  let u : (F →L[ℝ] F)ˣ := Units.oneSub (B ^ N) hBN
  let S : F →L[ℝ] F := ∑ k ∈ Finset.range N, B ^ k
  have hu_eq : (u : F →L[ℝ] F) = 1 - B ^ N := rfl
  have h1B : (1 : F →L[ℝ] F) - B = periodicBVPMatrix A T := rfl
  have hcomm : Commute (u : F →L[ℝ] F) (1 - B) := by
    rw [hu_eq, ← one_sub_mul_geom_sum]
    have h1B_B : Commute (1 - B) B := (Commute.one_left B).sub_left (Commute.refl B)
    have hsum_comm : Commute (1 - B) S :=
      Commute.sum_right _ _ _ fun k _ ↦ h1B_B.pow_right k
    exact ((Commute.refl (1 - B)).mul_right hsum_comm).symm
  have hcomm_inv : Commute (↑u⁻¹ : F →L[ℝ] F) (1 - B) := hcomm.units_inv_left
  refine ⟨⟨periodicBVPMatrix A T, S * (u⁻¹ : (F →L[ℝ] F)ˣ), ?_, ?_⟩, rfl⟩
  · rw [← h1B, ← mul_assoc, one_sub_mul_geom_sum, ← hu_eq, Units.mul_inv]
  · rw [← h1B, mul_assoc S, hcomm_inv.eq, ← mul_assoc, geom_sum_mul_one_sub, ← hu_eq, Units.mul_inv]

private lemma inverse_periodicBVPMatrix_eq_unit_inv [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) :
    ∃ u : (F →L[ℝ] F)ˣ,
      (u : F →L[ℝ] F) = periodicBVPMatrix A T ∧
        (periodicBVPMatrix A T).inverse = (u⁻¹ : (F →L[ℝ] F)ˣ) := by
  obtain ⟨u, hu⟩ := isUnit_periodicBVPMatrix hA hT
  refine ⟨u, hu, ContinuousLinearMap.inverse_eq ?_ ?_⟩
  · change periodicBVPMatrix A T * (u⁻¹ : (F →L[ℝ] F)ˣ) = 1
    rw [← hu]; exact u.mul_inv
  · change (u⁻¹ : (F →L[ℝ] F)ˣ) * periodicBVPMatrix A T = 1
    rw [← hu]; exact u.inv_mul

/-- Right-inverse identity for `periodicBVPMatrix A T` when `A` is Hurwitz stable and `0 < T`. -/
theorem periodicBVPMatrix_mul_inverse [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) :
    periodicBVPMatrix A T * (periodicBVPMatrix A T).inverse = ContinuousLinearMap.id ℝ F := by
  obtain ⟨u, hu, hinv⟩ := inverse_periodicBVPMatrix_eq_unit_inv hA hT
  rw [hinv, ← hu]; exact u.mul_inv

/-- Left-inverse identity for `periodicBVPMatrix A T` when `A` is Hurwitz stable and `0 < T`. -/
theorem inverse_mul_periodicBVPMatrix [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) :
    (periodicBVPMatrix A T).inverse * periodicBVPMatrix A T = ContinuousLinearMap.id ℝ F := by
  obtain ⟨u, hu, hinv⟩ := inverse_periodicBVPMatrix_eq_unit_inv hA hT
  rw [hinv, ← hu]; exact u.inv_mul

/-- Commutation of `(periodicBVPMatrix A T).inverse` with `A`. -/
theorem commute_inverse_periodicBVPMatrix [FiniteDimensional ℝ F] {A : F →L[ℝ] F}
    (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) :
    Commute A (periodicBVPMatrix A T).inverse := by
  obtain ⟨u, hu, hinv⟩ := inverse_periodicBVPMatrix_eq_unit_inv hA hT
  rw [hinv]
  refine Commute.units_inv_right ?_
  rw [hu, periodicBVPMatrix_def]
  exact (Commute.one_right A).sub_right (commute_exp_smul_self A T)

end MonodromyInvertibility

/-! ### 2. Periodic Linear ODE Boundary Value Problem (`\thlabel{lem:B}`) -/

section PeriodicLinearBVP

universe u
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `b x` is `T`-periodic in `τ`, then `periodicBVPSol A T b x` is `T`-periodic in `τ`. -/
theorem periodicBVPSol_periodic {E : Type u} (A : F →L[ℝ] F) (T : ℝ) {b : E → ℝ → F}
    (hb_per : ∀ x τ, b x (τ + T) = b x τ) (x : E) (τ : ℝ) :
    periodicBVPSol A T b x (τ + T) = periodicBVPSol A T b x τ := by
  simp only [periodicBVPSol_def]
  have hint : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (b x (s + (τ + T)))) =
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (b x (s + τ)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show s + (τ + T) = (s + τ) + T by ring, hb_per]
  rw [hint]

/-- `periodicBVPSol A T b x` differentiates in `τ` to `A (periodicBVPSol A T b x τ) + b x τ`. -/
theorem hasDerivAt_periodicBVPSol [FiniteDimensional ℝ F] {E : Type u} {A : F →L[ℝ] F}
    (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) {b : E → ℝ → F}
    (hb_cont : ∀ x, Continuous (b x)) (hb_per : ∀ x τ, b x (τ + T) = b x τ) (x : E) (τ : ℝ) :
    HasDerivAt (periodicBVPSol A T b x) (A (periodicBVPSol A T b x τ) + b x τ) τ := by
  let invM : F →L[ℝ] F := (periodicBVPMatrix A T).inverse
  let g : ℝ → F := fun u ↦ NormedSpace.exp ((-u) • A) (b x u)
  have hg_cont : Continuous g :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply (hb_cont x)
  let I_fun : ℝ → F := fun r ↦ ∫ u in r..(T + r), g u
  have hI_deriv (r : ℝ) : HasDerivAt I_fun (g (T + r) - g r) r := by
    have h1 := ((hg_cont.integral_hasStrictDerivAt 0 (T + r)).hasDerivAt).scomp r
      ((hasDerivAt_id' r).const_add T)
    have h2 := (hg_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
    have hsub := h1.sub h2
    have heq : ((fun u ↦ ∫ s in (0 : ℝ)..u, g s) ∘ HAdd.hAdd T) -
        (fun u ↦ ∫ s in (0 : ℝ)..u, g s) = I_fun := by
      ext t
      change (∫ s in (0 : ℝ)..(T + t), g s) - (∫ s in (0 : ℝ)..t, g s) = ∫ u in t..(T + t), g u
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 t) (hg_cont.intervalIntegrable t (T + t)),
        add_sub_cancel_left]
    rw [heq] at hsub
    simpa only [one_smul] using hsub
  let E_fun : ℝ → (F →L[ℝ] F) := fun r ↦ NormedSpace.exp ((T + r) • A)
  have hE_deriv (r : ℝ) : HasDerivAt E_fun (A * NormedSpace.exp ((T + r) • A)) r := by
    have hd := (hasDerivAt_exp_smul_const' A (T + r)).scomp r ((hasDerivAt_id' r).const_add T)
    simpa only [Function.comp_def, one_smul] using hd
  have hraw_eq : periodicBVPSol A T b x = fun r ↦ invM (E_fun r (I_fun r)) := by
    ext r
    simp only [periodicBVPSol_def, invM, E_fun, I_fun, g]
    congr 1
    have hshift : (∫ u in r..(T + r), NormedSpace.exp ((T - (u - r)) • A) (b x u)) =
        ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (b x (s + r)) := by
      simpa only [zero_add, add_sub_cancel_right] using
        (intervalIntegral.integral_comp_add_right
          (fun u ↦ NormedSpace.exp ((T - (u - r)) • A) (b x u)) r (a := (0 : ℝ)) (b := T)).symm
    rw [← hshift]
    have hcongr : (∫ u in r..(T + r), NormedSpace.exp ((T - (u - r)) • A) (b x u)) =
        ∫ u in r..(T + r), NormedSpace.exp ((T + r) • A) (NormedSpace.exp ((-u) • A) (b x u)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show T - (u - r) = (T + r) + (-u) by ring,
        ContinuousLinearMap.exp_add_smul_apply]
    rw [hcongr, (NormedSpace.exp ((T + r) • A)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable r (T + r))]
  have hprod := (hE_deriv τ).clm_apply (hI_deriv τ)
  have hfull := invM.hasFDerivAt.comp_hasDerivAt τ hprod
  rw [hraw_eq]
  refine hfull.congr_deriv ?_
  have hcomm_inv : invM (A (E_fun τ (I_fun τ))) = A (invM (E_fun τ (I_fun τ))) := by
    have hc := (commute_inverse_periodicBVPMatrix hA hT).eq
    change (invM * A) (E_fun τ (I_fun τ)) = (A * invM) (E_fun τ (I_fun τ))
    rw [hc]
  have hE_gT : E_fun τ (g (T + τ)) = b x τ := by
    dsimp [E_fun, g]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self, add_comm T τ, hb_per]
  have hE_g0 : E_fun τ (g τ) = NormedSpace.exp (T • A) (b x τ) := by
    dsimp [E_fun, g]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel_right]
  have hinv_cancel : invM (periodicBVPMatrix A T (b x τ)) = b x τ := by
    change (invM * periodicBVPMatrix A T) (b x τ) = b x τ
    rw [inverse_mul_periodicBVPMatrix hA hT, ContinuousLinearMap.id_apply]
  change invM ((A * E_fun τ) (I_fun τ) + E_fun τ (g (T + τ) - g τ)) =
    A (invM (E_fun τ (I_fun τ))) + b x τ
  have hAE : (A * E_fun τ) (I_fun τ) = A (E_fun τ (I_fun τ)) := rfl
  rw [hAE, map_sub, hE_gT, hE_g0, map_add, hcomm_inv,
    show b x τ - NormedSpace.exp (T • A) (b x τ) = periodicBVPMatrix A T (b x τ) from rfl,
    hinv_cancel]

/-- Uniqueness of `T`-periodic solutions to `φ' = A φ + b x τ` when `A` is Hurwitz stable and
`0 < T`. -/
theorem eq_periodicBVPSol_of_periodic_hasDerivAt [FiniteDimensional ℝ F] {E : Type u}
    {A : F →L[ℝ] F} (hA : A.IsHurwitzStable) {T : ℝ} (hT : 0 < T) {b : E → ℝ → F}
    (hb_cont : ∀ x, Continuous (b x)) (hb_per : ∀ x τ, b x (τ + T) = b x τ) (x : E)
    {φ : ℝ → F} (hφ_per : ∀ τ, φ (τ + T) = φ τ)
    (hφ_deriv : ∀ τ, HasDerivAt φ (A (φ τ) + b x τ) τ) :
    φ = periodicBVPSol A T b x := by
  let ψ : ℝ → F := fun τ ↦ φ τ - periodicBVPSol A T b x τ
  have hψ_hom : IsLinearSol A 0 ψ := isLinearSol_iff.mpr fun τ ↦
    ((hφ_deriv τ).sub (hasDerivAt_periodicBVPSol hA hT hb_cont hb_per x τ)).congr_deriv
      (by
        change A (φ τ) + b x τ - (A (periodicBVPSol A T b x τ) + b x τ) = A (ψ τ) + 0
        dsimp [ψ]; rw [map_sub]; abel)
  have hψ_T : ψ T = NormedSpace.exp (T • A) (ψ 0) := by
    simpa only [sub_zero] using eq_exp_smul_of_isLinearSol_zero hψ_hom T 0
  have hψ_per0 : ψ T = ψ 0 := by
    dsimp [ψ]
    have h1 : φ T = φ 0 := by simpa only [zero_add] using hφ_per 0
    have h2 : periodicBVPSol A T b x T = periodicBVPSol A T b x 0 := by
      simpa only [zero_add] using periodicBVPSol_periodic A T hb_per x 0
    rw [h1, h2]
  have hM0 : periodicBVPMatrix A T (ψ 0) = 0 := by
    change ψ 0 - NormedSpace.exp (T • A) (ψ 0) = 0
    rw [← hψ_T, hψ_per0, sub_self]
  have hψ0 : ψ 0 = 0 := by
    have h1 : (periodicBVPMatrix A T).inverse (periodicBVPMatrix A T (ψ 0)) =
        (periodicBVPMatrix A T).inverse 0 := congrArg (periodicBVPMatrix A T).inverse hM0
    have h2 : (periodicBVPMatrix A T).inverse (periodicBVPMatrix A T (ψ 0)) =
        ((periodicBVPMatrix A T).inverse * periodicBVPMatrix A T) (ψ 0) := rfl
    rw [h2, inverse_mul_periodicBVPMatrix hA hT, ContinuousLinearMap.id_apply, map_zero] at h1
    exact h1
  ext τ
  have hψτ : ψ τ = 0 := by
    rw [eq_exp_smul_of_isLinearSol_zero hψ_hom τ 0, hψ0, map_zero]
  exact sub_eq_zero.mp hψτ

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffParam_clm_time_apply {G H₁ : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    {L : ℝ → (G →L[ℝ] H₁)} (hL : Continuous L) {k : ℕ} {v : E → ℝ → G}
    (hv : ContDiffParam k v) : ContDiffParam k (fun x s ↦ L s (v x s)) := by
  refine ⟨fun s ↦ (L s).contDiff.comp (hv.contDiff s), fun j hj ↦ ?_⟩
  have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ L q.2 (v x q.2)) q.1) =
      fun q : E × ℝ ↦
        (L q.2).compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun x ↦ v x q.2) q.1) := by
    ext q m
    change (iteratedFDeriv ℝ j ((L q.2) ∘ fun x ↦ v x q.2) q.1) m = _
    rw [(L q.2).iteratedFDeriv_comp_left ((hv.contDiff q.2).contDiffAt) (by exact_mod_cast hj)]
  rw [hfun]
  have heval : Continuous (fun p : (G →L[ℝ] H₁) × ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) G ↦
      p.1.compContinuousMultilinearMap p.2) :=
    (ContinuousLinearMap.compContinuousMultilinearMapL (𝕜 := ℝ)
      (fun _ : Fin j ↦ E) G H₁).isBoundedBilinearMap.continuous
  exact heval.comp ((hL.comp continuous_snd).prodMk (hv.continuous_iteratedFDeriv hj))

private lemma hasFDerivAt_intervalIntegral_const_bound {k : ℕ}
    {g : E → ℝ → F} (hg : ContDiffParam (k + 1) g) (x₀ : E) (T : ℝ) :
    HasFDerivAt (fun x ↦ ∫ s in (0 : ℝ)..T, g x s)
      (∫ s in (0 : ℝ)..T, fderiv ℝ (fun y ↦ g y s) x₀) x₀ :=
  intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv Filter.univ_mem
    hg.continuous.continuousOn
    (fun s _ ↦ ((hg.contDiff s).differentiable (by simp)).differentiableOn)
    (hg.continuous_fderiv (Nat.succ_pos k)).continuousOn

private lemma continuous_intervalIntegral_const_bound [CompleteSpace F]
    {g : (E × ℝ) → ℝ → F} (hg : Continuous (fun p : (E × ℝ) × ℝ ↦ g p.1 p.2)) (T : ℝ) :
    Continuous (fun q : E × ℝ ↦ ∫ s in (0 : ℝ)..T, g q s) := by
  have h1 : ContDiffParam 0 g := ⟨fun s ↦ by
    rw [Nat.cast_zero, contDiff_zero]
    exact hg.comp (continuous_id.prodMk continuous_const), fun j hj ↦ by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      have hfun : (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ 0 (fun q ↦ g q p.2) p.1) =
          (continuousMultilinearCurryFin0 ℝ (E × ℝ) F).symm ∘
            (fun p : (E × ℝ) × ℝ ↦ g p.1 p.2) := by ext p; simp
      rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ (E × ℝ) F).symm.continuous.comp hg⟩
  exact h1.intervalIntegral_zero.continuous.comp (continuous_id.prodMk continuous_const)

private lemma contDiffParam_paramIntegral_const {k : ℕ} :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {g : (E × ℝ) → ℝ → G},
      (∀ τ : ℝ, ContDiffParam k (fun x s ↦ g (x, τ) s)) →
      (∀ j : ℕ, j ≤ k →
        Continuous (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ g (x, p.1.2) p.2) p.1.1)) →
      ∀ T : ℝ, ContDiffParam k (fun x τ ↦ ∫ s in (0 : ℝ)..T, g (x, τ) s) := by
  induction k with
  | zero =>
    intro G _ _ _ g hg_slice hg_joint T
    refine ⟨fun τ ↦ ((hg_slice τ).intervalIntegral_zero.contDiff T), fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have h0 : Continuous (fun p : (E × ℝ) × ℝ ↦ g p.1 p.2) := by
      have hfun : (fun p : (E × ℝ) × ℝ ↦ g p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ E G) ∘
            (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ 0 (fun x ↦ g (x, p.1.2) p.2) p.1.1) := by
        ext p; simp
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ E G).continuous.comp (hg_joint 0 le_rfl)
    have hfun : (fun q : E × ℝ ↦
        iteratedFDeriv ℝ 0 (fun x ↦ ∫ s in (0 : ℝ)..T, g (x, q.2) s) q.1) =
        (continuousMultilinearCurryFin0 ℝ E G).symm ∘
          (fun q : E × ℝ ↦ ∫ s in (0 : ℝ)..T, g q s) := by ext q; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp
      (continuous_intervalIntegral_const_bound h0 T)
  | succ k ih =>
    intro G _ _ _ g hg_slice hg_joint T
    let g' : (E × ℝ) → ℝ → (E →L[ℝ] G) := fun q s ↦ fderiv ℝ (fun y ↦ g (y, q.2) s) q.1
    have hg'_slice (τ : ℝ) : ContDiffParam k (fun x s ↦ g' (x, τ) s) :=
      (hg_slice τ).fderiv_right
    have hg'_joint : ∀ j : ℕ, j ≤ k →
        Continuous
          (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ g' (x, p.1.2) p.2) p.1.1) := by
      intro j hj
      let cur := (continuousMultilinearCurryRightEquiv' ℝ j E G).toContinuousLinearEquiv
      have hfun : (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ g' (x, p.1.2) p.2) p.1.1) =
          cur ∘ (fun p : (E × ℝ) × ℝ ↦
            iteratedFDeriv ℝ (j + 1) (fun x ↦ g (x, p.1.2) p.2) p.1.1) := by
        ext p v w
        simp [g', cur, iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact cur.continuous.comp (hg_joint (j + 1) (Nat.succ_le_succ hj))
    have hrec := ih hg'_slice hg'_joint T
    refine ⟨fun τ ↦ ((hg_slice τ).intervalIntegral_zero.contDiff T), fun j hj ↦ ?_⟩
    rcases j with _ | j
    · have h0 : Continuous (fun p : (E × ℝ) × ℝ ↦ g p.1 p.2) := by
        have hfun : (fun p : (E × ℝ) × ℝ ↦ g p.1 p.2) =
            (continuousMultilinearCurryFin0 ℝ E G) ∘
              (fun p : (E × ℝ) × ℝ ↦
                iteratedFDeriv ℝ 0 (fun x ↦ g (x, p.1.2) p.2) p.1.1) := by ext p; simp
        rw [hfun]
        exact (continuousMultilinearCurryFin0 ℝ E G).continuous.comp
          (hg_joint 0 (Nat.zero_le (k + 1)))
      have hfun : (fun q : E × ℝ ↦
          iteratedFDeriv ℝ 0 (fun x ↦ ∫ s in (0 : ℝ)..T, g (x, q.2) s) q.1) =
          (continuousMultilinearCurryFin0 ℝ E G).symm ∘
            (fun q : E × ℝ ↦ ∫ s in (0 : ℝ)..T, g q s) := by ext q; simp
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp
        (continuous_intervalIntegral_const_bound h0 T)
    · let cur := (continuousMultilinearCurryRightEquiv' ℝ j E G).symm
      have hfun : (fun q : E × ℝ ↦
          iteratedFDeriv ℝ (j + 1) (fun x ↦ ∫ s in (0 : ℝ)..T, g (x, q.2) s) q.1) =
          cur ∘ (fun q : E × ℝ ↦
            iteratedFDeriv ℝ j (fun x ↦ ∫ s in (0 : ℝ)..T, g' (x, q.2) s) q.1) := by
        ext q v
        have hfn : (fun x ↦ fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..T, g (y, q.2) s) x) =
            fun x ↦ ∫ s in (0 : ℝ)..T, g' (x, q.2) s :=
          funext fun x ↦ (hasFDerivAt_intervalIntegral_const_bound (hg_slice q.2) x T).fderiv
        rw [iteratedFDeriv_succ_eq_comp_right, hfn]
        simp [cur]
      rw [hfun]
      exact cur.continuous.comp (hrec.continuous_iteratedFDeriv (Nat.succ_le_succ_iff.mp hj))

/-- `ContDiffParam k` spatial-parametric regularity is preserved by `periodicBVPSol A T`. -/
theorem ContDiffParam.periodicBVPSol [CompleteSpace F] (A : F →L[ℝ] F) (T : ℝ) {k : ℕ}
    {b : E → ℝ → F} (hb : ContDiffParam k b) : ContDiffParam k (periodicBVPSol A T b) := by
  let L : ℝ → (F →L[ℝ] F) := fun s ↦ NormedSpace.exp ((T - s) • A)
  have hL : Continuous L :=
    (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
  let g : (E × ℝ) → ℝ → F := fun q s ↦ L s (b q.1 (s + q.2))
  have hg_slice (τ : ℝ) : ContDiffParam k (fun x s ↦ g (x, τ) s) :=
    contDiffParam_clm_time_apply hL (hb.add_time τ)
  have hg_joint : ∀ j : ℕ, j ≤ k →
      Continuous (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ g (x, p.1.2) p.2) p.1.1) := by
    intro j hj
    have hfun : (fun p : (E × ℝ) × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ g (x, p.1.2) p.2) p.1.1) =
        fun p : (E × ℝ) × ℝ ↦
          (L p.2).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun x ↦ b x (p.2 + p.1.2)) p.1.1) := by
      ext p m
      change (iteratedFDeriv ℝ j ((L p.2) ∘ fun x ↦ b x (p.2 + p.1.2)) p.1.1) m = _
      rw [(L p.2).iteratedFDeriv_comp_left (((hb.add_time p.1.2).contDiff p.2).contDiffAt)
        (by exact_mod_cast hj)]
    rw [hfun]
    have heval : Continuous (fun r : (F →L[ℝ] F) ×
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F ↦
        r.1.compContinuousMultilinearMap r.2) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL (𝕜 := ℝ)
        (fun _ : Fin j ↦ E) F F).isBoundedBilinearMap.continuous
    have harg : Continuous (fun p : (E × ℝ) × ℝ ↦ (p.1.1, p.2 + p.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_snd.comp continuous_fst))
    exact heval.comp ((hL.comp continuous_snd).prodMk
      ((hb.continuous_iteratedFDeriv hj).comp harg))
  exact (contDiffParam_paramIntegral_const hg_slice hg_joint T).comp_clm
    (periodicBVPMatrix A T).inverse

end PeriodicLinearBVP

/-! ### 3. Lemma B.1 (`\thlabel{lem:B}`) and Reduced Vector Field Properties -/

section LemmaBAndReducedRegularity

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- `C^{2,0}` spatial-parametric regularity of the first-order boundary-layer forcing
`reducedB1 φ₀ f₁ g₁`. -/
theorem IsRegularSingPert.contDiffParam_reducedB1 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffParam 2 (reducedB1 φ₀ f₁ g₁) := by
  obtain ⟨hf₁, _, hg₁, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have h1 : ContDiffParam 2 (fun x τ ↦ g₁ x (φ₀ x) τ) :=
    hg₁.comp_snd (hφ₀.of_le (by decide))
  have h2 : ContDiffParam 2 (fun x τ ↦ f₁ x (φ₀ x) τ) :=
    hf₁.comp_snd (hφ₀.of_le (by decide))
  have hDφ₀ : ContDiffParam 2 (fun x _ ↦ fderiv ℝ φ₀ x) :=
    contDiffParam_const_time (hφ₀.fderiv_right (by norm_num))
  exact h1.sub (hDφ₀.clm_apply h2)

/-- `T`-periodicity of `reducedB1 φ₀ f₁ g₁` in `τ`. -/
theorem IsRegularSingPert.reducedB1_periodic {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    reducedB1 φ₀ f₁ g₁ x (τ + T) = reducedB1 φ₀ f₁ g₁ x τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  simp only [reducedB1_def, (hper x (φ₀ x) τ).1, (hper x (φ₀ x) τ).2.2.1]

/-- **Lemma B.1 (`\thlabel{lem:B}`, order 1)**: under `IsRegularSingPert`, `reducedPhi1` has
`C^{2,0}` spatial-parametric regularity, is `T`-periodic in `τ`, and solves
`∂_τ φ₁(x, τ) = A φ₁(x, τ) + b₁(x, τ)`. -/
theorem IsRegularSingPert.contDiffParam_reducedPhi1 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffParam 2 (reducedPhi1 φ₀ A T f₁ g₁) :=
  (IsRegularSingPert.contDiffParam_reducedB1 hreg).periodicBVPSol A T

/-- `T`-periodicity of `reducedPhi1` in `τ` (`\thlabel{lem:B}`). -/
theorem IsRegularSingPert.reducedPhi1_periodic {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    reducedPhi1 φ₀ A T f₁ g₁ x (τ + T) = reducedPhi1 φ₀ A T f₁ g₁ x τ :=
  periodicBVPSol_periodic A T (IsRegularSingPert.reducedB1_periodic hreg) x τ

/-- Differential equation `∂_τ φ₁(x, τ) = A φ₁(x, τ) + b₁(x, τ)` (`\thlabel{lem:B}`). -/
theorem IsRegularSingPert.hasDerivAt_reducedPhi1 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    HasDerivAt (reducedPhi1 φ₀ A T f₁ g₁ x)
      (A (reducedPhi1 φ₀ A T f₁ g₁ x τ) + reducedB1 φ₀ f₁ g₁ x τ) τ := by
  obtain ⟨_, _, _, _, hT, _, _, _, _, hA⟩ := isRegularSingPert_iff.mp hreg
  have hb1 := IsRegularSingPert.contDiffParam_reducedB1 hreg
  exact hasDerivAt_periodicBVPSol hA hT
    (fun z ↦ hb1.continuous.comp (continuous_const.prodMk continuous_id))
    (IsRegularSingPert.reducedB1_periodic hreg) x τ

/-- `C^{1,0}` spatial-parametric regularity of the second-order boundary-layer forcing
`reducedB2 φ₀ A T f₁ f₂ g₁ g₂`. -/
theorem IsRegularSingPert.contDiffParam_reducedB2 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffParam 1 (reducedB2 φ₀ A T f₁ f₂ g₁ g₂) := by
  obtain ⟨hf₁, hf₂, hg₁, hg₂, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have h1 : ContDiffParam 1 (fun x τ ↦ g₂ x (φ₀ x) τ) :=
    hg₂.comp_snd (hφ₀.of_le (by decide))
  have h2 : ContDiffParam 1 (fun x τ ↦ f₂ x (φ₀ x) τ) :=
    hf₂.comp_snd (hφ₀.of_le (by decide))
  have h3 : ContDiffParam 1 (fun x τ ↦ f₁ x (φ₀ x) τ) :=
    (hf₁.comp_snd (hφ₀.of_le (by decide))).of_le (by decide)
  have hDφ₀ : ContDiffParam 1 (fun x _ ↦ fderiv ℝ φ₀ x) :=
    contDiffParam_const_time (hφ₀.fderiv_right (by norm_num))
  have hφ₁ : ContDiffParam 2 (reducedPhi1 φ₀ A T f₁ g₁) :=
    IsRegularSingPert.contDiffParam_reducedPhi1 hreg
  have hDg₁ : ContDiffParam 1 (fun x τ ↦ fderiv ℝ (fun w ↦ g₁ x w τ) (φ₀ x)) :=
    hg₁.fderiv_snd.comp_snd (hφ₀.of_le (by decide))
  exact ((h1.sub (hDφ₀.clm_apply h2)).sub (hφ₁.fderiv_right.clm_apply h3)).add
    (hDg₁.clm_apply (hφ₁.of_le (by decide)))

/-- `T`-periodicity of `reducedB2` in `τ`. -/
theorem IsRegularSingPert.reducedB2_periodic {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x (τ + T) = reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have hφ₁_per := IsRegularSingPert.reducedPhi1_periodic hreg
  have hφ₁_fn : (fun z ↦ reducedPhi1 φ₀ A T f₁ g₁ z (τ + T)) =
      fun z ↦ reducedPhi1 φ₀ A T f₁ g₁ z τ := funext fun z ↦ hφ₁_per z τ
  have hg₁_fn : (fun w ↦ g₁ x w (τ + T)) = fun w ↦ g₁ x w τ :=
    funext fun w ↦ (hper x w τ).2.2.1
  simp only [reducedB2_def, (hper x (φ₀ x) τ).2.1, (hper x (φ₀ x) τ).2.2.2,
    (hper x (φ₀ x) τ).1, hφ₁_fn, hφ₁_per x τ, hg₁_fn]

/-- **Lemma B.1 (`\thlabel{lem:B}`, order 2)**: under `IsRegularSingPert`, `reducedPhi2` has
`C^{1,0}` spatial-parametric regularity, is `T`-periodic in `τ`, and solves
`∂_τ φ₂(x, τ) = A φ₂(x, τ) + b₂(x, τ)`. -/
theorem IsRegularSingPert.contDiffParam_reducedPhi2 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffParam 1 (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂) :=
  (IsRegularSingPert.contDiffParam_reducedB2 hreg).periodicBVPSol A T

/-- `T`-periodicity of `reducedPhi2` in `τ` (`\thlabel{lem:B}`). -/
theorem IsRegularSingPert.reducedPhi2_periodic {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x (τ + T) = reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ :=
  periodicBVPSol_periodic A T (IsRegularSingPert.reducedB2_periodic hreg) x τ

/-- Differential equation `∂_τ φ₂(x, τ) = A φ₂(x, τ) + b₂(x, τ)` (`\thlabel{lem:B}`). -/
theorem IsRegularSingPert.hasDerivAt_reducedPhi2 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    HasDerivAt (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x)
      (A (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ) + reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x τ) τ := by
  obtain ⟨_, _, _, _, hT, _, _, _, _, hA⟩ := isRegularSingPert_iff.mp hreg
  have hb2 := IsRegularSingPert.contDiffParam_reducedB2 hreg
  exact hasDerivAt_periodicBVPSol hA hT
    (fun z ↦ hb2.continuous.comp (continuous_const.prodMk continuous_id))
    (IsRegularSingPert.reducedB2_periodic hreg) x τ

/-- `C^{2,0}` spatial-parametric regularity of `reducedTildeF1` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.contDiffParam_reducedTildeF1 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffParam 2 (reducedTildeF1 φ₀ f₁) := by
  obtain ⟨hf₁, _, _, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  exact hf₁.comp_snd (hφ₀.of_le (by decide))

/-- `C^{1,0}` spatial-parametric regularity of `reducedTildeF2` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.contDiffParam_reducedTildeF2 {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) :
    ContDiffParam 1 (reducedTildeF2 φ₀ A T f₁ f₂ g₁) := by
  obtain ⟨hf₁, hf₂, _, _, _, _, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have h1 : ContDiffParam 1 (fun x τ ↦ f₂ x (φ₀ x) τ) :=
    hf₂.comp_snd (hφ₀.of_le (by decide))
  have hC : ContDiffParam 1 (fun x τ ↦ reducedC f₁ x (φ₀ x) τ) :=
    hf₁.fderiv_snd.comp_snd (hφ₀.of_le (by decide))
  exact h1.add
    (hC.clm_apply ((IsRegularSingPert.contDiffParam_reducedPhi1 hreg).of_le (by decide)))

/-- `T`-periodicity of `reducedTildeF1` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.reducedTildeF1_periodic {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    reducedTildeF1 φ₀ f₁ x (τ + T) = reducedTildeF1 φ₀ f₁ x τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  exact (hper x (φ₀ x) τ).1

/-- `T`-periodicity of `reducedTildeF2` in `τ` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.reducedTildeF2_periodic {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) (τ : ℝ) :
    reducedTildeF2 φ₀ A T f₁ f₂ g₁ x (τ + T) = reducedTildeF2 φ₀ A T f₁ f₂ g₁ x τ := by
  obtain ⟨_, _, _, _, _, hper, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have hφ₁_per := IsRegularSingPert.reducedPhi1_periodic hreg
  have hf₁_fn : (fun w ↦ f₁ x w (τ + T)) = fun w ↦ f₁ x w τ :=
    funext fun w ↦ (hper x w τ).1
  simp only [reducedTildeF2_def, reducedC_def, (hper x (φ₀ x) τ).2.1, hf₁_fn, hφ₁_per x τ]

/-- Zero `T`-average of `reducedTildeF1` under `IsRegularSingPert`. -/
theorem IsRegularSingPert.reducedTildeF1_integral_zero {f₁ f₂ : E → F → ℝ → E}
    {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (x : E) :
    ∫ s in (0 : ℝ)..T, reducedTildeF1 φ₀ f₁ x s = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hmean, _, _⟩ := isRegularSingPert_iff.mp hreg
  exact hmean x (φ₀ x)

end LemmaBAndReducedRegularity

end Papers.arxiv_2203_16808
