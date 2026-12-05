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

public import Papers.arxiv_2212_05809.BogovskiiRect2D

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shifted 3D Cylindrical Box Bogovskii Operator and Estimates

Provides the `(r, θ, z)` iterated-integral Bogovskii divergence right-inverse, integration-by-parts
identity, `L²` gradient bound, and 1D `z`-Poincaré inequalities on the shifted 3D cylindrical
parameter box `(R - 1, R) × (0, 2π) × (0, 1)`, derived from `exists_bogovskii_unitBox3D` and
`integral_mul_sobolevDivH10L_unitBox3D`.

## Main declarations

* `Papers.arxiv_2212_05809.bogovskiiBox3DConst`:
  positive constant independent of `R` and the right-hand side `f`.
* `Papers.arxiv_2212_05809.exists_bogovskii_box3D`:
  3D Bogovskii solution on `(R - 1, R) × (0, 2π) × (0, 1)` with 3D integration by parts,
  `L²` gradient bound, and 1D `z`-Poincaré inequalities (`\eqref{eq: divV=rur_case3}`,
  `\eqref{eq: DV_estimate_case3}`, `\eqref{eq: I3_case3}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.3:
* Equations `\eqref{eq: divV=rur_case3}`, `\eqref{eq: DV_estimate_case3}`,
  `\eqref{eq: I3_case3}`: `exists_bogovskii_box3D`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section Box3DHelpers

private abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)
private abbrev μBox : Measure Euclid3 := volume.restrict (unitBox3DOpen : Set Euclid3)
private abbrev W1pBox := TauCeti.W1p volume unitBox3DOpen 2
private abbrev boxDom := boxDomP
private abbrev boxInt := boxIntP

private lemma isFiniteMeasure_μBox : IsFiniteMeasure μBox :=
  ⟨by simpa using bornology_isBounded_unitBox3DOpen.measure_lt_top⟩

private lemma continuous_int01 {α : Type*} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hf : Continuous (fun p : α × ℝ ↦ f p.1 p.2)) :
    Continuous (fun a ↦ ∫ z in (0 : ℝ)..1, f a z) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

private lemma continuous_int2pi {α : Type*} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hf : Continuous (fun p : α × ℝ ↦ f p.1 p.2)) :
    Continuous (fun a ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f a θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 (2 * Real.pi)

private lemma norm_sq_lp2_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u : α → ℝ) x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private lemma setIntegral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₀ f₁ f₂ : α → ℝ} (h₀ : IntegrableOn f₀ s μ) (h₁ : IntegrableOn f₁ s μ)
    (h₂ : IntegrableOn f₂ s μ) :
    (∫ x in s, f₀ x ∂μ) + (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) =
      ∫ x in s, (f₀ x + f₁ x + f₂ x) ∂μ := by
  have h01 : (∫ x in s, f₀ x ∂μ) + (∫ x in s, f₁ x ∂μ) = ∫ x in s, (f₀ x + f₁ x) ∂μ :=
    (integral_add h₀ h₁).symm
  rw [h01]
  exact (integral_add (h₀.add h₁) h₂).symm

private lemma sum_w1pPartialDerivL_sq_le_norm_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (V : TauCeti.PDE.SobolevH10Vec Ω) :
    ∑ i : Fin d, ∑ j : Fin d,
      ‖TauCeti.PDE.w1pPartialDerivL j (V i : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
  have h1 : ∀ i : Fin d, ∑ j : Fin d,
      ‖TauCeti.PDE.w1pPartialDerivL j (V i : TauCeti.W1p volume Ω 2)‖ ^ 2 =
      ‖TauCeti.W1p.gradient ((TauCeti.PDE.sobolevH10VecInclL V) i)‖ ^ 2 := fun i ↦ by
    rw [TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq, TauCeti.PDE.sobolevH10VecInclL_apply]
  simp_rw [h1]
  rw [← TauCeti.PDE.norm_sobolevGradL_sq_eq, ← TauCeti.PDE.norm_sobolevH10VecInclL V,
    TauCeti.PDE.norm_sobolevH1Vec_sq_eq]
  linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL V)‖]

private lemma deriv_line_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    deriv (fun t : ℝ ↦ g (x + t • v)) 0 = fderiv ℝ g x v := by
  have h1 : HasFDerivAt (fun t : ℝ ↦ t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const v
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa using (h1.const_add x).hasDerivAt
  have hg' : DifferentiableAt ℝ g (x + (0 : ℝ) • v) := by simpa using hg
  exact ((hg'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp).deriv).trans (by simp)

private lemma deriv_add_const_eq {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c θ : ℝ) :
    deriv (fun φ ↦ g (φ + c)) θ = deriv g (θ + c) := by
  have hc : HasDerivAt (fun φ : ℝ ↦ g (φ + c)) (deriv g (θ + c) * 1) θ :=
    (hg (θ + c)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const c)
  simpa using hc.deriv

private lemma deriv_zero_add_const {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    deriv (fun t : ℝ ↦ g (c + t)) 0 = deriv g c := by
  have heq : (fun t : ℝ ↦ g (c + t)) = fun t : ℝ ↦ g (t + c) := funext fun t ↦ by rw [add_comm]
  rw [heq, deriv_add_const_eq hg c 0, zero_add]

private lemma deriv_fst3_eq_fderiv {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun ρ ↦ G ρ b c) a =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((1, 0), 0) := by
  have hp : HasDerivAt (fun ρ : ℝ ↦ ((ρ, b), c)) ((1, 0), 0) a := by
    simpa using (((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)).prodMk
      (hasFDerivAt_const c a)).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt a hp).deriv

private lemma deriv_snd3_eq_fderiv {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun φ ↦ G a φ c) b =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((0, 1), 0) := by
  have hp : HasDerivAt (fun φ : ℝ ↦ ((a, φ), c)) ((0, 1), 0) b := by
    simpa using (((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)).prodMk
      (hasFDerivAt_const c b)).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt b hp).deriv

private lemma deriv_thd3_eq_fderiv {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun ζ ↦ G a b ζ) c =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((0, 0), 1) := by
  have hp : HasDerivAt (fun ζ : ℝ ↦ ((a, b), ζ)) ((0, 0), 1) c := by
    simpa using (((hasFDerivAt_const a c).prodMk (hasFDerivAt_const b c)).prodMk
      (hasFDerivAt_id c)).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt c hp).deriv

private lemma continuous_deriv_fst3 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun ρ ↦ G ρ q.1.2 q.2) q.1.1) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun ρ ↦ G ρ q.1.2 q.2) q.1.1) =
      fun q ↦ fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2) q ((1, 0), 0) :=
    funext fun q ↦ deriv_fst3_eq_fderiv ((hG.differentiable one_ne_zero) q)
  rw [heq]; exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd3 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ G q.1.1 φ q.2) q.1.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ G q.1.1 φ q.2) q.1.2) =
      fun q ↦ fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2) q ((0, 1), 0) :=
    funext fun q ↦ deriv_snd3_eq_fderiv ((hG.differentiable one_ne_zero) q)
  rw [heq]; exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_thd3 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun ζ ↦ G q.1.1 q.1.2 ζ) q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun ζ ↦ G q.1.1 q.1.2 ζ) q.2) =
      fun q ↦ fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2) q ((0, 0), 1) :=
    funext fun q ↦ deriv_thd3_eq_fderiv ((hG.differentiable one_ne_zero) q)
  rw [heq]; exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma poincare_interval_zero_left {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) :
    ∫ z in (0 : ℝ)..1, f z ^ 2 ≤ ∫ z in (0 : ℝ)..1, deriv f z ^ 2 := by
  have hg_cont : Continuous (deriv f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint_abs : IntervalIntegrable (fun t ↦ |deriv f t|) volume 0 1 :=
    hg_cont.abs.intervalIntegrable 0 1
  have hint_sq : IntervalIntegrable (fun t ↦ deriv f t ^ 2) volume 0 1 :=
    (hg_cont.pow 2).intervalIntegrable 0 1
  have hI2_nn : 0 ≤ ∫ t in (0 : ℝ)..1, deriv f t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hcs : ∫ t in (0 : ℝ)..1, |deriv f t| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, deriv f t ^ 2) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set Mε : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, deriv f t ^ 2) + ε
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      (hint_abs.const_mul (2 * Mε))
      (hint_sq.add (intervalIntegrable_const (c := Mε ^ 2))) fun t _ ↦ by
        have h1 : 0 ≤ |deriv f t| ^ 2 - 2 * Mε * |deriv f t| + Mε ^ 2 := by
          nlinarith [sq_nonneg (|deriv f t| - Mε)]
        rw [sq_abs] at h1
        linarith
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_sq (intervalIntegrable_const (c := Mε ^ 2)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hint_le
    have hM_pos : 0 < Mε := by
      dsimp only [Mε]; linarith [Real.sqrt_nonneg (∫ t in (0 : ℝ)..1, deriv f t ^ 2)]
    have hM_le : (∫ t in (0 : ℝ)..1, deriv f t ^ 2) ≤ Mε ^ 2 := by
      rw [← Real.sq_sqrt hI2_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp only [Mε]; linarith) 2
    have hmul_le : 2 * Mε * ∫ t in (0 : ℝ)..1, |deriv f t| ≤ 2 * Mε * Mε := by nlinarith
    have hfin := le_of_mul_le_mul_left hmul_le (by positivity : 0 < 2 * Mε)
    dsimp only [Mε] at hfin
    linarith
  have hpt : ∀ z ∈ Icc (0 : ℝ) 1, f z ^ 2 ≤ ∫ t in (0 : ℝ)..1, deriv f t ^ 2 := fun z hz ↦ by
    have hftc : ∫ t in (0 : ℝ)..z, deriv f t = f z := by
      simpa [hf0] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hf.differentiable (by simp) t).hasDerivAt)
        (hg_cont.intervalIntegrable 0 z)
    have habs : |f z| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, deriv f t ^ 2) := by
      rw [← hftc]
      calc |∫ t in (0 : ℝ)..z, deriv f t|
          ≤ ∫ t in (0 : ℝ)..z, |deriv f t| := intervalIntegral.abs_integral_le_integral_abs hz.1
        _ ≤ ∫ t in (0 : ℝ)..1, |deriv f t| := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals (b := z)
              (hint_abs.mono_set (by
                rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hz.2))
              (hint_abs.mono_set (by
                rw [uIcc_of_le hz.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hz.1))
            have hnonneg : 0 ≤ ∫ t in z..1, |deriv f t| :=
              intervalIntegral.integral_nonneg hz.2 fun t _ ↦ abs_nonneg (deriv f t)
            linarith
        _ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, deriv f t ^ 2) := hcs
    calc f z ^ 2 = |f z| ^ 2 := (sq_abs (f z)).symm
      _ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, deriv f t ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ∫ t in (0 : ℝ)..1, deriv f t ^ 2 := Real.sq_sqrt hI2_nn
  calc ∫ z in (0 : ℝ)..1, f z ^ 2
      ≤ ∫ _z in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, deriv f t ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hf.continuous.pow 2).intervalIntegrable 0 1) intervalIntegrable_const hpt
    _ = ∫ t in (0 : ℝ)..1, deriv f t ^ 2 := by simp

private lemma norm_value_le_norm_w1pPartialDerivL_of_mem_w1p0 {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d)
    (h_test : ∀ φ : 𝓓(U, ℝ),
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 ≤
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
          deriv (fun ζ : ℝ ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
            (x + (ζ - x i) • EuclideanSpace.single i (1 : ℝ))) (x i) ^ 2)
    (w : TauCeti.W1p0 volume U 2) :
    ‖TauCeti.W1p.value (w : TauCeti.W1p volume U 2)‖ ^ 2 ≤
      ‖TauCeti.PDE.w1pPartialDerivL i (w : TauCeti.W1p volume U 2)‖ ^ 2 := by
  let S : Set (TauCeti.W1p volume U 2) :=
    {u | ‖TauCeti.W1p.value u‖ ^ 2 ≤ ‖TauCeti.PDE.w1pPartialDerivL i u‖ ^ 2}
  have hS_closed : IsClosed S := by
    have h1 : Continuous (fun u : TauCeti.W1p volume U 2 ↦ ‖TauCeti.W1p.value u‖ ^ 2) := by
      simp_rw [← TauCeti.W1p.valueL_apply]
      exact (continuous_norm.comp TauCeti.W1p.valueL.continuous).pow 2
    exact isClosed_le h1 ((continuous_norm.comp (TauCeti.PDE.w1pPartialDerivL i).continuous).pow 2)
  refine TauCeti.w1p0Submodule_subset_of_isClosed hS_closed (fun φ ↦ ?_) w.2
  change ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)‖ ^ 2 ≤
    ‖TauCeti.PDE.w1pPartialDerivL i (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)‖ ^ 2
  rw [norm_sq_lp2_sq, norm_sq_lp2_sq]
  have hL : (∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x ^ 2) =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 :=
    integral_congr_ae ((TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U)
      (p := 2) φ).mono fun x hx ↦ by dsimp only; rw [hx])
  have hR : (∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.w1pPartialDerivL i (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x ^ 2) =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        deriv (fun ζ : ℝ ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (x + (ζ - x i) • EuclideanSpace.single i (1 : ℝ))) (x i) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i
        (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ),
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ] with x hx hgφ
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ] at hx; rw [hx, hgφ]
    have hdiff := (φ.contDiff.differentiable (by simp)) x
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have h1 : HasFDerivAt (fun ζ : ℝ ↦ (ζ - x i) • EuclideanSpace.single i (1 : ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) (x i) :=
      ((hasFDerivAt_id (x i)).sub_const (x i)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have hp : HasDerivAt (fun ζ : ℝ ↦ x + (ζ - x i) • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) (x i) := by simpa using (h1.const_add x).hasDerivAt
    have hdiff' : DifferentiableAt ℝ (⇑φ)
        (x + (x i - x i) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hdiff
    have hcomp := (hdiff'.hasFDerivAt.comp_hasDerivAt (x i) hp).deriv
    simp only [sub_self, zero_smul, add_zero] at hcomp
    rw [← hcomp]; rfl
  rw [hL, hR]; exact h_test φ

private def toEuclid3 (p : (ℝ × ℝ) × ℝ) : Euclid3 := WithLp.toLp 2 ![p.1.1, p.1.2, p.2]

private lemma toEuclid3_zero (p : (ℝ × ℝ) × ℝ) : toEuclid3 p 0 = p.1.1 := rfl
private lemma toEuclid3_one (p : (ℝ × ℝ) × ℝ) : toEuclid3 p 1 = p.1.2 := rfl
private lemma toEuclid3_two (p : (ℝ × ℝ) × ℝ) : toEuclid3 p 2 = p.2 := rfl

private lemma toEuclid3_coords (x : Euclid3) : toEuclid3 ((x 0, x 1), x 2) = x := by
  ext i; fin_cases i <;> rfl

private lemma continuous_toEuclid3 : Continuous toEuclid3 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private def equivEuclid3 : (ℝ × ℝ) × ℝ ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm)

private lemma measurableEmbedding_toEuclid3 : MeasurableEmbedding toEuclid3 := by
  have heq : toEuclid3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ equivEuclid3 := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]; exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding.comp
    equivEuclid3.measurableEmbedding

private lemma measurePreserving_toEuclid3 : MeasurePreserving toEuclid3 volume volume := by
  have heq : toEuclid3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ equivEuclid3 := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (PiLp.volume_preserving_toLp (ι := Fin 3)).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.comp
      (((MeasurePreserving.id (volume : Measure ℝ)).prod
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm).comp
        (MeasureTheory.measurePreserving_prodAssoc
          (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))))

private lemma preimage_unitBox3DOpen :
    toEuclid3 ⁻¹' (unitBox3DOpen : Set Euclid3) =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ Ioo (0 : ℝ) 1 := by
  ext p
  change toEuclid3 p ∈ (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  rw [mem_unitBox3DOpen_iff]
  simp [toEuclid3_zero, toEuclid3_one, toEuclid3_two, mem_prod, and_assoc]

private lemma integrableOn_unitBox3DOpen_iff {h : Euclid3 → ℝ} :
    IntegrableOn h (unitBox3DOpen : Set Euclid3) volume ↔
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ h (toEuclid3 p))
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1) volume := by
  rw [← measurePreserving_toEuclid3.integrableOn_comp_preimage measurableEmbedding_toEuclid3
      (s := (unitBox3DOpen : Set Euclid3)),
    preimage_unitBox3DOpen, IntegrableOn, IntegrableOn,
    Measure.volume_eq_prod (α := ℝ × ℝ) (β := ℝ),
    Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    ← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc, restrict_Ioo_eq_restrict_Icc]; rfl

private lemma integral_unitBox3DOpen_eq {h : Euclid3 → ℝ}
    (hh : IntegrableOn h (unitBox3DOpen : Set Euclid3) volume) :
    (∫ x in (unitBox3DOpen : Set Euclid3), h x) =
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, h (toEuclid3 ((s, θ), z)) := by
  have hh0 : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ h (toEuclid3 p))
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ Ioo (0 : ℝ) 1)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod (α := ℝ × ℝ) (β := ℝ), ← preimage_unitBox3DOpen]
    exact (measurePreserving_toEuclid3.integrableOn_comp_preimage measurableEmbedding_toEuclid3
      (s := (unitBox3DOpen : Set Euclid3))).mpr hh
  have hh_prod : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ h (toEuclid3 p))
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))).prod
        (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict,
      ← Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact hh0
  have hh1 : IntegrableOn (fun q : ℝ × ℝ ↦ ∫ z in Ioo (0 : ℝ) 1, h (toEuclid3 (q, z)))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hh_prod.integral_prod_left
  rw [← measurePreserving_toEuclid3.setIntegral_preimage_emb measurableEmbedding_toEuclid3
      h (unitBox3DOpen : Set Euclid3),
    preimage_unitBox3DOpen,
    Measure.volume_eq_prod (α := ℝ × ℝ) (β := ℝ),
    MeasureTheory.setIntegral_prod _ hh0,
    Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    MeasureTheory.setIntegral_prod _ hh1,
    intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by positivity), ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]

private lemma integral_shift_box3D (R : ℝ) {g : ℝ → ℝ → ℝ → ℝ} :
    (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g (R - 1 + s) θ z) =
      boxInt R g := by
  dsimp only [boxInt]
  rw [boxIntP_def]
  simpa [sub_add_cancel] using intervalIntegral.integral_comp_add_left
    (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g r θ z) (R - 1) (a := 0) (b := 1)

private lemma integrableOn_shift_box3D_iff (R : ℝ) {g : ℝ → ℝ → ℝ → ℝ} :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ g (R - 1 + p.1.1) p.1.2 p.2)
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1) volume ↔
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDom R) volume := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    ((MeasurableEquiv.addLeft (R - 1)).prodCongr (MeasurableEquiv.refl ℝ)).prodCongr
      (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    ((measurePreserving_add_left (volume : Measure ℝ) (R - 1)).prod
      (MeasurePreserving.id (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ℝ))
  have hpre : e ⁻¹' boxDom R = (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    change ((R - 1 + p.1.1, p.1.2), p.2) ∈ boxDom R ↔
      p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1
    simp only [boxDomP_def, mem_prod, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨⟨by linarith [h.1.1.1], by linarith [h.1.1.2]⟩, h.1.2⟩, h.2⟩,
      fun h ↦ ⟨⟨⟨by linarith [h.1.1.1], by linarith [h.1.1.2]⟩, h.1.2⟩, h.2⟩⟩
  rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding (s := boxDom R), hpre]; rfl

private lemma boxInt_eq_unitBox3DOpen (R : ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDom R) volume) :
    boxInt R g =
      ∫ x in (unitBox3DOpen : Set Euclid3), g (R - 1 + x 0) (x 1) (x 2) := by
  have hh : IntegrableOn (fun x : Euclid3 ↦ g (R - 1 + x 0) (x 1) (x 2))
      (unitBox3DOpen : Set Euclid3) volume := by
    rw [integrableOn_unitBox3DOpen_iff]
    exact (integrableOn_shift_box3D_iff R).mpr hg
  rw [← integral_shift_box3D R, integral_unitBox3DOpen_eq hh]
  refine intervalIntegral.integral_congr fun s _ ↦
    intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  simp [toEuclid3_zero, toEuclid3_one, toEuclid3_two]

private lemma norm_value_le_norm_w1pPartialDerivL_unitBox3D
    (w : TauCeti.W1p0 volume unitBox3DOpen 2) :
    ‖TauCeti.W1p.value (w : W1pBox)‖ ^ 2 ≤ ‖TauCeti.PDE.w1pPartialDerivL 2 (w : W1pBox)‖ ^ 2 := by
  refine norm_value_le_norm_w1pPartialDerivL_of_mem_w1p0 2 (fun φ ↦ ?_) w
  have hcontR_x : Continuous (fun x : Euclid3 ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ)
        (x + (ζ - x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (x 2) ^ 2) := by
    refine (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous fun _ : Euclid3 ↦
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).pow 2).congr fun x ↦ ?_
    dsimp only [Pi.pow_apply]
    have hshift : (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ)
        (x + (ζ - x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        fun ζ : ℝ ↦ (fun t : ℝ ↦ (φ : Euclid3 → ℝ)
          (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (ζ + (-x 2)) :=
      funext fun ζ ↦ by simp [sub_eq_add_neg]
    have hline_diff : Differentiable ℝ (fun t : ℝ ↦ (φ : Euclid3 → ℝ)
        (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
      (φ.contDiff.differentiable (by simp)).comp
        ((differentiable_const _).add (differentiable_id.smul_const _))
    rw [hshift, deriv_add_const_eq hline_diff (-x 2) (x 2), add_neg_cancel,
      deriv_line_eq_fderiv ((φ.contDiff.differentiable (by simp)) x)]
  have hintL : IntegrableOn (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x ^ 2)
      (unitBox3DOpen : Set Euclid3) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
      φ.continuous).integrable_sq
  have : IsFiniteMeasure μBox := isFiniteMeasure_μBox
  have hintR : IntegrableOn (fun x : Euclid3 ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ)
        (x + (ζ - x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (x 2) ^ 2)
      (unitBox3DOpen : Set Euclid3) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
      hcontR_x).integrable one_le_two
  rw [integral_unitBox3DOpen_eq hintL, integral_unitBox3DOpen_eq hintR]
  have hcontR : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ) (toEuclid3 p +
        (ζ - toEuclid3 p 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (toEuclid3 p 2) ^ 2) :=
    hcontR_x.comp continuous_toEuclid3
  have hL_cont : Continuous (fun q : ℝ × ℝ ↦
      ∫ z in (0 : ℝ)..1, (φ : Euclid3 → ℝ) (toEuclid3 (q, z)) ^ 2) :=
    continuous_int01 (f := fun (q : ℝ × ℝ) z ↦ (φ : Euclid3 → ℝ) (toEuclid3 (q, z)) ^ 2)
      ((φ.continuous.comp continuous_toEuclid3).pow 2)
  have hR_cont : Continuous (fun q : ℝ × ℝ ↦
      ∫ z in (0 : ℝ)..1, deriv (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ) (toEuclid3 (q, z) +
        (ζ - toEuclid3 (q, z) 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (toEuclid3 (q, z) 2) ^ 2) :=
    continuous_int01 (f := fun (q : ℝ × ℝ) z ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ) (toEuclid3 (q, z) +
        (ζ - toEuclid3 (q, z) 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (toEuclid3 (q, z) 2) ^ 2) hcontR
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_int2pi (f := fun s θ ↦
      ∫ z in (0 : ℝ)..1, (φ : Euclid3 → ℝ) (toEuclid3 ((s, θ), z)) ^ 2)
        hL_cont).intervalIntegrable 0 1)
    ((continuous_int2pi (f := fun s θ ↦
      ∫ z in (0 : ℝ)..1, deriv (fun ζ : ℝ ↦ (φ : Euclid3 → ℝ) (toEuclid3 ((s, θ), z) +
        (ζ - toEuclid3 ((s, θ), z) 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (toEuclid3 ((s, θ), z) 2) ^ 2)
        hR_cont).intervalIntegrable 0 1) fun s _ ↦
    intervalIntegral.integral_mono_on (by positivity)
      ((hL_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
      ((hR_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
      fun θ _ ↦ ?_
  have hs0 : toEuclid3 ((s, θ), 0) ∉ (unitBox3DOpen : Set Euclid3) := by
    change ¬ (toEuclid3 ((s, θ), 0) ∈ (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))))
    rw [mem_unitBox3DOpen_iff]; simp [toEuclid3_two]
  have haff : ContDiff ℝ ∞ (fun ζ : ℝ ↦ toEuclid3 ((s, θ), ζ)) := by
    have hlin : (fun ζ : ℝ ↦ toEuclid3 ((s, θ), ζ)) =
        fun ζ ↦ toEuclid3 ((s, θ), 0) + ζ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext ζ; ext i; fin_cases i <;> simp [toEuclid3, EuclideanSpace.single]
    rw [hlin]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hp := poincare_interval_zero_left (φ.contDiff.comp haff) (φ.zero_on_compl hs0)
  refine hp.trans_eq ?_
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  congr 2
  funext ζ
  dsimp only [Function.comp_apply]
  congr 1; ext i; fin_cases i <;> simp [toEuclid3, EuclideanSpace.single]

end Box3DHelpers

section Box3D

private def bogovskiiOpBox : Lp ℝ 2 μBox →L[ℝ] TauCeti.PDE.SobolevH10Vec unitBox3DOpen :=
  Classical.choose exists_bogovskii_unitBox3D

private lemma bogovskiiOpBox_div (g : Lp ℝ 2 μBox)
    (hmean : ∫ x in (unitBox3DOpen : Set Euclid3), (g : Euclid3 → ℝ) x = 0) :
    TauCeti.PDE.sobolevDivH10L (bogovskiiOpBox g) = g :=
  Classical.choose_spec exists_bogovskii_unitBox3D g hmean

/-- Universal Bogovskii constant on `(R - 1, R) × (0, 2π) × (0, 1)`, independent of `R` and `f`. -/
def bogovskiiBox3DConst : ℝ := ‖bogovskiiOpBox‖ ^ 2 + 1

/-- `bogovskiiBox3DConst` is strictly positive. -/
theorem bogovskiiBox3DConst_pos : 0 < bogovskiiBox3DConst := by
  unfold bogovskiiBox3DConst; positivity

private def evalBox3D (R : ℝ) (u : Lp ℝ 2 μBox) (r θ z : ℝ) : ℝ :=
  (u : Euclid3 → ℝ) (toEuclid3 ((r - (R - 1), θ), z))

private lemma evalBox3D_shift (R : ℝ) (u : Lp ℝ 2 μBox) (x : Euclid3) :
    evalBox3D R u (R - 1 + x 0) (x 1) (x 2) = (u : Euclid3 → ℝ) x := by
  simp only [evalBox3D, add_sub_cancel_left, toEuclid3_coords]

private lemma measurable_evalBox3D (R : ℝ) (u : Lp ℝ 2 μBox) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ evalBox3D R u q.1.1 q.1.2 q.2) :=
  (Lp.stronglyMeasurable u).measurable.comp (measurableEmbedding_toEuclid3.measurable.comp
    ((((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd))

private lemma integrableOn_sq_evalBox3D (R : ℝ) (u : Lp ℝ 2 μBox) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ evalBox3D R u q.1.1 q.1.2 q.2 ^ 2) (boxDom R) volume := by
  rw [← integrableOn_shift_box3D_iff R (g := fun r θ z ↦ evalBox3D R u r θ z ^ 2)]
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ evalBox3D R u (R - 1 + p.1.1) p.1.2 p.2 ^ 2) =
      fun p : (ℝ × ℝ) × ℝ ↦ (u : Euclid3 → ℝ) (toEuclid3 p) ^ 2 := by funext p; simp [evalBox3D]
  rw [heq, ← integrableOn_unitBox3DOpen_iff (h := fun x : Euclid3 ↦ (u : Euclid3 → ℝ) x ^ 2)]
  exact (Lp.memLp u).integrable_sq

private lemma integral_sq_evalBox3D (R : ℝ) (u : Lp ℝ 2 μBox) :
    boxInt R (fun r θ z ↦ evalBox3D R u r θ z ^ 2) = ‖u‖ ^ 2 := by
  rw [boxInt_eq_unitBox3DOpen R _ (integrableOn_sq_evalBox3D R u)]
  simp_rw [evalBox3D_shift]
  exact (norm_sq_lp2_sq u).symm

private lemma boxInt_sum3_sq_evalBox3D (R : ℝ) (u₀ u₁ u₂ : Lp ℝ 2 μBox) :
    boxInt R (fun r θ z ↦
        evalBox3D R u₀ r θ z ^ 2 + evalBox3D R u₁ r θ z ^ 2 + evalBox3D R u₂ r θ z ^ 2) =
      ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  have hint : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
      evalBox3D R u₀ q.1.1 q.1.2 q.2 ^ 2 + evalBox3D R u₁ q.1.1 q.1.2 q.2 ^ 2 +
      evalBox3D R u₂ q.1.1 q.1.2 q.2 ^ 2) (boxDom R) volume :=
    ((integrableOn_sq_evalBox3D R u₀).add (integrableOn_sq_evalBox3D R u₁)).add
      (integrableOn_sq_evalBox3D R u₂)
  rw [boxInt_eq_unitBox3DOpen R _ hint]
  have heq : (fun x : Euclid3 ↦
      evalBox3D R u₀ (R - 1 + x 0) (x 1) (x 2) ^ 2 +
      evalBox3D R u₁ (R - 1 + x 0) (x 1) (x 2) ^ 2 +
      evalBox3D R u₂ (R - 1 + x 0) (x 1) (x 2) ^ 2) =
      fun x : Euclid3 ↦ (u₀ : Euclid3 → ℝ) x ^ 2 + (u₁ : Euclid3 → ℝ) x ^ 2 +
        (u₂ : Euclid3 → ℝ) x ^ 2 := by
    funext x; simp [evalBox3D_shift]
  rw [heq, ← setIntegral_add3 (Lp.memLp u₀).integrable_sq (Lp.memLp u₁).integrable_sq
      (Lp.memLp u₂).integrable_sq,
    ← norm_sq_lp2_sq u₀, ← norm_sq_lp2_sq u₁, ← norm_sq_lp2_sq u₂]

private lemma contDiff_shift3D {k : WithTop ℕ∞} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2)) (R : ℝ) :
    ContDiff ℝ k (fun x : Euclid3 ↦ f (R - 1 + x 0) (x 1) (x 2)) :=
  hf.comp (((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

private lemma fderiv_shift3D_single {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (R : ℝ) (x : Euclid3)
    (i : Fin 3) :
    fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x (EuclideanSpace.single i (1 : ℝ)) =
      match i with
      | 0 => deriv (fun ρ ↦ G ρ (x 1) (x 2)) (R - 1 + x 0)
      | 1 => deriv (fun φ ↦ G (R - 1 + x 0) φ (x 2)) (x 1)
      | 2 => deriv (fun ζ ↦ G (R - 1 + x 0) (x 1) ζ) (x 2) := by
  rw [← deriv_line_eq_fderiv (((contDiff_shift3D hG R).differentiable one_ne_zero) x)]
  fin_cases i
  · dsimp only
    have hd : Differentiable ℝ (fun ρ : ℝ ↦ G ρ (x 1) (x 2)) :=
      (hG.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable
        one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 3) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 3) (1 : ℝ)) 1)
          ((x + t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 3) (1 : ℝ)) 2)) =
        fun t ↦ G (R - 1 + x 0 + t) (x 1) (x 2) := by
      funext t; simp [EuclideanSpace.single, add_assoc]
    rw [heqfn, deriv_zero_add_const hd]
  · dsimp only
    have hd : Differentiable ℝ (fun φ : ℝ ↦ G (R - 1 + x 0) φ (x 2)) :=
      (hG.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable
        one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (⟨1, by decide⟩ : Fin 3) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (⟨1, by decide⟩ : Fin 3) (1 : ℝ)) 1)
          ((x + t • EuclideanSpace.single (⟨1, by decide⟩ : Fin 3) (1 : ℝ)) 2)) =
        fun t ↦ G (R - 1 + x 0) (x 1 + t) (x 2) := by funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_const hd]
  · dsimp only
    have hd : Differentiable ℝ (fun ζ : ℝ ↦ G (R - 1 + x 0) (x 1) ζ) :=
      (hG.comp ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id)).differentiable
        one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (⟨2, by decide⟩ : Fin 3) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (⟨2, by decide⟩ : Fin 3) (1 : ℝ)) 1)
          ((x + t • EuclideanSpace.single (⟨2, by decide⟩ : Fin 3) (1 : ℝ)) 2)) =
        fun t ↦ G (R - 1 + x 0) (x 1) (x 2 + t) := by funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_const hd]

private lemma fderiv_shift3D_single0 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (R : ℝ) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single (0 : Fin 3) 1) =
      deriv (fun ρ ↦ G ρ (x 1) (x 2)) (R - 1 + x 0) := by
  simpa using fderiv_shift3D_single hG R x 0

private lemma fderiv_shift3D_single1 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (R : ℝ) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single (1 : Fin 3) 1) =
      deriv (fun φ ↦ G (R - 1 + x 0) φ (x 2)) (x 1) := by
  simpa using fderiv_shift3D_single hG R x 1

private lemma fderiv_shift3D_single2 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (R : ℝ) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single (2 : Fin 3) 1) =
      deriv (fun ζ ↦ G (R - 1 + x 0) (x 1) ζ) (x 2) := by
  simpa using fderiv_shift3D_single hG R x 2

private lemma ibp_box3D_of_V (R : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen)
    (hdivV : (TauCeti.PDE.sobolevDivH10L V : Euclid3 → ℝ) =ᵐ[μBox]
      fun x : Euclid3 ↦ f (R - 1 + x 0) (x 1) (x 2))
    {G : ℝ → ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    boxInt R (fun r θ z ↦ G r θ z * f r θ z) =
      -(boxInt R (fun r θ z ↦
        deriv (fun ρ ↦ G ρ θ z) r * evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)) r θ z +
        deriv (fun φ ↦ G r φ z) θ * evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)) r θ z +
        deriv (fun ζ ↦ G r θ ζ) z * evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)) r θ z)) := by
  have hibp := integral_mul_sobolevDivH10L_unitBox3D (contDiff_shift3D hG R) V
  have hL : boxInt R (fun r θ z ↦ G r θ z * f r θ z) =
      ∫ x in (unitBox3DOpen : Set Euclid3),
        G (R - 1 + x 0) (x 1) (x 2) * (TauCeti.PDE.sobolevDivH10L V : Euclid3 → ℝ) x := by
    rw [boxInt_eq_unitBox3DOpen R (fun r θ z ↦ G r θ z * f r θ z)
      (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ G r θ z * f r θ z)
        (hG.continuous.mul hf_cont))]
    exact integral_congr_ae (hdivV.symm.mono fun x hx ↦
      congrArg (fun y ↦ G (R - 1 + x 0) (x 1) (x 2) * y) hx)
  have hint : ∀ i : Fin 3, IntegrableOn (fun x : Euclid3 ↦
      fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x (EuclideanSpace.single i (1 : ℝ)) *
        TauCeti.W1p.value (V i : W1pBox) x) (unitBox3DOpen : Set Euclid3) volume := fun i ↦
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
      (((contDiff_shift3D hG R).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_mul (Lp.memLp _)
  have hsum := setIntegral_add3 (hint 0) (hint 1) (hint 2)
  dsimp only at hsum
  have hR_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
      deriv (fun ρ ↦ G ρ q.1.2 q.2) q.1.1 *
        evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)) q.1.1 q.1.2 q.2 +
      deriv (fun φ ↦ G q.1.1 φ q.2) q.1.2 *
        evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)) q.1.1 q.1.2 q.2 +
      deriv (fun ζ ↦ G q.1.1 q.1.2 ζ) q.2 *
        evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)) q.1.1 q.1.2 q.2)
      (boxDom R) volume :=
    ((integrableOn_cont_mul_meas_box3DP R
      (g₁ := fun r θ z ↦ deriv (fun ρ ↦ G ρ θ z) r)
      (g₂ := evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)))
      (continuous_deriv_fst3 hG)
      (measurable_evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)))
      (integrableOn_sq_evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)))).add
    (integrableOn_cont_mul_meas_box3DP R
      (g₁ := fun r θ z ↦ deriv (fun φ ↦ G r φ z) θ)
      (g₂ := evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)))
      (continuous_deriv_snd3 hG)
      (measurable_evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)))
      (integrableOn_sq_evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox))))).add
    (integrableOn_cont_mul_meas_box3DP R
      (g₁ := fun r θ z ↦ deriv (fun ζ ↦ G r θ ζ) z)
      (g₂ := evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)))
      (continuous_deriv_thd3 hG)
      (measurable_evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)))
      (integrableOn_sq_evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox))))
  have hR : (∫ x in (unitBox3DOpen : Set Euclid3),
      (fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single (0 : Fin 3) 1) * TauCeti.W1p.value (V 0 : W1pBox) x +
        fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single (1 : Fin 3) 1) * TauCeti.W1p.value (V 1 : W1pBox) x +
        fderiv ℝ (fun y : Euclid3 ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single (2 : Fin 3) 1) * TauCeti.W1p.value (V 2 : W1pBox) x)) =
      boxInt R (fun r θ z ↦
        deriv (fun ρ ↦ G ρ θ z) r * evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)) r θ z +
        deriv (fun φ ↦ G r φ z) θ * evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)) r θ z +
        deriv (fun ζ ↦ G r θ ζ) z * evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)) r θ z) := by
    rw [boxInt_eq_unitBox3DOpen R (fun r θ z ↦
        deriv (fun ρ ↦ G ρ θ z) r * evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)) r θ z +
        deriv (fun φ ↦ G r φ z) θ * evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)) r θ z +
        deriv (fun ζ ↦ G r θ ζ) z * evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)) r θ z) hR_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalBox3D_shift, fderiv_shift3D_single0 hG R x,
      fderiv_shift3D_single1 hG R x, fderiv_shift3D_single2 hG R x]
  rw [hL, hibp, Fin.sum_univ_three]
  exact congrArg Neg.neg (hsum.trans hR)

private lemma grad_bound_box3D_of_V (R : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen) (γf : Lp ℝ 2 μBox)
    (hV : V = bogovskiiOpBox γf)
    (hγf : (γf : Euclid3 → ℝ) =ᵐ[μBox] fun x : Euclid3 ↦ f (R - 1 + x 0) (x 1) (x 2)) :
    boxInt R (fun r θ z ↦
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pBox)) r θ z ^ 2 +
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pBox)) r θ z ^ 2 +
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 2 (V 0 : W1pBox)) r θ z ^ 2) +
      boxInt R (fun r θ z ↦
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pBox)) r θ z ^ 2 +
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pBox)) r θ z ^ 2 +
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 2 (V 1 : W1pBox)) r θ z ^ 2) +
      boxInt R (fun r θ z ↦
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 0 (V 2 : W1pBox)) r θ z ^ 2 +
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 1 (V 2 : W1pBox)) r θ z ^ 2 +
        evalBox3D R (TauCeti.PDE.w1pPartialDerivL 2 (V 2 : W1pBox)) r θ z ^ 2) ≤
      bogovskiiBox3DConst * boxInt R (fun r θ z ↦ f r θ z ^ 2) := by
  have hV0 := boxInt_sum3_sq_evalBox3D R
    (TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pBox))
    (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pBox))
    (TauCeti.PDE.w1pPartialDerivL 2 (V 0 : W1pBox))
  have hV1 := boxInt_sum3_sq_evalBox3D R
    (TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pBox))
    (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pBox))
    (TauCeti.PDE.w1pPartialDerivL 2 (V 1 : W1pBox))
  have hV2 := boxInt_sum3_sq_evalBox3D R
    (TauCeti.PDE.w1pPartialDerivL 0 (V 2 : W1pBox))
    (TauCeti.PDE.w1pPartialDerivL 1 (V 2 : W1pBox))
    (TauCeti.PDE.w1pPartialDerivL 2 (V 2 : W1pBox))
  refine le_of_eq_of_le (congrArg₂ (· + ·) (congrArg₂ (· + ·) hV0 hV1) hV2) ?_
  have hsum := sum_w1pPartialDerivL_sq_le_norm_sq V
  simp_rw [Fin.sum_univ_three] at hsum
  have hle_op : ‖V‖ ^ 2 ≤ ‖bogovskiiOpBox‖ ^ 2 * ‖γf‖ ^ 2 := by
    rw [hV]
    exact (pow_le_pow_left₀ (norm_nonneg _) (bogovskiiOpBox.le_opNorm γf) 2).trans_eq
      (mul_pow _ _ _)
  have hc : ‖bogovskiiOpBox‖ ^ 2 ≤ bogovskiiBox3DConst := le_add_of_nonneg_right zero_le_one
  have hmul : ‖bogovskiiOpBox‖ ^ 2 * ‖γf‖ ^ 2 ≤ bogovskiiBox3DConst * ‖γf‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hγf_sq : ‖γf‖ ^ 2 = boxInt R (fun r θ z ↦ f r θ z ^ 2) := by
    rw [norm_sq_lp2_sq, integral_congr_ae (hγf.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    rw [integral_unitBox3DOpen_eq (((Lp.memLp γf).ae_eq hγf).integrable_sq),
      ← integral_shift_box3D R]
    refine intervalIntegral.integral_congr fun s _ ↦
      intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp [toEuclid3_zero, toEuclid3_one, toEuclid3_two]
  exact (hsum.trans (hle_op.trans hmul)).trans_eq (congrArg (bogovskiiBox3DConst * ·) hγf_sq)

/-- **3D shifted box Bogovskii existence, integration by parts, gradient bound, and 1D
`z`-Poincaré inequality (`\eqref{eq: divV=rur_case3}`, `\eqref{eq: DV_estimate_case3}`,
`\eqref{eq: I3_case3}`)**: on `(R - 1, R) × (0, 2π) × (0, 1)` (`R ≥ 2`), for any smooth `f`
with zero triple integral, there exist measurable `L²` velocity components `(v^r, v^θ, v^z)`
and partial derivatives satisfying 3D integration by parts against `C¹` test functions, the
uniform `L²` gradient bound with `bogovskiiBox3DConst`, and the 1D `z`-Poincaré inequalities. -/
theorem exists_bogovskii_box3D {R : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hmean : ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      f r θ z = 0) :
    ∃ (vr vθ vz dr_vr dθ_vr dz_vr dr_vθ dθ_vθ dz_vθ dr_vz dθ_vz dz_vz : ℝ → ℝ → ℝ → ℝ),
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vθ q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vθ q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vθ q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vθ q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2) ∧
      Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2) ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vθ q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vθ q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vθ q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vθ q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2 ^ 2)
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          G r θ z * f r θ z =
          -(∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
            (deriv (fun ρ ↦ G ρ θ z) r * vr r θ z +
              deriv (fun φ ↦ G r φ z) θ * vθ r θ z +
              deriv (fun ζ ↦ G r θ ζ) z * vz r θ z))) ∧
      ((∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (dr_vr r θ z ^ 2 + dθ_vr r θ z ^ 2 + dz_vr r θ z ^ 2)) +
        (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (dr_vθ r θ z ^ 2 + dθ_vθ r θ z ^ 2 + dz_vθ r θ z ^ 2)) +
        (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
          (dr_vz r θ z ^ 2 + dθ_vz r θ z ^ 2 + dz_vz r θ z ^ 2)) ≤
          bogovskiiBox3DConst *
            ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, f r θ z ^ 2) ∧
      (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, vr r θ z ^ 2 ≤
        ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, dz_vr r θ z ^ 2) ∧
      (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, vθ r θ z ^ 2 ≤
        ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, dz_vθ r θ z ^ 2) ∧
      (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, vz r θ z ^ 2 ≤
        ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, dz_vz r θ z ^ 2) := by
  have : IsFiniteMeasure μBox := isFiniteMeasure_μBox
  let gf : Euclid3 → ℝ := fun x ↦ f (R - 1 + x 0) (x 1) (x 2)
  have hgf_mem : MemLp gf 2 μBox :=
    memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
      (contDiff_shift3D hf R).continuous
  let γf : Lp ℝ 2 μBox := hgf_mem.toLp gf
  have hγf_mean : ∫ x in (unitBox3DOpen : Set Euclid3), (γf : Euclid3 → ℝ) x = 0 := by
    rw [integral_congr_ae hgf_mem.coeFn_toLp,
      integral_unitBox3DOpen_eq (hgf_mem.integrable one_le_two)]
    have heq : (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, gf (toEuclid3 ((s, θ), z))) =
        fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, f (R - 1 + s) θ z := by
      funext s; refine intervalIntegral.integral_congr fun θ _ ↦
        intervalIntegral.integral_congr fun z _ ↦ ?_
      simp [gf, toEuclid3_zero, toEuclid3_one, toEuclid3_two]
    rw [heq, integral_shift_box3D R]
    exact hmean
  let V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen := bogovskiiOpBox γf
  have hdivV : (TauCeti.PDE.sobolevDivH10L V : Euclid3 → ℝ) =ᵐ[μBox] gf := by
    rw [bogovskiiOpBox_div γf hγf_mean]; exact hgf_mem.coeFn_toLp
  refine ⟨evalBox3D R (TauCeti.W1p.value (V 0 : W1pBox)),
    evalBox3D R (TauCeti.W1p.value (V 1 : W1pBox)),
    evalBox3D R (TauCeti.W1p.value (V 2 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 2 (V 0 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 2 (V 1 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 0 (V 2 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 1 (V 2 : W1pBox)),
    evalBox3D R (TauCeti.PDE.w1pPartialDerivL 2 (V 2 : W1pBox)),
    measurable_evalBox3D R _, measurable_evalBox3D R _, measurable_evalBox3D R _,
    measurable_evalBox3D R _, measurable_evalBox3D R _, measurable_evalBox3D R _,
    measurable_evalBox3D R _, measurable_evalBox3D R _, measurable_evalBox3D R _,
    measurable_evalBox3D R _, measurable_evalBox3D R _, measurable_evalBox3D R _,
    integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _,
    integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _,
    integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _,
    integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _, integrableOn_sq_evalBox3D R _,
    fun {G} hG ↦ ibp_box3D_of_V R hf.continuous V hdivV hG,
    grad_bound_box3D_of_V R V γf rfl hgf_mem.coeFn_toLp, ?_, ?_, ?_⟩
  · change boxInt R _ ≤ boxInt R _; rw [integral_sq_evalBox3D R _, integral_sq_evalBox3D R _]
    exact norm_value_le_norm_w1pPartialDerivL_unitBox3D (V 0)
  · change boxInt R _ ≤ boxInt R _; rw [integral_sq_evalBox3D R _, integral_sq_evalBox3D R _]
    exact norm_value_le_norm_w1pPartialDerivL_unitBox3D (V 1)
  · change boxInt R _ ≤ boxInt R _; rw [integral_sq_evalBox3D R _, integral_sq_evalBox3D R _]
    exact norm_value_le_norm_w1pPartialDerivL_unitBox3D (V 2)

end Box3D

end Papers.arxiv_2212_05809
