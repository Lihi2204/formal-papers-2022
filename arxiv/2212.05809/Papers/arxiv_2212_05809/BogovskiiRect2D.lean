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

public import Papers.arxiv_2212_05809.Bogovskii
public import Papers.arxiv_2212_05809.ParametricBogovskiiSlices
public import Papers.arxiv_2212_05809.Poincare

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Shifted 2D Rectangle Bogovskii Operators and Estimates

Provides self-contained `(r, z)` iterated-integral Bogovskii divergence right-inverses,
integration-by-parts identities, `L²` gradient bounds, and 1D `z`-Poincaré inequalities on the
shifted 2D rectangle `(R - 1, R) × (0, 1)` (`R ≥ 2`), derived from `exists_bogovskii_unitSquare`,
`integral_mul_sobolevDivH10L_unitSquare`, and `bogovskii_deriv_div_and_bound_unitSquare`.

## Main declarations

* `Papers.arxiv_2212_05809.bogovskiiRect2DConst`:
  positive constant independent of `R` and the right-hand side `f`.
* `Papers.arxiv_2212_05809.exists_bogovskii_rect2D`:
  2D Bogovskii solution on `(R - 1, R) × (0, 1)` with 2D integration by parts, `L²` gradient
  bound, and 1D `z`-Poincaré inequalities (`\eqref{eq: divV=rur}`, `\eqref{eq: I3}`,
  `\eqref{eq: I3_case2}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809):
* Section 3.1 (`\eqref{eq: divV=rur}`, `\eqref{eq: I3}`) and Section 3.2 (`\eqref{eq: I3_case2}`):
  `exists_bogovskii_rect2D`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section Helpers

private abbrev Euclid2 := Euclid2P
private abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)
private abbrev μSq : Measure Euclid2 := μSqP
private abbrev μBox : Measure Euclid3 := volume.restrict (unitBox3DOpen : Set Euclid3)
private abbrev W1pSq := TauCeti.W1p volume unitSquareOpen 2
private abbrev W1pBox := TauCeti.W1p volume unitBox3DOpen 2
private abbrev rectDom := rectDomP
private abbrev boxDom := boxDomP
private abbrev rectInt := rectIntP
private abbrev boxInt := boxIntP

private lemma isFiniteMeasure_μSq : IsFiniteMeasure μSq :=
  ⟨by simpa using bornology_isBounded_unitSquareOpen.measure_lt_top⟩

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

private lemma deriv_fst2_eq_fderiv {G : ℝ → ℝ → ℝ} {a b : ℝ}
    (hG : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) (a, b)) :
    deriv (fun ρ ↦ G ρ b) a = fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) (a, b) (1, 0) := by
  have h1 : HasFDerivAt (fun ρ : ℝ ↦ ρ) (ContinuousLinearMap.id ℝ ℝ) a := hasFDerivAt_id a
  have h2 : HasFDerivAt (fun _ : ℝ ↦ b) (0 : ℝ →L[ℝ] ℝ) a := hasFDerivAt_const b a
  have hp : HasDerivAt (fun ρ : ℝ ↦ (ρ, b)) (1, 0) a := by simpa using (h1.prodMk h2).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt a hp).deriv

private lemma deriv_snd2_eq_fderiv {G : ℝ → ℝ → ℝ} {a b : ℝ}
    (hG : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) (a, b)) :
    deriv (fun ζ ↦ G a ζ) b = fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) (a, b) (0, 1) := by
  have h1 : HasFDerivAt (fun _ : ℝ ↦ a) (0 : ℝ →L[ℝ] ℝ) b := hasFDerivAt_const a b
  have h2 : HasFDerivAt (fun ζ : ℝ ↦ ζ) (ContinuousLinearMap.id ℝ ℝ) b := hasFDerivAt_id b
  have hp : HasDerivAt (fun ζ : ℝ ↦ (a, ζ)) (0, 1) b := by simpa using (h1.prodMk h2).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt b hp).deriv

private lemma deriv_snd3_eq_fderiv {G : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ}
    (hG : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c)) :
    deriv (fun φ ↦ G a φ c) b =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) ((a, b), c) ((0, 1), 0) := by
  have h1 : HasFDerivAt (fun _ : ℝ ↦ a) (0 : ℝ →L[ℝ] ℝ) b := hasFDerivAt_const a b
  have h2 : HasFDerivAt (fun φ : ℝ ↦ φ) (ContinuousLinearMap.id ℝ ℝ) b := hasFDerivAt_id b
  have h3 : HasFDerivAt (fun _ : ℝ ↦ c) (0 : ℝ →L[ℝ] ℝ) b := hasFDerivAt_const c b
  have hp : HasDerivAt (fun φ ↦ ((a, φ), c)) ((0, 1), 0) b := by
    simpa using ((h1.prodMk h2).prodMk h3).hasDerivAt
  exact (hG.hasFDerivAt.comp_hasDerivAt b hp).deriv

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
    have hmul_le : 2 * Mε * ∫ t in (0 : ℝ)..1, |deriv f t| ≤ 2 * Mε * Mε := by
      nlinarith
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

private abbrev toEuclid2 := toEuclid2P

private lemma continuous_toEuclid2 : Continuous toEuclid2 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma integrableOn_unitSquareOpen_iff {h : Euclid2 → ℝ} :
    IntegrableOn h (unitSquareOpen : Set Euclid2) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ h (toEuclid2 p)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume :=
  integrableOn_unitSquareOpen_iffP

private lemma integral_unitSquareOpen_eq {h : Euclid2 → ℝ}
    (hh : IntegrableOn h (unitSquareOpen : Set Euclid2) volume) :
    (∫ x in (unitSquareOpen : Set Euclid2), h x) =
      ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, h (toEuclid2 (s, z)) :=
  integral_unitSquareOpen_eqP hh

private lemma integral_shift_rect2D (R : ℝ) {g : ℝ → ℝ → ℝ} :
    (∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (R - 1 + s) z) = rectInt R g := by
  dsimp only [rectInt]
  rw [rectIntP_def]
  simpa [sub_add_cancel] using intervalIntegral.integral_comp_add_left
    (fun r ↦ ∫ z in (0 : ℝ)..1, g r z) (R - 1) (a := 0) (b := 1)

private lemma integrableOn_shift_rect2D_iff (R : ℝ) {g : ℝ → ℝ → ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ g (R - 1 + p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDom R) volume := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addLeft (R - 1)).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) (R - 1)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hpre : e ⁻¹' rectDom R = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    change (R - 1 + p.1, p.2) ∈ rectDom R ↔ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    simp only [mem_prod, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩,
      fun h ↦ ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩⟩
  rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding (s := rectDom R), hpre]; rfl

private lemma norm_value_le_norm_w1pPartialDerivL_unitSquare
    (w : TauCeti.W1p0 volume unitSquareOpen 2) :
    ‖TauCeti.W1p.value (w : W1pSq)‖ ^ 2 ≤ ‖TauCeti.PDE.w1pPartialDerivL 1 (w : W1pSq)‖ ^ 2 := by
  refine norm_value_le_norm_w1pPartialDerivL_of_mem_w1p0 1 (fun φ ↦ ?_) w
  have hcontR_x : Continuous (fun x : Euclid2 ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid2 → ℝ)
        (x + (ζ - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (x 1) ^ 2) := by
    refine (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous fun _ : Euclid2 ↦
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).pow 2).congr fun x ↦ ?_
    dsimp only [Pi.pow_apply]
    have hshift : (fun ζ : ℝ ↦ (φ : Euclid2 → ℝ)
        (x + (ζ - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun ζ : ℝ ↦ (fun t : ℝ ↦ (φ : Euclid2 → ℝ)
          (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (ζ + (-x 1)) :=
      funext fun ζ ↦ by simp [sub_eq_add_neg]
    have hline_diff : Differentiable ℝ (fun t : ℝ ↦ (φ : Euclid2 → ℝ)
        (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
      (φ.contDiff.differentiable (by simp)).comp
        ((differentiable_const _).add (differentiable_id.smul_const _))
    rw [hshift, deriv_add_const_eq hline_diff (-x 1) (x 1), add_neg_cancel,
      deriv_line_eq_fderiv ((φ.contDiff.differentiable (by simp)) x)]
  have hintL : IntegrableOn (fun x : Euclid2 ↦ (φ : Euclid2 → ℝ) x ^ 2)
      (unitSquareOpen : Set Euclid2) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      φ.continuous).integrable_sq
  have : IsFiniteMeasure μSq := isFiniteMeasure_μSq
  have hintR : IntegrableOn (fun x : Euclid2 ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid2 → ℝ)
        (x + (ζ - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (x 1) ^ 2)
      (unitSquareOpen : Set Euclid2) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      hcontR_x).integrable one_le_two
  rw [integral_unitSquareOpen_eq hintL, integral_unitSquareOpen_eq hintR]
  have hcontR : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun ζ : ℝ ↦ (φ : Euclid2 → ℝ) (toEuclid2 p +
        (ζ - toEuclid2 p 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (toEuclid2 p 1) ^ 2) :=
    hcontR_x.comp continuous_toEuclid2
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_int01 ((φ.continuous.comp continuous_toEuclid2).pow 2)).intervalIntegrable 0 1)
    ((continuous_int01 hcontR).intervalIntegrable 0 1) fun s _ ↦ ?_
  have hs0 : toEuclid2 (s, 0) ∉ (unitSquareOpen : Set Euclid2) := by
    change ¬ (toEuclid2 (s, 0) ∈ (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))))
    rw [mem_unitSquareOpen_iff]; simp [toEuclid2, toEuclid2P_zero, toEuclid2P_one]
  have haff : ContDiff ℝ ∞ (fun ζ : ℝ ↦ toEuclid2 (s, ζ)) := by
    have hlin : (fun ζ : ℝ ↦ toEuclid2 (s, ζ)) =
        fun ζ ↦ toEuclid2 (s, 0) + ζ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext ζ; ext i; fin_cases i <;> simp [toEuclid2, toEuclid2P_def, EuclideanSpace.single]
    rw [hlin]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have h1d := poincare_interval_zero_left (φ.contDiff.comp haff) (φ.zero_on_compl hs0)
  refine h1d.trans_eq ?_
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  congr 2
  funext ζ
  dsimp only [Function.comp_apply]
  congr 1; ext i; fin_cases i <;> simp [toEuclid2, toEuclid2P_def, EuclideanSpace.single]

end Helpers

section IntegrabilityHelpers

/-- Any measurable function on `ℝ × ℝ` whose square is integrable on `[R - 1, R] × [0, 1]` is
itself integrable on `[R - 1, R] × [0, 1]`. -/
theorem integrableOn_of_integrableOn_sq_rect2D (R : ℝ) {g : ℝ → ℝ → ℝ}
    (hmeas : Measurable (fun q : ℝ × ℝ ↦ g q.1 q.2))
    (hsq : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2 ^ 2)
      (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2)
      (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact ((isCompact_Icc (a := R - 1) (b := R)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).measure_lt_top⟩
  exact memLp_one_iff_integrable.1
    (((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hsq).mono_exponent one_le_two)

/-- Pointwise product of two measurable `L²`-integrable functions on `[R - 1, R] × [0, 1]` is
integrable on `[R - 1, R] × [0, 1]`. -/
theorem integrableOn_mul_of_integrableOn_sq_rect2D (R : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hm₁ : Measurable (fun q : ℝ × ℝ ↦ g₁ q.1 q.2))
    (hm₂ : Measurable (fun q : ℝ × ℝ ↦ g₂ q.1 q.2))
    (hsq₁ : IntegrableOn (fun q : ℝ × ℝ ↦ g₁ q.1 q.2 ^ 2)
      (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume)
    (hsq₂ : IntegrableOn (fun q : ℝ × ℝ ↦ g₂ q.1 q.2 ^ 2)
      (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g₁ q.1 q.2 * g₂ q.1 q.2)
      (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  refine ((hsq₁.add hsq₂).const_mul (1 / 2 : ℝ)).mono'
    ((hm₁.mul hm₂).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hsq : 0 ≤ |g₁ x.1 x.2| ^ 2 - 2 * (|g₁ x.1 x.2| * |g₂ x.1 x.2|) + |g₂ x.1 x.2| ^ 2 := by
    nlinarith [sq_nonneg (|g₁ x.1 x.2| - |g₂ x.1 x.2|)]
  rw [sq_abs, sq_abs] at hsq
  change |g₁ x.1 x.2| * |g₂ x.1 x.2| ≤ 1 / 2 * (g₁ x.1 x.2 ^ 2 + g₂ x.1 x.2 ^ 2)
  linarith

/-- Fubini interval-integrability consequences of `IntegrableOn` on `[R - 1, R] × [0, 1]`. -/
theorem intervalIntegrable_rect2D (R : ℝ) {h : ℝ → ℝ → ℝ}
    (hint : IntegrableOn (fun q : ℝ × ℝ ↦ h q.1 q.2)
      (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    IntervalIntegrable (fun r ↦ ∫ z in (0 : ℝ)..1, h r z) volume (R - 1) R ∧
      ∀ᵐ r ∂volume.restrict (Set.Icc (R - 1) R), IntervalIntegrable (fun z ↦ h r z) volume 0 1 := by
  have hint_ioc : Integrable (fun q : ℝ × ℝ ↦ h q.1 q.2)
      ((volume.restrict (Ioc (R - 1) R)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hint.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have heq : (fun r ↦ ∫ z in (0 : ℝ)..1, h r z) = fun r ↦ ∫ z in Ioc (0 : ℝ) 1, h r z :=
      funext fun r ↦ intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact hint_ioc.integral_prod_left
  · have hres : volume.restrict (Set.Icc (R - 1) R) = volume.restrict (Set.Ioc (R - 1) R) := by
      rw [← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]
    rw [hres]
    filter_upwards [hint_ioc.prod_right_ae] with r hr
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]

/-- Any measurable function on `(ℝ × ℝ) × ℝ` whose square is integrable on
`([R - 1, R] × [0, 2π]) × [0, 1]` is integrable there. -/
theorem integrableOn_of_integrableOn_sq_box3D (R : ℝ) {g : ℝ → ℝ → ℝ → ℝ}
    (hmeas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2))
    (hsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2 ^ 2)
      ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)
      ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure
      (volume.restrict
        ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (((isCompact_Icc (a := R - 1) (b := R)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).measure_lt_top⟩
  exact memLp_one_iff_integrable.1
    (((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hsq).mono_exponent one_le_two)

/-- Pointwise product of two measurable `L²`-integrable functions on
`([R - 1, R] × [0, 2π]) × [0, 1]` is integrable there. -/
theorem integrableOn_mul_of_integrableOn_sq_box3D (R : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hm₁ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2))
    (hm₂ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2))
    (hsq₁ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2 ^ 2)
      ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume)
    (hsq₂ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2 ^ 2)
      ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2 * g₂ q.1.1 q.1.2 q.2)
      ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  refine ((hsq₁.add hsq₂).const_mul (1 / 2 : ℝ)).mono'
    ((hm₁.mul hm₂).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hsq : 0 ≤ |g₁ x.1.1 x.1.2 x.2| ^ 2 - 2 * (|g₁ x.1.1 x.1.2 x.2| * |g₂ x.1.1 x.1.2 x.2|) +
      |g₂ x.1.1 x.1.2 x.2| ^ 2 := by
    nlinarith [sq_nonneg (|g₁ x.1.1 x.1.2 x.2| - |g₂ x.1.1 x.1.2 x.2|)]
  rw [sq_abs, sq_abs] at hsq
  change |g₁ x.1.1 x.1.2 x.2| * |g₂ x.1.1 x.1.2 x.2| ≤
    1 / 2 * (g₁ x.1.1 x.1.2 x.2 ^ 2 + g₂ x.1.1 x.1.2 x.2 ^ 2)
  linarith

/-- Fubini interval-integrability of the outer `r`-integral from `IntegrableOn` on
`([R - 1, R] × [0, 2π]) × [0, 1]`. -/
theorem intervalIntegrable_box3D (R : ℝ) {h : ℝ → ℝ → ℝ → ℝ}
    (hint : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)
      ((Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) 1) volume) :
    IntervalIntegrable (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, h r θ z)
      volume (R - 1) R := by
  have hint_ioc : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)
      (((volume.restrict (Ioc (R - 1) R)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hint.mono_set
      (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  have heq : (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, h r θ z) =
      fun r ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫ z in Ioc (0 : ℝ) 1, h r θ z :=
    funext fun r ↦ by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦
        intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  exact hint_ioc.integral_prod_left.integral_prod_left

end IntegrabilityHelpers

section Rect2D

private def bogovskiiOpSq : Lp ℝ 2 μSq →L[ℝ] TauCeti.PDE.SobolevH10Vec unitSquareOpen :=
  Classical.choose exists_bogovskii_unitSquare

private lemma bogovskiiOpSq_div (g : Lp ℝ 2 μSq)
    (hmean : ∫ x in (unitSquareOpen : Set Euclid2), (g : Euclid2 → ℝ) x = 0) :
    TauCeti.PDE.sobolevDivH10L (bogovskiiOpSq g) = g :=
  Classical.choose_spec exists_bogovskii_unitSquare g hmean

/-- Universal Bogovskii constant on `(R - 1, R) × (0, 1)`, independent of `R` and `f`. -/
def bogovskiiRect2DConst : ℝ :=
  ‖Classical.choose exists_bogovskii_unitSquare‖ ^ 2 + 1

/-- Definitional characterization of `bogovskiiRect2DConst`. -/
theorem bogovskiiRect2DConst_def :
    bogovskiiRect2DConst = ‖Classical.choose exists_bogovskii_unitSquare‖ ^ 2 + 1 :=
  rfl

/-- `bogovskiiRect2DConst` is strictly positive. -/
theorem bogovskiiRect2DConst_pos : 0 < bogovskiiRect2DConst := by
  rw [bogovskiiRect2DConst_def]; positivity

private def evalRect2D (R : ℝ) (u : Lp ℝ 2 μSq) (r z : ℝ) : ℝ :=
  (u : Euclid2 → ℝ) (toEuclid2 (r - (R - 1), z))

private lemma measurable_evalRect2D (R : ℝ) (u : Lp ℝ 2 μSq) :
    Measurable (fun q : ℝ × ℝ ↦ evalRect2D R u q.1 q.2) :=
  (Lp.stronglyMeasurable u).measurable.comp (measurableEmbedding_toEuclid2P.measurable.comp
    ((measurable_fst.sub measurable_const).prodMk measurable_snd))

private lemma integrableOn_sq_evalRect2D (R : ℝ) (u : Lp ℝ 2 μSq) :
    IntegrableOn (fun q : ℝ × ℝ ↦ evalRect2D R u q.1 q.2 ^ 2) (rectDom R) volume := by
  rw [← integrableOn_shift_rect2D_iff R (g := fun r z ↦ evalRect2D R u r z ^ 2)]
  have heq : (fun p : ℝ × ℝ ↦ evalRect2D R u (R - 1 + p.1) p.2 ^ 2) =
      fun p : ℝ × ℝ ↦ (u : Euclid2 → ℝ) (toEuclid2 p) ^ 2 := by funext p; simp [evalRect2D]
  rw [heq, ← integrableOn_unitSquareOpen_iff (h := fun x : Euclid2 ↦ (u : Euclid2 → ℝ) x ^ 2)]
  exact (Lp.memLp u).integrable_sq

private lemma integral_sq_evalRect2D (R : ℝ) (u : Lp ℝ 2 μSq) :
    rectInt R (fun r z ↦ evalRect2D R u r z ^ 2) = ‖u‖ ^ 2 := by
  rw [← integral_shift_rect2D R]
  have heq : ∀ s z, evalRect2D R u (R - 1 + s) z ^ 2 = (u : Euclid2 → ℝ) (toEuclid2 (s, z)) ^ 2 :=
    fun s z ↦ by simp [evalRect2D]
  simp_rw [heq]
  rw [← integral_unitSquareOpen_eq (Lp.memLp u).integrable_sq, norm_sq_lp2_sq]

private lemma contDiff_shift2D {k : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ k (fun q : ℝ × ℝ ↦ f q.1 q.2)) (R : ℝ) :
    ContDiff ℝ k (fun x : Euclid2 ↦ f (R - 1 + x 0) (x 1)) :=
  hf.comp ((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma fderiv_shift2D_single {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2))
    (R : ℝ) (x : Euclid2) (i : Fin 2) :
    fderiv ℝ (fun y : Euclid2 ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0)
      else deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1) := by
  rw [← deriv_line_eq_fderiv (((contDiff_shift2D hG R).differentiable one_ne_zero) x)]
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    have hd : Differentiable ℝ (fun ρ : ℝ ↦ G ρ (x 1)) :=
      (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
        fun t ↦ G (R - 1 + x 0 + t) (x 1) := by funext t; simp [EuclideanSpace.single, add_assoc]
    rw [heqfn, deriv_zero_add_const hd]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    have hd : Differentiable ℝ (fun ζ : ℝ ↦ G (R - 1 + x 0) ζ) :=
      (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
        fun t ↦ G (R - 1 + x 0) (x 1 + t) := by funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_const hd]

private lemma fderiv_shift2D_single0 {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2))
    (R : ℝ) (x : Euclid2) :
    fderiv ℝ (fun y : Euclid2 ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single (0 : Fin 2) 1) =
      deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0) := by
  simpa using fderiv_shift2D_single hG R x 0

private lemma fderiv_shift2D_single1 {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2))
    (R : ℝ) (x : Euclid2) :
    fderiv ℝ (fun y : Euclid2 ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single (1 : Fin 2) 1) =
      deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1) := by
  simpa using fderiv_shift2D_single hG R x 1

private lemma continuous_deriv_fst2 {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun ρ ↦ G ρ q.2) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun ρ ↦ G ρ q.2) q.1) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) q (1, 0) :=
    funext fun q ↦ deriv_fst2_eq_fderiv ((hG.differentiable one_ne_zero) q)
  rw [heq]; exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd2 {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun ζ ↦ G q.1 ζ) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun ζ ↦ G q.1 ζ) q.2) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) q (0, 1) :=
    funext fun q ↦ deriv_snd2_eq_fderiv ((hG.differentiable one_ne_zero) q)
  rw [heq]; exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrableOn_cont_mul_meas_rect2D (R : ℝ) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hc₁ : Continuous (fun q : ℝ × ℝ ↦ g₁ q.1 q.2))
    (hm₂ : Measurable (fun q : ℝ × ℝ ↦ g₂ q.1 q.2))
    (hsq₂ : IntegrableOn (fun q : ℝ × ℝ ↦ g₂ q.1 q.2 ^ 2) (rectDom R) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g₁ q.1 q.2 * g₂ q.1 q.2) (rectDom R) volume :=
  integrableOn_mul_of_integrableOn_sq_rect2D R hc₁.measurable hm₂
    ((hc₁.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hsq₂

private lemma ibp_rect2D_of_V (R : ℝ) {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (fun q : ℝ × ℝ ↦ f q.1 q.2))
    (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen)
    (hdiv : (TauCeti.PDE.sobolevDivH10L V : Euclid2 → ℝ) =ᵐ[μSq]
      fun x : Euclid2 ↦ f (R - 1 + x 0) (x 1))
    {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) :
    rectInt R (fun r z ↦ G r z * f r z) =
      -(rectInt R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * evalRect2D R (TauCeti.W1p.value (V 0 : W1pSq)) r z +
        deriv (fun ζ ↦ G r ζ) z * evalRect2D R (TauCeti.W1p.value (V 1 : W1pSq)) r z)) := by
  have hibp := integral_mul_sobolevDivH10L_unitSquare (contDiff_shift2D hG R) V
  have hL : rectInt R (fun r z ↦ G r z * f r z) =
      ∫ x in (unitSquareOpen : Set Euclid2),
        G (R - 1 + x 0) (x 1) * (TauCeti.PDE.sobolevDivH10L V : Euclid2 → ℝ) x := by
    dsimp only [rectInt]
    rw [rectIntP_eq_unitSquareOpen R (fun r z ↦ G r z * f r z)
      ((hG.continuous.mul hf_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))]
    exact integral_congr_ae (hdiv.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hint : ∀ i : Fin 2, IntegrableOn (fun x : Euclid2 ↦
      fderiv ℝ (fun y : Euclid2 ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) *
        TauCeti.W1p.value (V i : W1pSq) x) (unitSquareOpen : Set Euclid2) volume := fun i ↦
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      (((contDiff_shift2D hG R).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_mul (Lp.memLp _)
  have hsum := integral_add (hint 0) (hint 1)
  dsimp only at hsum
  have hR_int : IntegrableOn (fun q : ℝ × ℝ ↦
      deriv (fun ρ ↦ G ρ q.2) q.1 * evalRect2D R (TauCeti.W1p.value (V 0 : W1pSq)) q.1 q.2 +
      deriv (fun ζ ↦ G q.1 ζ) q.2 * evalRect2D R (TauCeti.W1p.value (V 1 : W1pSq)) q.1 q.2)
      (rectDom R) volume :=
    (integrableOn_cont_mul_meas_rect2D R
      (g₁ := fun r z ↦ deriv (fun ρ ↦ G ρ z) r)
      (g₂ := evalRect2D R (TauCeti.W1p.value (V 0 : W1pSq)))
      (continuous_deriv_fst2 hG)
      (measurable_evalRect2D R _) (integrableOn_sq_evalRect2D R _)).add
    (integrableOn_cont_mul_meas_rect2D R
      (g₁ := fun r z ↦ deriv (fun ζ ↦ G r ζ) z)
      (g₂ := evalRect2D R (TauCeti.W1p.value (V 1 : W1pSq)))
      (continuous_deriv_snd2 hG)
      (measurable_evalRect2D R _) (integrableOn_sq_evalRect2D R _))
  have hR : (∫ x in (unitSquareOpen : Set Euclid2),
      (fderiv ℝ (fun y : Euclid2 ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single (0 : Fin 2) 1) *
          TauCeti.W1p.value (V 0 : W1pSq) x +
        fderiv ℝ (fun y : Euclid2 ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single (1 : Fin 2) 1) *
          TauCeti.W1p.value (V 1 : W1pSq) x)) =
      rectInt R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * evalRect2D R (TauCeti.W1p.value (V 0 : W1pSq)) r z +
        deriv (fun ζ ↦ G r ζ) z * evalRect2D R (TauCeti.W1p.value (V 1 : W1pSq)) r z) := by
    dsimp only [rectInt]
    rw [rectIntP_eq_unitSquareOpen R _ hR_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx : toEuclid2 (x 0, x 1) = x := by ext i; fin_cases i <;> rfl
    simp only [evalRect2D, add_sub_cancel_left, hx,
      fderiv_shift2D_single0 hG R x, fderiv_shift2D_single1 hG R x]
  rw [hL, hibp, Fin.sum_univ_two, ← hsum, hR]

private lemma grad_bound_rect2D_of_V (R : ℝ) {f : ℝ → ℝ → ℝ}
    (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen) (γf : Lp ℝ 2 μSq)
    (hV : V = bogovskiiOpSq γf)
    (hγf : (γf : Euclid2 → ℝ) =ᵐ[μSq] fun x : Euclid2 ↦ f (R - 1 + x 0) (x 1)) :
    rectInt R (fun r z ↦ evalRect2D R (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSq)) r z ^ 2) +
    rectInt R (fun r z ↦ evalRect2D R (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSq)) r z ^ 2) ≤
      bogovskiiRect2DConst * rectInt R (fun r z ↦ f r z ^ 2) := by
  rw [integral_sq_evalRect2D R _, integral_sq_evalRect2D R _]
  have hsum := sum_w1pPartialDerivL_sq_le_norm_sq V
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  have h1 : ‖TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSq)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSq)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg ‖TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pSq)‖,
      sq_nonneg ‖TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pSq)‖]
  have h2 : ‖V‖ ^ 2 ≤ ‖bogovskiiOpSq‖ ^ 2 * ‖γf‖ ^ 2 := by
    rw [hV]; exact (pow_le_pow_left₀ (norm_nonneg _) (bogovskiiOpSq.le_opNorm γf) 2).trans_eq
      (mul_pow _ _ _)
  have h3 : ‖γf‖ ^ 2 = rectInt R (fun r z ↦ f r z ^ 2) := by
    rw [norm_sq_lp2_sq, integral_congr_ae (hγf.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    rw [integral_unitSquareOpen_eq (((Lp.memLp γf).ae_eq hγf).integrable_sq),
      ← integral_shift_rect2D R]
    refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp [toEuclid2, toEuclid2P_zero, toEuclid2P_one]
  rw [h3] at h2
  have hnn : 0 ≤ rectInt R (fun r z ↦ f r z ^ 2) := by rw [← h3]; exact sq_nonneg _
  have hc : ‖bogovskiiOpSq‖ ^ 2 ≤ bogovskiiRect2DConst := by
    change ‖bogovskiiOpSq‖ ^ 2 ≤ ‖bogovskiiOpSq‖ ^ 2 + 1; linarith
  have h4 := mul_le_mul_of_nonneg_right hc hnn
  linarith

/-- **2D shifted rectangle Bogovskii existence, integration by parts, gradient bound, and 1D
`z`-Poincaré inequality (`\eqref{eq: divV=rur}`, `\eqref{eq: I3}`, `\eqref{eq: I3_case2}`)**:
on `(R - 1, R) × (0, 1)` (`R ≥ 2`), for any smooth `f` with `∫_0^1 f(r, z) dz = 0` on
`[R - 1, R]`, there exist measurable `L²` functions `(v^r, v^z)` and `(∂_z v^r, ∂_z v^z)`
satisfying 2D integration by parts against `C¹` test functions, the uniform `L²` gradient bound
with `bogovskiiRect2DConst`, and the 1D `z`-Poincaré inequalities. -/
theorem exists_bogovskii_rect2D {R : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 q.2))
    (hmean : ∀ r ∈ Set.Icc (R - 1) R, ∫ z in (0 : ℝ)..1, f r z = 0) :
    ∃ (vr vz dz_vr dz_vz : ℝ → ℝ → ℝ),
      Measurable (fun q : ℝ × ℝ ↦ vr q.1 q.2) ∧ Measurable (fun q : ℝ × ℝ ↦ vz q.1 q.2) ∧
      Measurable (fun q : ℝ × ℝ ↦ dz_vr q.1 q.2) ∧ Measurable (fun q : ℝ × ℝ ↦ dz_vz q.1 q.2) ∧
      IntegrableOn (fun q : ℝ × ℝ ↦ vr q.1 q.2 ^ 2)
        (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : ℝ × ℝ ↦ vz q.1 q.2 ^ 2)
        (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : ℝ × ℝ ↦ dz_vr q.1 q.2 ^ 2)
        (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      IntegrableOn (fun q : ℝ × ℝ ↦ dz_vz q.1 q.2 ^ 2)
        (Set.Icc (R - 1) R ×ˢ Set.Icc (0 : ℝ) 1) volume ∧
      (∀ {G : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2) →
        ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, G r z * f r z =
          -(∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1,
            (deriv (fun ρ ↦ G ρ z) r * vr r z + deriv (fun ζ ↦ G r ζ) z * vz r z))) ∧
      ((∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, dz_vr r z ^ 2) +
        (∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, dz_vz r z ^ 2) ≤
          bogovskiiRect2DConst * ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, f r z ^ 2) ∧
      (∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, vr r z ^ 2 ≤
        ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, dz_vr r z ^ 2) ∧
      (∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, vz r z ^ 2 ≤
        ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, dz_vz r z ^ 2) := by
  have : IsFiniteMeasure μSq := isFiniteMeasure_μSq
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let gf : Euclid2 → ℝ := fun x ↦ f (R - 1 + x 0) (x 1)
  have hgf_mem : MemLp gf 2 μSq :=
    memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      (contDiff_shift2D hf R).continuous
  let γf : Lp ℝ 2 μSq := hgf_mem.toLp gf
  have hγf_mean : ∫ x in (unitSquareOpen : Set Euclid2), (γf : Euclid2 → ℝ) x = 0 := by
    rw [integral_congr_ae hgf_mem.coeFn_toLp,
      integral_unitSquareOpen_eq (hgf_mem.integrable one_le_two)]
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..1, gf (toEuclid2 (s, z)) = 0 := fun s hs ↦ by
      simpa [gf, toEuclid2, toEuclid2P_zero, toEuclid2P_one] using
        hmean (R - 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [intervalIntegral.integral_congr (fun s hs ↦ hzero s (uIcc_of_le h01 ▸ hs)),
      intervalIntegral.integral_zero]
  let V : TauCeti.PDE.SobolevH10Vec unitSquareOpen := bogovskiiOpSq γf
  have hdiv : (TauCeti.PDE.sobolevDivH10L V : Euclid2 → ℝ) =ᵐ[μSq] gf := by
    rw [bogovskiiOpSq_div γf hγf_mean]; exact hgf_mem.coeFn_toLp
  refine ⟨evalRect2D R (TauCeti.W1p.value (V 0 : W1pSq)),
    evalRect2D R (TauCeti.W1p.value (V 1 : W1pSq)),
    evalRect2D R (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSq)),
    evalRect2D R (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSq)),
    measurable_evalRect2D R _, measurable_evalRect2D R _,
    measurable_evalRect2D R _, measurable_evalRect2D R _,
    integrableOn_sq_evalRect2D R _, integrableOn_sq_evalRect2D R _,
    integrableOn_sq_evalRect2D R _, integrableOn_sq_evalRect2D R _,
    fun {G} hG ↦ ibp_rect2D_of_V R hf.continuous V hdiv hG, ?_, ?_, ?_⟩
  · change rectInt R _ + rectInt R _ ≤ bogovskiiRect2DConst * rectInt R _
    exact grad_bound_rect2D_of_V R V γf rfl hgf_mem.coeFn_toLp
  · change rectInt R _ ≤ rectInt R _
    rw [integral_sq_evalRect2D R _, integral_sq_evalRect2D R _]
    exact norm_value_le_norm_w1pPartialDerivL_unitSquare (V 0)
  · change rectInt R _ ≤ rectInt R _
    rw [integral_sq_evalRect2D R _, integral_sq_evalRect2D R _]
    exact norm_value_le_norm_w1pPartialDerivL_unitSquare (V 1)

end Rect2D

end Papers.arxiv_2212_05809
