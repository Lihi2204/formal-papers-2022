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

public import Papers.arxiv_2212_05809.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Axial Periodicity of Pressure for Steady MHD and Hall--MHD Solutions

Formalizes the axial periodicity argument in Section 3 (line 293) of `arXiv:2212.05809`:
for any smooth bounded `x₃`-periodic solution `(u, b, p)` to `\eqref{eq: MHD_Hall-MHD}`,
`∇p` is `1`-periodic in `x₃`, hence `p(x₁, x₂, x₃ + 1) - p(x₁, x₂, x₃) = c` is constant;
testing the divergence identity `∂₃ p = ∑ᵢ ∂ᵢ (∂ᵢ u³ - uⁱ u³ + bⁱ b³)` against a scaled bump
cutoff `ψ(x₁/R) ψ(x₂/R)` over `[0, 1] × [-R, R]²` yields `|c| R² I₀² ≤ K R` for all `R ≥ 1`,
forcing `c = 0` and `IsPeriodicInZ p`.

## Main declarations

* `Papers.arxiv_2212_05809.isPeriodicInZ_pressure_of_solution`:
  any smooth bounded periodic solution `(u, b, p)` to `\eqref{eq: MHD_Hall-MHD}` has
  `IsPeriodicInZ p`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3,
lines 293--294: `isPeriodicInZ_pressure_of_solution`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Real Topology

section PressurePeriodicity

private def zShift (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + vec3 0 0 1

private lemma zShift_vec3 (x₁ x₂ x₃ : ℝ) :
    zShift (vec3 x₁ x₂ x₃) = vec3 x₁ x₂ (x₃ + 1) := by
  rw [zShift, vec3_add, add_zero, add_zero]

private lemma zShift_eq_vec3 (x : EuclideanSpace ℝ (Fin 3)) :
    zShift x = vec3 (x 0) (x 1) (x 2 + 1) := by
  conv_lhs => rw [← vec3_eta x, zShift_vec3]

private lemma hasFDerivAt_zShift (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt zShift (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
  (hasFDerivAt_id x).add_const (vec3 0 0 1)

private lemma isPeriodicInZ_partialDeriv {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsPeriodicInZ f) (i : Fin 3) :
    IsPeriodicInZ (partialDeriv i f) := by
  have hcomp : f ∘ zShift = f := by
    ext x
    rw [Function.comp_apply, zShift_eq_vec3, hf, vec3_eta]
  intro x₁ x₂ x₃
  calc partialDeriv i f (vec3 x₁ x₂ (x₃ + 1))
      = partialDeriv i f (zShift (vec3 x₁ x₂ x₃)) := by rw [zShift_vec3]
    _ = fderiv ℝ f (zShift (vec3 x₁ x₂ x₃)) (EuclideanSpace.single i 1) := rfl
    _ = ((fderiv ℝ f (zShift (vec3 x₁ x₂ x₃))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace.single i 1) := by simp
    _ = fderiv ℝ (f ∘ zShift) (vec3 x₁ x₂ x₃) (EuclideanSpace.single i 1) := by
        rw [← (HasFDerivAt.comp (vec3 x₁ x₂ x₃) (hf_diff _).hasFDerivAt
          (hasFDerivAt_zShift _)).fderiv]
    _ = partialDeriv i f (vec3 x₁ x₂ x₃) := by rw [hcomp]; rfl

private lemma isPeriodicInZ_vecPartialDeriv
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_diff : Differentiable ℝ u) (hu : IsPeriodicInZ u) (i : Fin 3) :
    IsPeriodicInZ (vecPartialDeriv i u) := by
  have hcomp : u ∘ zShift = u := by
    ext x
    rw [Function.comp_apply, zShift_eq_vec3, hu, vec3_eta]
  intro x₁ x₂ x₃
  calc vecPartialDeriv i u (vec3 x₁ x₂ (x₃ + 1))
      = vecPartialDeriv i u (zShift (vec3 x₁ x₂ x₃)) := by rw [zShift_vec3]
    _ = fderiv ℝ u (zShift (vec3 x₁ x₂ x₃)) (EuclideanSpace.single i 1) := rfl
    _ = ((fderiv ℝ u (zShift (vec3 x₁ x₂ x₃))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace.single i 1) := by simp
    _ = fderiv ℝ (u ∘ zShift) (vec3 x₁ x₂ x₃) (EuclideanSpace.single i 1) := by
        rw [← (HasFDerivAt.comp (vec3 x₁ x₂ x₃) (hu_diff _).hasFDerivAt
          (hasFDerivAt_zShift _)).fderiv]
    _ = vecPartialDeriv i u (vec3 x₁ x₂ x₃) := by rw [hcomp]; rfl

private lemma contDiff_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ u y j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.contDiff.comp hu

private lemma isPeriodicInZ_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : IsPeriodicInZ u) (j : Fin 3) : IsPeriodicInZ (fun y ↦ u y j) :=
  fun x₁ x₂ x₃ ↦ congrFun (congrArg WithLp.ofLp (hu x₁ x₂ x₃)) j

private lemma isPeriodicInZ_laplacian3 {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_per : IsPeriodicInZ f) :
    IsPeriodicInZ (laplacian3 f) := by
  intro x₁ x₂ x₃
  simp only [laplacian3_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h2 : Differentiable ℝ (partialDeriv i f) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  exact isPeriodicInZ_partialDeriv h2 (isPeriodicInZ_partialDeriv h1 hf_per i) i x₁ x₂ x₃

private lemma isPeriodicInZ_convective3
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hu_per : IsPeriodicInZ u) (hv_per : IsPeriodicInZ v) :
    IsPeriodicInZ (convective3 u v) := by
  intro x₁ x₂ x₃
  simp only [convective3_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : u (vec3 x₁ x₂ (x₃ + 1)) i = u (vec3 x₁ x₂ x₃) i :=
    isPeriodicInZ_coord hu_per i x₁ x₂ x₃
  have h2 := isPeriodicInZ_vecPartialDeriv (hv.differentiable (by simp)) hv_per i x₁ x₂ x₃
  rw [h1, h2]

private lemma isPeriodicInZ_gradient3_pressure {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p) :
    IsPeriodicInZ (gradient3 p) := by
  rcases hsol with ⟨hu, hb, _, _, _, hu_per, hb_per, hmom, _, _⟩
  have hgp : ∀ x, gradient3 p x =
      vecLaplacian3 u x + convective3 b b x - convective3 u u x := by
    intro x
    rw [← sub_eq_zero]
    convert hmom x using 1
    abel
  intro x₁ x₂ x₃
  rw [hgp, hgp]
  have hlap : vecLaplacian3 u (vec3 x₁ x₂ (x₃ + 1)) = vecLaplacian3 u (vec3 x₁ x₂ x₃) := by
    simp only [vecLaplacian3_def]
    congr 1 <;>
      exact isPeriodicInZ_laplacian3 (contDiff_coord hu _) (isPeriodicInZ_coord hu_per _) x₁ x₂ x₃
  rw [hlap, isPeriodicInZ_convective3 hb hb_per hb_per x₁ x₂ x₃,
    isPeriodicInZ_convective3 hu hu_per hu_per x₁ x₂ x₃]

private lemma pressure_z_diff_const {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p) :
    ∃ c : ℝ, ∀ x₁ x₂ x₃ : ℝ, p (vec3 x₁ x₂ (x₃ + 1)) - p (vec3 x₁ x₂ x₃) = c := by
  have hgp := isPeriodicInZ_gradient3_pressure hsol
  rcases hsol with ⟨_, _, hp, _, _, _, _, _, _, _⟩
  have hp_diff : Differentiable ℝ p := hp.differentiable (by simp)
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ p (zShift x) - p x
  have hq_diff : Differentiable ℝ q :=
    (hp_diff.comp (fun x ↦ (hasFDerivAt_zShift x).differentiableAt)).sub hp_diff
  have hq_fderiv : ∀ x, fderiv ℝ q x = 0 := by
    intro x
    ext v
    have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hpd : fderiv ℝ q x (EuclideanSpace.single i 1) =
        partialDeriv i p (zShift x) - partialDeriv i p x := by
      have h1 : HasFDerivAt (fun y ↦ p (zShift y)) (fderiv ℝ p (zShift x)) x :=
        (hp_diff (zShift x)).hasFDerivAt.comp x (hasFDerivAt_zShift x)
      have h2 := (h1.sub (hp_diff x).hasFDerivAt).fderiv
      change (fderiv ℝ ((fun y ↦ p (zShift y)) - p) x) (EuclideanSpace.single i 1) = _
      rw [h2]
      rfl
    have hgi : partialDeriv i p (zShift x) = partialDeriv i p x := by
      have hper_i := congrFun (congrArg WithLp.ofLp (hgp (x 0) (x 1) (x 2))) i
      have hvec : zShift x = vec3 (x 0) (x 1) (x 2 + 1) := zShift_eq_vec3 x
      rw [hvec, ← vec3_eta x]
      fin_cases i <;> simpa [gradient3_def] using hper_i
    rw [hpd, hgi, sub_self, mul_zero]
  have hconst := is_const_of_fderiv_eq_zero hq_diff hq_fderiv
  refine ⟨q (vec3 0 0 0), fun x₁ x₂ x₃ ↦ ?_⟩
  have h := hconst (vec3 x₁ x₂ x₃) (vec3 0 0 0)
  dsimp [q] at h
  rwa [zShift_vec3] at h

private def coordLine (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  x + (t - x i) • EuclideanSpace.single i 1

private lemma coordLine_zero_eq (x₂ x₃ t : ℝ) :
    coordLine 0 (vec3 0 x₂ x₃) t = vec3 t x₂ x₃ := by
  ext i; fin_cases i <;> simp [coordLine, vec3_apply, EuclideanSpace.single]

private lemma coordLine_one_eq (x₁ x₃ t : ℝ) :
    coordLine 1 (vec3 x₁ 0 x₃) t = vec3 x₁ t x₃ := by
  ext i; fin_cases i <;> simp [coordLine, vec3_apply, EuclideanSpace.single]

private lemma coordLine_two_eq (x₁ x₂ t : ℝ) :
    coordLine 2 (vec3 x₁ x₂ 0) t = vec3 x₁ x₂ t := by
  ext i; fin_cases i <;> simp [coordLine, vec3_apply, EuclideanSpace.single]

private lemma hasDerivAt_coordLine {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Differentiable ℝ f) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ f (coordLine i x s)) (partialDeriv i f (coordLine i x t)) t := by
  have hline : HasDerivAt (coordLine i x) (EuclideanSpace.single i 1) t := by
    have hfun : coordLine i x =
        fun s ↦ (x - x i • EuclideanSpace.single i 1) + s • EuclideanSpace.single i 1 := by
      ext s; simp only [coordLine, sub_smul]; abel_nf
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add
      (x - x i • EuclideanSpace.single i 1)
  exact (hf (coordLine i x t)).hasFDerivAt.comp_hasDerivAt t hline

private lemma hasDerivAt_vec3_two {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Differentiable ℝ f) (x₁ x₂ t : ℝ) :
    HasDerivAt (fun s ↦ f (vec3 x₁ x₂ s)) (partialDeriv 2 f (vec3 x₁ x₂ t)) t := by
  have hfn : (fun s ↦ f (vec3 x₁ x₂ s)) = (fun s ↦ f (coordLine 2 (vec3 x₁ x₂ 0) s)) :=
    funext fun s ↦ by rw [coordLine_two_eq]
  rw [hfn, ← coordLine_two_eq x₁ x₂ t]
  exact hasDerivAt_coordLine hf 2 (vec3 x₁ x₂ 0) t

private lemma continuous_partialDeriv {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) : Continuous (partialDeriv i f) :=
  ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ vec3 (f a) (g a) (h a)) := by
  have hfun : (fun a ↦ vec3 (f a) (g a) (h a)) =
      (fun a ↦ f a • EuclideanSpace.single 0 1 + g a • EuclideanSpace.single 1 1 +
        h a • EuclideanSpace.single 2 1) := by
    ext a i
    fin_cases i <;> simp [vec3_apply, EuclideanSpace.single]
  rw [hfun]
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add (hh.smul continuous_const)

private lemma intervalIntegral_swap_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma norm_integral_deriv2_add_deriv_mul_bump_le {f g ψ : ℝ → ℝ} {R M D : ℝ}
    (hR : 1 ≤ R) (hM : 0 < M) (hD : 0 < D)
    (hf_diff : Differentiable ℝ f) (hdf_diff : Differentiable ℝ (deriv f))
    (hd2f_cont : Continuous (deriv (deriv f)))
    (hg_diff : Differentiable ℝ g) (hdg_cont : Continuous (deriv g))
    (hψ_diff : Differentiable ℝ ψ) (hdψ_diff : Differentiable ℝ (deriv ψ))
    (hdψ_cont : Continuous (deriv ψ)) (hd2ψ_cont : Continuous (deriv (deriv ψ)))
    (hψ_bdry : ψ 1 = 0 ∧ ψ (-1) = 0 ∧ deriv ψ 1 = 0 ∧ deriv ψ (-1) = 0)
    (hf_bound : ∀ t ∈ Icc (-R) R, |f t| ≤ M)
    (hg_bound : ∀ t ∈ Icc (-R) R, |g t| ≤ 2 * M ^ 2)
    (hD1 : ∀ s ∈ Icc (-1) 1, ‖deriv ψ s‖ ≤ D)
    (hD2 : ∀ s ∈ Icc (-1) 1, ‖deriv (deriv ψ) s‖ ≤ D) :
    ‖∫ t in (-R)..R, (deriv (deriv f) t + deriv g t) * ψ (t / R)‖ ≤
      2 * M * D + 4 * M ^ 2 * D := by
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hnegR : -R ≤ R := by linarith
  have habsR : |R - -R| = R + R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]
  have hderiv_ψR : ∀ t : ℝ, HasDerivAt (fun s ↦ ψ (s / R)) (R⁻¹ * deriv ψ (t / R)) t := fun t ↦
    ((hψ_diff (t / R)).hasDerivAt.comp t ((hasDerivAt_id t).div_const R)).congr_deriv
      (by rw [one_div]; ring)
  have hd2_ψR : ∀ t : ℝ, HasDerivAt (fun s ↦ R⁻¹ * deriv ψ (s / R))
      (R⁻¹ * (R⁻¹ * deriv (deriv ψ) (t / R))) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ deriv ψ (s / R)) (R⁻¹ * deriv (deriv ψ) (t / R)) t := by
      convert (hdψ_diff (t / R)).hasDerivAt.comp t ((hasDerivAt_id t).div_const R) using 1
      · rfl
      · rw [one_div]; ring
    exact h1.const_mul R⁻¹
  have hibp1 : (∫ t in (-R)..R, (deriv (deriv f) t + deriv g t) * ψ (t / R)) =
      -(∫ t in (-R)..R, (deriv f t + g t) * (R⁻¹ * deriv ψ (t / R))) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (fun t _ ↦ (hdf_diff t).hasDerivAt.add (hg_diff t).hasDerivAt)
      (fun t _ ↦ hderiv_ψR t)
      ((hd2f_cont.add hdg_cont).intervalIntegrable _ _)
      ((continuous_const.mul (hdψ_cont.comp (continuous_id.div_const R))).intervalIntegrable _ _)
    rw [div_self hR_ne, neg_div, div_self hR_ne, hψ_bdry.1, hψ_bdry.2.1] at h
    dsimp only [Pi.add_apply] at h
    linarith
  have hsplit : (∫ t in (-R)..R, (deriv f t + g t) * (R⁻¹ * deriv ψ (t / R))) =
      (∫ t in (-R)..R, deriv f t * (R⁻¹ * deriv ψ (t / R))) +
        (∫ t in (-R)..R, g t * (R⁻¹ * deriv ψ (t / R))) := by
    have h1 : IntervalIntegrable (fun t ↦ deriv f t * (R⁻¹ * deriv ψ (t / R))) volume (-R) R :=
      (hdf_diff.continuous.mul (continuous_const.mul
        (hdψ_cont.comp (continuous_id.div_const R)))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t ↦ g t * (R⁻¹ * deriv ψ (t / R))) volume (-R) R :=
      (hg_diff.continuous.mul (continuous_const.mul
        (hdψ_cont.comp (continuous_id.div_const R)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hibp2 : (∫ t in (-R)..R, deriv f t * (R⁻¹ * deriv ψ (t / R))) =
      -(∫ t in (-R)..R, f t * (R⁻¹ * (R⁻¹ * deriv (deriv ψ) (t / R)))) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (fun t _ ↦ (hf_diff t).hasDerivAt) (fun t _ ↦ hd2_ψR t)
      (hdf_diff.continuous.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.mul
        (hd2ψ_cont.comp (continuous_id.div_const R)))).intervalIntegrable _ _)
    rw [div_self hR_ne, neg_div, div_self hR_ne, hψ_bdry.2.2.1, hψ_bdry.2.2.2] at h
    linarith
  have hinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have h1_le : ‖∫ t in (-R)..R, f t * (R⁻¹ * (R⁻¹ * deriv (deriv ψ) (t / R)))‖ ≤ 2 * M * D := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * (R⁻¹ * (R⁻¹ * D)))
      fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hnegR] at ht
      have ht_mem : t ∈ Icc (-R) R := ⟨le_of_lt ht.1, ht.2⟩
      have habs_div : |t / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
        exact abs_le.mpr ht_mem
      have hd2_le : ‖deriv (deriv ψ) (t / R)‖ ≤ D := hD2 (t / R) (abs_le.mp habs_div)
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))]
      gcongr
      exact hf_bound t ht_mem
    · rw [habsR]
      have hmul : M * (R⁻¹ * (R⁻¹ * D)) * (R + R) = 2 * M * D * (R * R⁻¹) * R⁻¹ := by ring
      rw [hmul, mul_inv_cancel₀ hR_ne, mul_one]
      exact mul_le_of_le_one_right (by positivity) hinv_le
  have h2_le : ‖∫ t in (-R)..R, g t * (R⁻¹ * deriv ψ (t / R))‖ ≤ 4 * M ^ 2 * D := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M ^ 2) * (R⁻¹ * D))
      fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hnegR] at ht
      have ht_mem : t ∈ Icc (-R) R := ⟨le_of_lt ht.1, ht.2⟩
      have habs_div : |t / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
        exact abs_le.mpr ht_mem
      have hd1_le : ‖deriv ψ (t / R)‖ ≤ D := hD1 (t / R) (abs_le.mp habs_div)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))]
      gcongr
      exact hg_bound t ht_mem
    · rw [habsR]
      calc (2 * M ^ 2) * (R⁻¹ * D) * (R + R) = 4 * M ^ 2 * D * (R * R⁻¹) := by ring
        _ = 4 * M ^ 2 * D := by rw [mul_inv_cancel₀ hR_ne, mul_one]
        _ ≤ 4 * M ^ 2 * D := le_rfl
  rw [hibp1, norm_neg, hsplit, hibp2]
  calc ‖-(∫ t in (-R)..R, f t * (R⁻¹ * (R⁻¹ * deriv (deriv ψ) (t / R)))) +
        ∫ t in (-R)..R, g t * (R⁻¹ * deriv ψ (t / R))‖
      ≤ ‖-(∫ t in (-R)..R, f t * (R⁻¹ * (R⁻¹ * deriv (deriv ψ) (t / R))))‖ +
          ‖∫ t in (-R)..R, g t * (R⁻¹ * deriv ψ (t / R))‖ := norm_add_le _ _
    _ ≤ 2 * M * D + 4 * M ^ 2 * D := by rw [norm_neg]; linarith

/-- Periodicity of the pressure `p` along `x₃` (Section 3, line 293 of Hu--Zhang):
any smooth bounded periodic solution `(u, b, p)` to `\eqref{eq: MHD_Hall-MHD}` has
`IsPeriodicInZ p`. -/
theorem isPeriodicInZ_pressure_of_solution {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p) :
    IsPeriodicInZ p := by
  obtain ⟨c, hc⟩ := pressure_z_diff_const hsol
  suffices hc0 : c = 0 by
    intro x₁ x₂ x₃
    linarith [hc x₁ x₂ x₃]
  rcases hsol with ⟨hu, hb, hp, hu_bdd, hb_bdd, hu_per, hb_per, hmom, _, hdiv⟩
  obtain ⟨Mu, hMu⟩ := hu_bdd.exists_norm_le
  obtain ⟨Mb, hMb⟩ := hb_bdd.exists_norm_le
  set M : ℝ := max 1 (max Mu Mb)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_le : ∀ x (j : Fin 3), |u x j| ≤ M := fun x j ↦
    le_trans (PiLp.norm_apply_le (u x) j)
      (le_trans (hMu (u x) (mem_range_self x)) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hb_le : ∀ x (j : Fin 3), |b x j| ≤ M := fun x j ↦
    le_trans (PiLp.norm_apply_le (b x) j)
      (le_trans (hMb (b x) (mem_range_self x)) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let ψB : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := ψB
  have hψ_sm : ContDiff ℝ ∞ ψ := ψB.contDiff
  have hψ_diff : Differentiable ℝ ψ := hψ_sm.differentiable (by simp)
  have hdψ_sm : ContDiff ℝ ∞ (deriv ψ) :=
    (hψ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdψ_diff : Differentiable ℝ (deriv ψ) := hdψ_sm.differentiable (by simp)
  have hd2ψ_sm : ContDiff ℝ ∞ (deriv (deriv ψ)) :=
    (hdψ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hψ_nonneg : ∀ t, 0 ≤ ψ t := fun _ ↦ ψB.nonneg
  have hψ_le_one : ∀ t, ψ t ≤ 1 := fun _ ↦ ψB.le_one
  have hψ_zero_of_abs : ∀ t, 1 ≤ |t| → ψ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Function.support ψ := hne
    rw [ψB.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith
  have hψ_at_one : ψ 1 = 0 := hψ_zero_of_abs 1 (by norm_num)
  have hψ_at_neg_one : ψ (-1) = 0 := hψ_zero_of_abs (-1) (by norm_num)
  have hmin1 : IsLocalMin ψ 1 :=
    Filter.Eventually.of_forall fun t ↦ by rw [hψ_at_one]; exact hψ_nonneg t
  have hmin_neg1 : IsLocalMin ψ (-1) :=
    Filter.Eventually.of_forall fun t ↦ by rw [hψ_at_neg_one]; exact hψ_nonneg t
  have hdψ_at_one : deriv ψ 1 = 0 := hmin1.deriv_eq_zero
  have hdψ_at_neg_one : deriv ψ (-1) = 0 := hmin_neg1.deriv_eq_zero
  let I₀ : ℝ := ∫ t in (-1 : ℝ)..1, ψ t
  have hI₀_pos : 0 < I₀ := by
    have hcont : ContinuousOn ψ (Icc (-1) 1) := hψ_sm.continuous.continuousOn
    refine intervalIntegral.integral_pos (by norm_num) hcont (fun t _ ↦ hψ_nonneg t)
      ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [ψ]
    rw [ψB.one_of_mem_closedBall]
    · exact zero_lt_one
    · simp [ψB]
  obtain ⟨D1, hD1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdψ_sm.continuous.continuousOn
  obtain ⟨D2, hD2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd2ψ_sm.continuous.continuousOn
  set D : ℝ := max 1 (max D1 D2)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu2_sm : ContDiff ℝ ∞ (fun y ↦ u y 2) := contDiff_coord hu 2
  let G : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y ↦
    -u y i * u y 2 + b y i * b y 2
  let F : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y ↦
    partialDeriv i (fun z ↦ u z 2) y + G i y
  have hG_sm : ∀ i, ContDiff ℝ ∞ (G i) := fun i ↦
    (((contDiff_coord hu i).neg.mul hu2_sm).add ((contDiff_coord hb i).mul (contDiff_coord hb 2)))
  have hF_sm : ∀ i, ContDiff ℝ ∞ (F i) := fun i ↦
    ((hu2_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).add (hG_sm i)
  have hF_per : ∀ i, IsPeriodicInZ (F i) := by
    intro i x₁ x₂ x₃
    dsimp [F, G]
    have hu_i := isPeriodicInZ_coord hu_per i x₁ x₂ x₃
    have hu_2 := isPeriodicInZ_coord hu_per 2 x₁ x₂ x₃
    have hb_i := isPeriodicInZ_coord hb_per i x₁ x₂ x₃
    have hb_2 := isPeriodicInZ_coord hb_per 2 x₁ x₂ x₃
    dsimp only at hu_i hu_2 hb_i hb_2
    rw [isPeriodicInZ_partialDeriv (hu2_sm.differentiable (by simp))
      (isPeriodicInZ_coord hu_per 2) i x₁ x₂ x₃, hu_i, hu_2, hb_i, hb_2]
  have hp_eq_divF : ∀ x, partialDeriv 2 p x = ∑ i : Fin 3, partialDeriv i (F i) x := by
    intro x
    have hm2 := congrFun (congrArg WithLp.ofLp (hmom x)) 2
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hm2
    have hsum_F : ∑ i : Fin 3, partialDeriv i (F i) x =
        laplacian3 (fun z ↦ u z 2) x - convective3 u u x 2 + convective3 b b x 2 := by
      have hterm : ∀ i : Fin 3, partialDeriv i (F i) x =
          partialDeriv i (partialDeriv i (fun z ↦ u z 2)) x -
            (partialDeriv i (fun z ↦ u z i) x * u x 2 +
              u x i * partialDeriv i (fun z ↦ u z 2) x) +
            (partialDeriv i (fun z ↦ b z i) x * b x 2 +
              b x i * partialDeriv i (fun z ↦ b z 2) x) := by
        intro i
        have hu_i : Differentiable ℝ (fun z ↦ u z i) :=
          (contDiff_coord hu i).differentiable (by simp)
        have hu_2 : Differentiable ℝ (fun z ↦ u z 2) := hu2_sm.differentiable (by simp)
        have hb_i : Differentiable ℝ (fun z ↦ b z i) :=
          (contDiff_coord hb i).differentiable (by simp)
        have hb_2 : Differentiable ℝ (fun z ↦ b z 2) :=
          (contDiff_coord hb 2).differentiable (by simp)
        have hp_i : Differentiable ℝ (partialDeriv i (fun z ↦ u z 2)) :=
          ((hu2_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
            (by simp)
        have h1 := ((hp_i x).hasFDerivAt.add
          (((hu_i x).hasFDerivAt.neg.mul (hu_2 x).hasFDerivAt).add
            ((hb_i x).hasFDerivAt.mul (hb_2 x).hasFDerivAt)))
        change fderiv ℝ ((partialDeriv i fun z ↦ u z 2) +
          (((-fun z ↦ u z i) * (fun z ↦ u z 2)) + ((fun z ↦ b z i) * (fun z ↦ b z 2)))) x
            (EuclideanSpace.single i 1) = _
        rw [h1.fderiv]
        simp [partialDeriv_def]; ring
      have hdu : ∑ i : Fin 3, partialDeriv i (fun z ↦ u z i) x = 0 := by
        have h0 := (hdiv x).1
        simp only [divergence3_def] at h0
        simpa [vecPartialDeriv_coord (hu.differentiable (by simp) _)] using h0
      have hdb : ∑ i : Fin 3, partialDeriv i (fun z ↦ b z i) x = 0 := by
        have h0 := (hdiv x).2
        simp only [divergence3_def] at h0
        simpa [vecPartialDeriv_coord (hb.differentiable (by simp) _)] using h0
      have hcu : convective3 u u x 2 = ∑ i : Fin 3, u x i * partialDeriv i (fun z ↦ u z 2) x := by
        simp only [convective3_def, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vecPartialDeriv_coord (hu.differentiable (by simp) _)]
      have hcb : convective3 b b x 2 = ∑ i : Fin 3, b x i * partialDeriv i (fun z ↦ b z 2) x := by
        simp only [convective3_def, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vecPartialDeriv_coord (hb.differentiable (by simp) _)]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      rw [hdu, hdb, zero_mul, zero_mul, hcu, hcb]
      dsimp [laplacian3_def]; ring
    rw [hsum_F]
    dsimp [gradient3_def, vecLaplacian3_def] at hm2
    linarith
  let K : ℝ := 8 * (M * D + 2 * M ^ 2 * D)
  have hK_pos : 0 < K := by positivity
  have hmain_est : ∀ R : ℝ, 1 ≤ R → |c| * R ^ 2 * I₀ ^ 2 ≤ K * R := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hR_ne : R ≠ 0 := ne_of_gt hR_pos
    have hnegR : -R ≤ R := by linarith
    let χ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ ψ (x₁ / R) * ψ (x₂ / R)
    have hχ_cont : Continuous (fun q : ℝ × ℝ ↦ χ q.1 q.2) :=
      ((hψ_sm.continuous.comp (continuous_fst.div_const R)).mul
        (hψ_sm.continuous.comp (continuous_snd.div_const R)))
    have hint_ψ : ∫ x₁ in (-R)..R, ψ (x₁ / R) = R * I₀ := by
      have hsub := intervalIntegral.integral_comp_div (f := ψ) (a := -R) (b := R) hR_ne
      rw [neg_div, div_self hR_ne] at hsub
      simpa [I₀, smul_eq_mul] using hsub
    let boxR : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
    have hbox_comp : IsCompact boxR := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hbox_eq : ∀ g : ℝ × ℝ × ℝ → ℝ, Continuous g →
        (∫ q in boxR, g q) =
          ∫ x₃ in (0 : ℝ)..1, ∫ x₂ in (-R)..R, ∫ x₁ in (-R)..R, g (x₃, x₂, x₁) := by
      intro g hg
      have hint : IntegrableOn g (Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R))
          (volume.prod volume) :=
        hg.continuousOn.integrableOn_compact hbox_comp
      refine (setIntegral_prod _ hint).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
      refine setIntegral_congr_fun measurableSet_Icc fun x₃ _ ↦ ?_
      have hint21 : IntegrableOn (fun p : ℝ × ℝ ↦ g (x₃, p.1, p.2))
          (Icc (-R) R ×ˢ Icc (-R) R) (volume.prod volume) :=
        (hg.comp (continuous_const.prodMk
          (continuous_fst.prodMk continuous_snd))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      refine (setIntegral_prod _ hint21).trans ?_
      rw [intervalIntegral.integral_of_le hnegR,
        setIntegral_congr_set (Ioc_ae_eq_Icc (a := -R) (b := R))]
      refine setIntegral_congr_fun measurableSet_Icc fun x₂ _ ↦ ?_
      rw [intervalIntegral.integral_of_le hnegR,
        setIntegral_congr_set (Ioc_ae_eq_Icc (a := -R) (b := R))]
    have hcont_p : Continuous (fun q : ℝ × ℝ × ℝ ↦
        partialDeriv 2 p (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) :=
      ((continuous_partialDeriv hp 2).comp
        (continuous_vec3 continuous_snd.snd continuous_snd.fst continuous_fst)).mul
        (hχ_cont.comp (continuous_snd.snd.prodMk continuous_snd.fst))
    have hcont_term : ∀ i : Fin 3, Continuous (fun q : ℝ × ℝ × ℝ ↦
        partialDeriv i (F i) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) := fun i ↦
      ((continuous_partialDeriv (hF_sm i) i).comp
        (continuous_vec3 continuous_snd.snd continuous_snd.fst continuous_fst)).mul
        (hχ_cont.comp (continuous_snd.snd.prodMk continuous_snd.fst))
    have hlhs : (∫ q in boxR, partialDeriv 2 p (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) =
        c * R ^ 2 * I₀ ^ 2 := by
      rw [hbox_eq _ hcont_p]
      have hswap : ∀ x₂ : ℝ,
          (∫ x₃ in (0 : ℝ)..1, ∫ x₁ in (-R)..R, partialDeriv 2 p (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
            ∫ x₁ in (-R)..R, ∫ x₃ in (0 : ℝ)..1, partialDeriv 2 p (vec3 x₁ x₂ x₃) * χ x₁ x₂ :=
        fun x₂ ↦ intervalIntegral_swap_of_continuous zero_le_one hnegR
          (by unfold Function.uncurry
              exact hcont_p.comp (continuous_fst.prodMk
                ((continuous_const (y := x₂)).prodMk continuous_snd)))
      have hinner_z : ∀ x₁ x₂ : ℝ,
          (∫ x₃ in (0 : ℝ)..1, partialDeriv 2 p (vec3 x₁ x₂ x₃) * χ x₁ x₂) = c * χ x₁ x₂ := by
        intro x₁ x₂
        rw [intervalIntegral.integral_mul_const]
        have hftc : ∫ x₃ in (0 : ℝ)..1, partialDeriv 2 p (vec3 x₁ x₂ x₃) =
            p (vec3 x₁ x₂ 1) - p (vec3 x₁ x₂ 0) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ hasDerivAt_vec3_two (hp.differentiable (by simp)) x₁ x₂ t)
            (((continuous_partialDeriv hp 2).comp
              (continuous_vec3 continuous_const continuous_const continuous_id)).intervalIntegrable
              _ _)
        rw [hftc, show (1 : ℝ) = 0 + 1 by norm_num, hc x₁ x₂ 0]
      have h1 : (∫ x₃ in (0 : ℝ)..1, ∫ x₂ in (-R)..R, ∫ x₁ in (-R)..R,
          partialDeriv 2 p (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
          ∫ x₂ in (-R)..R, ∫ x₃ in (0 : ℝ)..1, ∫ x₁ in (-R)..R,
            partialDeriv 2 p (vec3 x₁ x₂ x₃) * χ x₁ x₂ := by
        refine intervalIntegral_swap_of_continuous zero_le_one hnegR ?_
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun q : ℝ × ℝ ↦ fun x₁ ↦ partialDeriv 2 p (vec3 x₁ q.2 q.1) * χ x₁ q.2)
          (hcont_p.comp (continuous_fst.fst.prodMk
            (continuous_fst.snd.prodMk continuous_snd))) (-R) R
      rw [h1]
      have h2 : ∀ x₂ : ℝ,
          (∫ x₃ in (0 : ℝ)..1, ∫ x₁ in (-R)..R, partialDeriv 2 p (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
            ∫ x₁ in (-R)..R, c * χ x₁ x₂ := by
        intro x₂; rw [hswap x₂]
        exact intervalIntegral.integral_congr fun x₁ _ ↦ hinner_z x₁ x₂
      simp_rw [h2, χ, ← mul_assoc, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, hint_ψ]
      ring
    have hT2 : (∫ q in boxR, partialDeriv 2 (F 2) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) = 0 := by
      rw [hbox_eq _ (hcont_term 2)]
      have h1 : (∫ x₃ in (0 : ℝ)..1, ∫ x₂ in (-R)..R, ∫ x₁ in (-R)..R,
          partialDeriv 2 (F 2) (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
          ∫ x₂ in (-R)..R, ∫ x₃ in (0 : ℝ)..1, ∫ x₁ in (-R)..R,
            partialDeriv 2 (F 2) (vec3 x₁ x₂ x₃) * χ x₁ x₂ := by
        refine intervalIntegral_swap_of_continuous zero_le_one hnegR ?_
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun q : ℝ × ℝ ↦ fun x₁ ↦ partialDeriv 2 (F 2) (vec3 x₁ q.2 q.1) * χ x₁ q.2)
          ((hcont_term 2).comp (continuous_fst.fst.prodMk
            (continuous_fst.snd.prodMk continuous_snd))) (-R) R
      rw [h1]
      have hinner_z : ∀ x₁ x₂ : ℝ,
          (∫ x₃ in (0 : ℝ)..1, partialDeriv 2 (F 2) (vec3 x₁ x₂ x₃) * χ x₁ x₂) = 0 := by
        intro x₁ x₂
        rw [intervalIntegral.integral_mul_const]
        have hftc : ∫ x₃ in (0 : ℝ)..1, partialDeriv 2 (F 2) (vec3 x₁ x₂ x₃) =
            F 2 (vec3 x₁ x₂ 1) - F 2 (vec3 x₁ x₂ 0) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ hasDerivAt_vec3_two ((hF_sm 2).differentiable (by simp)) x₁ x₂ t)
            (((continuous_partialDeriv (hF_sm 2) 2).comp
              (continuous_vec3 continuous_const continuous_const continuous_id)).intervalIntegrable
              _ _)
        rw [hftc, show (1 : ℝ) = 0 + 1 by norm_num, hF_per 2 x₁ x₂ 0, sub_self, zero_mul]
      have hswap2 : ∀ x₂ : ℝ,
          (∫ x₃ in (0 : ℝ)..1, ∫ x₁ in (-R)..R, partialDeriv 2 (F 2) (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
            0 := by
        intro x₂
        rw [intervalIntegral_swap_of_continuous zero_le_one hnegR
          (by unfold Function.uncurry
              exact (hcont_term 2).comp
                (continuous_fst.prodMk ((continuous_const (y := x₂)).prodMk continuous_snd)))]
        simp [hinner_z]
      simp [hswap2]
    have hquad_bd : ∀ x (i : Fin 3), |G i x| ≤ 2 * M ^ 2 := by
      intro x i
      dsimp [G]
      calc |-u x i * u x 2 + b x i * b x 2|
          ≤ |-u x i * u x 2| + |b x i * b x 2| := abs_add_le _ _
        _ = |u x i| * |u x 2| + |b x i| * |b x 2| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ M * M + M * M := by
            gcongr <;> [exact hu_le _ i; exact hu_le _ 2; exact hb_le _ i; exact hb_le _ 2]
        _ = 2 * M ^ 2 := by ring
    have hibp_axis : ∀ (i : Fin 3) (x₀ : EuclideanSpace ℝ (Fin 3)),
        ‖∫ t in (-R)..R, partialDeriv i (F i) (coordLine i x₀ t) * ψ (t / R)‖ ≤ K / 4 := by
      intro i x₀
      let fi : ℝ → ℝ := fun t ↦ u (coordLine i x₀ t) 2
      let gi : ℝ → ℝ := fun t ↦ G i (coordLine i x₀ t)
      have hfi_d : ∀ t, HasDerivAt fi (partialDeriv i (fun z ↦ u z 2) (coordLine i x₀ t)) t :=
        fun t ↦ hasDerivAt_coordLine (hu2_sm.differentiable (by simp)) i x₀ t
      have hpdi_sm : ContDiff ℝ ∞ (partialDeriv i (fun z ↦ u z 2)) :=
        (hu2_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hd2fi_d : ∀ t, HasDerivAt (deriv fi)
          (partialDeriv i (partialDeriv i (fun z ↦ u z 2)) (coordLine i x₀ t)) t := by
        intro t
        rw [show deriv fi = fun s ↦ partialDeriv i (fun z ↦ u z 2) (coordLine i x₀ s) from
          funext fun s ↦ (hfi_d s).deriv]
        exact hasDerivAt_coordLine (hpdi_sm.differentiable (by simp)) i x₀ t
      have hgi_d : ∀ t, HasDerivAt gi (partialDeriv i (G i) (coordLine i x₀ t)) t :=
        fun t ↦ hasDerivAt_coordLine ((hG_sm i).differentiable (by simp)) i x₀ t
      have hline_cont : Continuous (coordLine i x₀) :=
        continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      have hpt : (fun t ↦ partialDeriv i (F i) (coordLine i x₀ t) * ψ (t / R)) =
          (fun t ↦ (deriv (deriv fi) t + deriv gi t) * ψ (t / R)) := by
        ext t
        rw [(hd2fi_d t).deriv, (hgi_d t).deriv]
        dsimp [F]
        have hpd : partialDeriv i (fun y ↦ partialDeriv i (fun z ↦ u z 2) y + G i y)
            (coordLine i x₀ t) =
            partialDeriv i (partialDeriv i (fun z ↦ u z 2)) (coordLine i x₀ t) +
              partialDeriv i (G i) (coordLine i x₀ t) := by
          have hd_sum := (hasDerivAt_coordLine (hpdi_sm.differentiable (by simp)) i x₀ t).add
            (hgi_d t)
          exact (hd_sum.unique
            (hasDerivAt_coordLine ((hF_sm i).differentiable (by simp)) i x₀ t)).symm
        rw [hpd]
      rw [hpt]
      have hbnd := norm_integral_deriv2_add_deriv_mul_bump_le hR hM_pos hD_pos
        (fun t ↦ (hfi_d t).differentiableAt) (fun t ↦ (hd2fi_d t).differentiableAt)
        (by
          rw [funext fun t ↦ (hd2fi_d t).deriv]
          exact (continuous_partialDeriv hpdi_sm i).comp hline_cont)
        (fun t ↦ (hgi_d t).differentiableAt)
        (by
          rw [funext fun t ↦ (hgi_d t).deriv]
          exact (continuous_partialDeriv (hG_sm i) i).comp hline_cont)
        hψ_diff hdψ_diff hdψ_sm.continuous hd2ψ_sm.continuous
        ⟨hψ_at_one, hψ_at_neg_one, hdψ_at_one, hdψ_at_neg_one⟩
        (fun t _ ↦ hu_le _ 2) (fun t _ ↦ hquad_bd _ i)
        (fun s hs ↦ le_trans (hD1 s hs) (le_trans (le_max_left _ _) (le_max_right _ _)))
        (fun s hs ↦ le_trans (hD2 s hs) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith [show 2 * M * D + 4 * M ^ 2 * D = K / 4 by dsimp [K]; ring]
    have hibp_x1 : ∀ x₂ x₃ : ℝ,
        ‖∫ x₁ in (-R)..R, partialDeriv 0 (F 0) (vec3 x₁ x₂ x₃) * χ x₁ x₂‖ ≤ K / 4 := by
      intro x₂ x₃
      have hrew : (fun x₁ ↦ partialDeriv 0 (F 0) (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
          (fun x₁ ↦ (partialDeriv 0 (F 0) (coordLine 0 (vec3 0 x₂ x₃) x₁) * ψ (x₁ / R)) *
            ψ (x₂ / R)) := funext fun x₁ ↦ by rw [coordLine_zero_eq]; dsimp [χ]; ring
      rw [hrew, intervalIntegral.integral_mul_const, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      have hψ2_le : |ψ (x₂ / R)| ≤ 1 := abs_le.mpr ⟨by linarith [hψ_nonneg (x₂ / R)], hψ_le_one _⟩
      exact (mul_le_mul (hibp_axis 0 _) hψ2_le (abs_nonneg _) (by positivity)).trans
        (by ring_nf; rfl)
    have hibp_x2 : ∀ x₁ x₃ : ℝ,
        ‖∫ x₂ in (-R)..R, partialDeriv 1 (F 1) (vec3 x₁ x₂ x₃) * χ x₁ x₂‖ ≤ K / 4 := by
      intro x₁ x₃
      have hrew : (fun x₂ ↦ partialDeriv 1 (F 1) (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
          (fun x₂ ↦ ψ (x₁ / R) *
            (partialDeriv 1 (F 1) (coordLine 1 (vec3 x₁ 0 x₃) x₂) * ψ (x₂ / R))) :=
        funext fun x₂ ↦ by rw [coordLine_one_eq]; dsimp [χ]; ring
      rw [hrew, intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      have hψ1_le : |ψ (x₁ / R)| ≤ 1 := abs_le.mpr ⟨by linarith [hψ_nonneg (x₁ / R)], hψ_le_one _⟩
      exact (mul_le_mul hψ1_le (hibp_axis 1 _) (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    have hT0 : ‖∫ q in boxR, partialDeriv 0 (F 0) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1‖ ≤
        (K / 2) * R := by
      rw [hbox_eq _ (hcont_term 0)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (K / 2) * R)
        fun x₃ _ ↦ ?_).trans (by norm_num)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K / 4)
        fun x₂ _ ↦ hibp_x1 x₂ x₃).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ R - -R), sub_neg_eq_add]
      linarith [show (K / 4) * (R + R) = (K / 2) * R by ring]
    have hT1 : ‖∫ q in boxR, partialDeriv 1 (F 1) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1‖ ≤
        (K / 2) * R := by
      rw [hbox_eq _ (hcont_term 1)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (K / 2) * R)
        fun x₃ _ ↦ ?_).trans (by norm_num)
      have hswap : (∫ x₂ in (-R)..R, ∫ x₁ in (-R)..R,
          partialDeriv 1 (F 1) (vec3 x₁ x₂ x₃) * χ x₁ x₂) =
            ∫ x₁ in (-R)..R, ∫ x₂ in (-R)..R,
              partialDeriv 1 (F 1) (vec3 x₁ x₂ x₃) * χ x₁ x₂ :=
        intervalIntegral_swap_of_continuous hnegR hnegR
          (by unfold Function.uncurry
              exact (hcont_term 1).comp
                ((continuous_const (y := x₃)).prodMk (continuous_fst.prodMk continuous_snd)))
      rw [hswap]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K / 4)
        fun x₁ _ ↦ hibp_x2 x₁ x₃).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ R - -R), sub_neg_eq_add]
      linarith [show (K / 4) * (R + R) = (K / 2) * R by ring]
    have hsplit_all : (∫ q in boxR, partialDeriv 2 p (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) =
        (∫ q in boxR, partialDeriv 0 (F 0) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) +
          ((∫ q in boxR, partialDeriv 1 (F 1) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) +
            (∫ q in boxR, partialDeriv 2 (F 2) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1)) := by
      let f₀ : ℝ × ℝ × ℝ → ℝ := fun q ↦ partialDeriv 0 (F 0) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1
      let f₁ : ℝ × ℝ × ℝ → ℝ := fun q ↦ partialDeriv 1 (F 1) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1
      let f₂ : ℝ × ℝ × ℝ → ℝ := fun q ↦ partialDeriv 2 (F 2) (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1
      have h_eq : (∫ q in boxR, partialDeriv 2 p (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1) =
          ∫ q in boxR, (f₀ + (f₁ + f₂)) q :=
        setIntegral_congr_fun hbox_comp.measurableSet fun q _ ↦ by
          dsimp [f₀, f₁, f₂]; rw [hp_eq_divF, Fin.sum_univ_three]; ring
      rw [h_eq]
      exact (integral_add ((hcont_term 0).continuousOn.integrableOn_compact hbox_comp)
          (((hcont_term 1).continuousOn.integrableOn_compact hbox_comp).add
            ((hcont_term 2).continuousOn.integrableOn_compact hbox_comp))).trans
        (congrArg (HAdd.hAdd (∫ q in boxR, f₀ q)) (integral_add
          ((hcont_term 1).continuousOn.integrableOn_compact hbox_comp)
          ((hcont_term 2).continuousOn.integrableOn_compact hbox_comp)))
    have hnorm_lhs : ‖∫ q in boxR, partialDeriv 2 p (vec3 q.2.2 q.2.1 q.1) * χ q.2.2 q.2.1‖ ≤
        K * R := by
      rw [hsplit_all, hT2, add_zero]
      exact (norm_add_le _ _).trans (by linarith [hT0, hT1])
    rw [hlhs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg R), abs_of_nonneg (sq_nonneg I₀)] at hnorm_lhs
    exact hnorm_lhs
  by_contra hc_ne
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc_ne
  let R : ℝ := max 1 ((K + 1) / (|c| * I₀ ^ 2))
  have h1 := hmain_est R (le_max_left _ _)
  have hmul : K + 1 ≤ |c| * R * I₀ ^ 2 := by
    have hdiv : (K + 1) / (|c| * I₀ ^ 2) ≤ R := le_max_right 1 _
    have := (div_le_iff₀ (mul_pos hc_abs_pos (sq_pos_of_pos hI₀_pos))).mp hdiv
    linarith
  have h2 : K * R + 1 ≤ |c| * R ^ 2 * I₀ ^ 2 := by
    have hR1 : 1 ≤ R := le_max_left _ _
    calc K * R + 1 ≤ (K + 1) * R := by nlinarith
      _ ≤ (|c| * R * I₀ ^ 2) * R := mul_le_mul_of_nonneg_right hmul (by linarith)
      _ = |c| * R ^ 2 * I₀ ^ 2 := by ring
  linarith

end PressurePeriodicity

end Papers.arxiv_2212_05809
