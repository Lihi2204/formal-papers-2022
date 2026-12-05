module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.EuclideanLimit
public import Papers.arxiv_2211_08236.ShellTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Superposition Proof of the N-Sphere Shell Theorem

Formalizes the genuine $S_{N-1}$-shell Green-function superposition potential and force for all
dimensions $N \ge 2$ and proves the Proposition (New Shell Theorem) from Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, Section "The Shell Theorem",
lines 251–277) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2211_08236

/-! ### Parametric Interval Integral Helpers -/

private lemma intervalIntegral_hasDerivAt_of_const_bound {a b x₀ C : ℝ} (hab : a ≤ b)
    {s : Set ℝ} (hs : s ∈ 𝓝 x₀) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ∀ x ∈ s, ContinuousOn (F x) (Icc a b))
    (hF'_cont : ContinuousOn (F' x₀) (Icc a b))
    (h_bound : ∀ x ∈ s, ∀ t ∈ Icc a b, |F' x t| ≤ C)
    (h_diff : ∀ x ∈ s, ∀ t ∈ Icc a b, HasDerivAt (F · t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (μ := μ) hs
    (Filter.Eventually.mono hs fun x hx ↦
      ((hF_cont x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((hF_cont x₀ (mem_of_mem_nhds hs)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| Filter.Eventually.of_forall fun t ht x hx ↦
      by simpa [Real.norm_eq_abs] using h_bound x hx t (Ioc_subset_Icc_self ht))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| Filter.Eventually.of_forall fun t ht x hx ↦
      h_diff x hx t (Ioc_subset_Icc_self ht))
  simpa only [intervalIntegral.integral_of_le hab] using hparam.2

private lemma intervalIntegral_continuousAt_of_const_bound {a b x₀ C : ℝ} (hab : a ≤ b)
    {s : Set ℝ} (hs : s ∈ 𝓝 x₀) {F : ℝ → ℝ → ℝ}
    (hF_cont : ∀ x ∈ s, ContinuousOn (F x) (Icc a b))
    (h_bound : ∀ x ∈ s, ∀ t ∈ Icc a b, |F x t| ≤ C)
    (h_cont_x : ∀ t ∈ Icc a b, ContinuousAt (F · t) x₀) :
    ContinuousAt (fun x ↦ ∫ t in a..b, F x t) x₀ :=
  intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C)
    (Filter.Eventually.mono hs fun x hx ↦ by
      rw [Set.uIoc_of_le hab]
      exact ((hF_cont x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.mono hs fun x hx ↦ Filter.Eventually.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      simpa [Real.norm_eq_abs] using h_bound x hx t (Ioc_subset_Icc_self ht))
    (Continuous.intervalIntegrable continuous_const a b)
    (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht; exact h_cont_x t (Ioc_subset_Icc_self ht))

/-! ### Smooth Cosine-Variable Radial Green Function -/

/-- Smooth cosine-variable derivative `ψ(u, N) = -F(arccos u, N) / √(1 - u²)` extended
analytically across `u = -1` to `u ∈ (-2, 1)` for `N ≥ 2`. -/
def nsphereGreenCosDeriv (N : ℕ) (u : ℝ) : ℝ :=
  -((Metric.unitSphereArea (N + 1) * (1 - u) ^ ((N : ℝ) / 2))⁻¹) *
    ∫ σ in (0 : ℝ)..1,
      σ ^ (((N : ℝ) - 2) / 2) * (2 - (1 + u) * σ) ^ (((N : ℝ) - 2) / 2)

/-- Definitional unfolding of `nsphereGreenCosDeriv`. -/
theorem nsphereGreenCosDeriv_def (N : ℕ) (u : ℝ) :
    nsphereGreenCosDeriv N u =
      -((Metric.unitSphereArea (N + 1) * (1 - u) ^ ((N : ℝ) / 2))⁻¹) *
        ∫ σ in (0 : ℝ)..1,
          σ ^ (((N : ℝ) - 2) / 2) * (2 - (1 + u) * σ) ^ (((N : ℝ) - 2) / 2) := by rfl

/-- Cosine-variable radial Green function `G_cos(u, N) = ∫_0^u nsphereGreenCosDeriv N v dv`,
smooth on `(-2, 1)` and matching `nsphereGreenRadial (arccos u) N` on `(-1, 1)`. -/
def nsphereGreenCos (N : ℕ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, nsphereGreenCosDeriv N v

/-- Definitional unfolding of `nsphereGreenCos`. -/
theorem nsphereGreenCos_def (N : ℕ) (u : ℝ) :
    nsphereGreenCos N u = ∫ v in (0 : ℝ)..u, nsphereGreenCosDeriv N v := by rfl

private lemma two_sub_one_add_mul_mem {u b σ : ℝ} (hu : -2 ≤ u) (hub : u ≤ b)
    (hσ : σ ∈ Icc (0 : ℝ) 1) : 2 - (1 + u) * σ ∈ Icc (min 2 (1 - b)) 3 := by
  refine ⟨?_, ?_⟩
  · by_cases h : 1 + u ≤ 0
    · exact le_trans (min_le_left _ _) (by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hσ.1])
    · push Not at h
      exact le_trans (min_le_right _ _) (by nlinarith [mul_le_of_le_one_right h.le hσ.2])
  · by_cases h : 0 ≤ 1 + u
    · linarith [mul_nonneg h hσ.1]
    · push Not at h; linarith [mul_le_of_le_one_right (by linarith : 0 ≤ -(1 + u)) hσ.2]

private def nsphereGreenCosDerivAux (N : ℕ) (u : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, σ ^ (((N : ℝ) - 2) / 2) * (2 - (1 + u) * σ) ^ (((N : ℝ) - 2) / 2)

private def cosDerivAuxIntegrand' (N : ℕ) (x σ : ℝ) : ℝ :=
  -(((N : ℝ) - 2) / 2) * σ ^ (((N : ℝ) - 2) / 2) * σ *
    (2 - (1 + x) * σ) ^ ((((N : ℝ) - 2) / 2) - 1)

private def nsphereGreenCosDerivAux' (N : ℕ) (u : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, cosDerivAuxIntegrand' N u σ

private lemma hasDerivAt_and_continuousAt_aux' {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Ioo (-2 : ℝ) 1) :
    HasDerivAt (nsphereGreenCosDerivAux N) (nsphereGreenCosDerivAux' N u) u ∧
    ContinuousAt (nsphereGreenCosDerivAux' N) u := by
  set p : ℝ := ((N : ℝ) - 2) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) zero_le_two
  let b : ℝ := (u + 1) / 2
  have hub : u < b := by dsimp only [b]; linarith [hu.2]
  let c : ℝ := min 2 (1 - b)
  have hc_pos : 0 < c := lt_min (by norm_num) (by dsimp only [b]; linarith [hu.2])
  have hpos : ∀ x : ℝ, -2 ≤ x → x ≤ b → ∀ σ ∈ Icc (0 : ℝ) 1, 0 < 2 - (1 + x) * σ :=
    fun x hx1 hx2 σ hσ ↦ lt_of_lt_of_le hc_pos (two_sub_one_add_mul_mem hx1 hx2 hσ).1
  have hF'_cont : ∀ x ∈ Ioo (-2 : ℝ) b, ContinuousOn (cosDerivAuxIntegrand' N x) (Icc 0 1) :=
    fun x hx σ hσ ↦ (((continuous_const.mul (Real.continuous_rpow_const hp)).mul
      continuous_id).continuousAt.mul (ContinuousAt.comp (f := fun τ : ℝ ↦ 2 - (1 + x) * τ)
        (Real.continuousAt_rpow_const _ (p - 1) (Or.inl (hpos x hx.1.le hx.2.le σ hσ).ne'))
        (by fun_prop : Continuous (fun τ : ℝ ↦ 2 - (1 + x) * τ)).continuousAt)).continuousWithinAt
  have hbound : ∀ x ∈ Ioo (-2 : ℝ) b, ∀ σ ∈ Icc (0 : ℝ) 1,
      |cosDerivAuxIntegrand' N x σ| ≤ |p| * max (c ^ (p - 1)) (3 ^ (p - 1)) := by
    intro x hx σ hσ
    have hmem := two_sub_one_add_mul_mem hx.1.le hx.2.le hσ
    have hσp : |σ ^ p| ≤ 1 :=
      (abs_of_nonneg (Real.rpow_nonneg hσ.1 p)).symm ▸ Real.rpow_le_one hσ.1 hσ.2 hp
    have hσ1 : |σ| ≤ 1 := (abs_of_nonneg hσ.1).symm ▸ hσ.2
    have hrpow : |(2 - (1 + x) * σ) ^ (p - 1)| ≤ max (c ^ (p - 1)) (3 ^ (p - 1)) := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hpos x hx.1.le hx.2.le σ hσ).le _)]
      rcases le_or_gt 0 (p - 1) with hq | hq
      · exact le_trans (Real.rpow_le_rpow (hc_pos.le.trans hmem.1) hmem.2 hq) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos hc_pos hmem.1 hq.le) (le_max_left _ _)
    have hmax_nn : 0 ≤ max (c ^ (p - 1)) (3 ^ (p - 1)) :=
      le_trans (Real.rpow_nonneg hc_pos.le _) (le_max_left _ _)
    have habs : |cosDerivAuxIntegrand' N x σ| =
        |p| * |σ ^ p| * |σ| * |(2 - (1 + x) * σ) ^ (p - 1)| := by
      dsimp only [cosDerivAuxIntegrand', p]; simp only [abs_mul, abs_neg]
    rw [habs]; calc _ ≤ |p| * 1 * 1 * max (c ^ (p - 1)) (3 ^ (p - 1)) := by gcongr
      _ = _ := by ring
  refine ⟨intervalIntegral_hasDerivAt_of_const_bound zero_le_one (Ioo_mem_nhds hu.1 hub)
    (fun x _ ↦ ((Real.continuous_rpow_const hp).mul
      ((Real.continuous_rpow_const hp).comp (by fun_prop))).continuousOn)
    (hF'_cont u ⟨hu.1, hub⟩) hbound fun x hx σ hσ ↦ ?_,
    intervalIntegral_continuousAt_of_const_bound zero_le_one
      (Ioo_mem_nhds hu.1 hub) hF'_cont hbound fun σ hσ ↦ ?_⟩
  · refine HasDerivAt.congr_deriv (((Real.hasDerivAt_rpow_const
      (Or.inl (hpos x hx.1.le hx.2.le σ hσ).ne')).comp x
      ((((hasDerivAt_id x).const_add 1).mul_const σ).const_sub 2)).const_mul (σ ^ p)) ?_
    dsimp only [cosDerivAuxIntegrand']; ring
  · exact continuousAt_const.mul (ContinuousAt.comp (f := fun x : ℝ ↦ 2 - (1 + x) * σ)
      (Real.continuousAt_rpow_const _ (p - 1) (Or.inl (hpos u hu.1.le hub.le σ hσ).ne'))
      (by fun_prop : Continuous (fun x : ℝ ↦ 2 - (1 + x) * σ)).continuousAt)

private def nsphereGreenCosDeriv' (N : ℕ) (u : ℝ) : ℝ :=
  -(((N : ℝ) / 2) * (Metric.unitSphereArea (N + 1))⁻¹ * (1 - u) ^ (-((N : ℝ) / 2) - 1)) *
      nsphereGreenCosDerivAux N u -
    (Metric.unitSphereArea (N + 1) * (1 - u) ^ ((N : ℝ) / 2))⁻¹ *
      nsphereGreenCosDerivAux' N u

private lemma hasDerivAt_nsphereGreenCosDeriv {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Ioo (-2 : ℝ) 1) :
    HasDerivAt (nsphereGreenCosDeriv N) (nsphereGreenCosDeriv' N u) u := by
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hAN : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (Nat.succ_pos N)).ne'
  have hmul : HasDerivAt (fun x : ℝ ↦ Metric.unitSphereArea (N + 1) * (1 - x) ^ ((N : ℝ) / 2))
      (Metric.unitSphereArea (N + 1) *
        (((N : ℝ) / 2) * (1 - u) ^ (((N : ℝ) / 2) - 1) * (-1))) u :=
    ((Real.hasDerivAt_rpow_const (Or.inl h1u.ne')).comp u
      ((hasDerivAt_id u).const_sub 1)).const_mul _
  have hprod : Metric.unitSphereArea (N + 1) * (1 - u) ^ ((N : ℝ) / 2) ≠ 0 :=
    mul_ne_zero hAN (Real.rpow_pos_of_pos h1u _).ne'
  have hpref : HasDerivAt
      (fun x : ℝ ↦ -((Metric.unitSphereArea (N + 1) * (1 - x) ^ ((N : ℝ) / 2))⁻¹))
      (-(((N : ℝ) / 2) * (Metric.unitSphereArea (N + 1))⁻¹ *
        (1 - u) ^ (-((N : ℝ) / 2) - 1))) u := by
    convert hmul.inv hprod |>.neg using 1
    have hneg : (1 - u) ^ (-((N : ℝ) / 2) - 1) =
        (1 - u) ^ (((N : ℝ) / 2) - 1) / ((1 - u) ^ ((N : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((1 - u) ^ ((N : ℝ) / 2)) 2, ← Real.rpow_mul h1u.le,
        ← Real.rpow_sub h1u]; congr 1; ring
    rw [hneg]; field_simp [hAN, (Real.rpow_pos_of_pos h1u _).ne']
  convert hpref.mul (hasDerivAt_and_continuousAt_aux' hN hu).1 using 1
  · ext x; simp [nsphereGreenCosDeriv_def, nsphereGreenCosDerivAux]
  · simp only [nsphereGreenCosDeriv']; ring

/-- `nsphereGreenCosDeriv N` is differentiable at every `u ∈ (-2, 1)` for `2 ≤ N`. -/
theorem differentiableAt_nsphereGreenCosDeriv {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Ioo (-2 : ℝ) 1) : DifferentiableAt ℝ (nsphereGreenCosDeriv N) u :=
  (hasDerivAt_nsphereGreenCosDeriv hN hu).differentiableAt

/-- `nsphereGreenCosDeriv N` is continuous on `(-2, 1)` for `2 ≤ N`. -/
theorem continuousOn_nsphereGreenCosDeriv {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (nsphereGreenCosDeriv N) (Ioo (-2 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_nsphereGreenCosDeriv hN hu).continuousAt.continuousWithinAt

/-- `deriv (nsphereGreenCosDeriv N)` is continuous on `(-2, 1)` for `2 ≤ N`. -/
theorem continuousOn_deriv_nsphereGreenCosDeriv {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (deriv (nsphereGreenCosDeriv N)) (Ioo (-2 : ℝ) 1) := by
  refine ContinuousOn.congr ?_ fun _ hu ↦ (hasDerivAt_nsphereGreenCosDeriv hN hu).deriv
  intro u hu
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hprod : Metric.unitSphereArea (N + 1) * (1 - u) ^ ((N : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Metric.unitSphereArea_pos (Nat.succ_pos N)).ne' (Real.rpow_pos_of_pos h1u _).ne'
  have hrpow : ∀ q : ℝ, ContinuousAt (fun x : ℝ ↦ (1 - x) ^ q) u := fun q ↦
    ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x) (Real.continuousAt_rpow_const _ q (Or.inl h1u.ne'))
      (by fun_prop : Continuous (fun x : ℝ ↦ 1 - x)).continuousAt
  exact (((continuousAt_const.mul (hrpow _)).neg.mul
    (hasDerivAt_and_continuousAt_aux' hN hu).1.continuousAt).sub
    ((ContinuousAt.inv₀ (continuousAt_const.mul (hrpow _)) hprod).mul
      (hasDerivAt_and_continuousAt_aux' hN hu).2)).continuousWithinAt

private lemma integral_sin_pow_arccos_eq {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    (∫ φ in (Real.arccos u)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      (1 + u) ^ ((N : ℝ) / 2) * nsphereGreenCosDerivAux N u := by
  let p : ℝ := ((N : ℝ) - 2) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) zero_le_two
  let g : ℝ → ℝ := fun τ ↦ τ ^ p * (2 - τ) ^ p
  let L : ℝ → ℝ := fun v ↦ ∫ φ in (Real.arccos v)..Real.pi, (Real.sin φ) ^ (N - 1)
  let R : ℝ → ℝ := fun v ↦ ∫ τ in (0 : ℝ)..(1 + v), g τ
  have hRu : R u = (1 + u) ^ ((N : ℝ) / 2) * nsphereGreenCosDerivAux N u := by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hcomp := intervalIntegral.integral_comp_mul_left g h1u.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hint : (∫ σ in (0 : ℝ)..1, g ((1 + u) * σ)) =
        (1 + u) ^ p * nsphereGreenCosDerivAux N u := by
      dsimp only [nsphereGreenCosDerivAux]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hσ; dsimp only [g]; rw [Real.mul_rpow h1u.le hσ.1.le]; ring
    rw [show R u = (1 + u) * ∫ σ in (0 : ℝ)..1, g ((1 + u) * σ) from by
        dsimp only [R]; rw [hcomp, ← mul_assoc, mul_inv_cancel₀ h1u.ne', one_mul],
      hint, ← mul_assoc, mul_comm (1 + u) ((1 + u) ^ p), ← Real.rpow_add_one h1u.ne']
    congr 2; dsimp only [p]; ring
  rw [← hRu]
  have hsin_cont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) :=
    Real.continuous_sin.pow (N - 1)
  have hg_cont : Continuous g := (Real.continuous_rpow_const hp).mul
    ((Real.continuous_rpow_const hp).comp (continuous_const.sub continuous_id))
  have hL_deriv : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt L ((1 - v ^ 2) ^ p) v := by
    intro v hv
    have h1v2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsqrt : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1v2
    have hL1 : HasDerivAt (fun θ ↦ ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1))
        (-((Real.sin (Real.arccos v)) ^ (N - 1))) (Real.arccos v) :=
      intervalIntegral.integral_hasDerivAt_left (hsin_cont.intervalIntegrable _ _)
        hsin_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hsin_cont.continuousAt
    refine (hL1.comp v (Real.hasDerivAt_arccos hv.1.ne' hv.2.ne)).congr_deriv ?_
    rw [Real.sin_arccos]; set s : ℝ := Real.sqrt (1 - v ^ 2)
    calc -(s ^ (N - 1)) * -(1 / s) = s ^ (N - 2) := by
          rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]; field_simp [hsqrt.ne']
      _ = (1 - v ^ 2) ^ p := by
          rw [show s = (1 - v ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
            ← Real.rpow_natCast, ← Real.rpow_mul h1v2.le]
          congr 1; rw [Nat.cast_sub hN]; push_cast; dsimp only [p]; ring
  have hR_deriv : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt R ((1 - v ^ 2) ^ p) v := by
    intro v hv
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (1 + v))
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    refine (h1.comp v ((hasDerivAt_id v).const_add 1)).congr_deriv ?_; dsimp only [g]
    rw [show 2 - (1 + v) = 1 - v by ring, mul_one,
      ← Real.mul_rpow (by linarith [hv.1]) (by linarith [hv.2]),
      show (1 + v) * (1 - v) = 1 - v ^ 2 by ring]
  have hconst : ∀ v ∈ Ioo (-1 : ℝ) 1, L v - R v = L u - R u := fun v hv ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun x hx ↦ ((hL_deriv x hx).sub (hR_deriv x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by simpa using ((hL_deriv x hx).sub (hR_deriv x hx)).deriv) hv hu
  have hlim1 : Tendsto (fun v ↦ L v - R v) (𝓝[>] (-1 : ℝ)) (𝓝 (L u - R u)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))
      fun _ hv ↦ (hconst _ hv).symm)
  have hLR_cont : Continuous (fun v ↦ L v - R v) :=
    ((continuous_iff_continuousAt.mpr fun θ ↦ (intervalIntegral.integral_hasDerivAt_left
      (hsin_cont.intervalIntegrable θ Real.pi)
      hsin_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hsin_cont.continuousAt).continuousAt).comp Real.continuous_arccos).sub
      ((continuous_iff_continuousAt.mpr fun t ↦ (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t) hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt).continuousAt).comp (continuous_const.add continuous_id))
  have h0 : L (-1) - R (-1) = 0 := by simp [L, R, Real.arccos_neg_one]
  linarith [tendsto_nhds_unique hlim1 (h0 ▸ (hLR_cont.tendsto (-1)).mono_left nhdsWithin_le_nhds)]

/-- On `(-1, 1)` (`2 ≤ N`), `nsphereGreenCosDeriv N u` equals
`-nsphereRepulsiveForce (arccos u) N / √(1 - u²)`. -/
theorem nsphereGreenCosDeriv_eq_neg_repulsiveForce_div {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    nsphereGreenCosDeriv N u =
      -nsphereRepulsiveForce (Real.arccos u) N / Real.sqrt (1 - u ^ 2) := by
  have hθ : Real.arccos u ∈ Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
  rw [nsphereRepulsiveForce_eq_integral hθ (by omega),
    integral_sin_pow_arccos_eq hN hu, nsphereGreenCosDeriv_def]
  change -((Metric.unitSphereArea (N + 1) * (1 - u) ^ ((N : ℝ) / 2))⁻¹) *
      nsphereGreenCosDerivAux N u =
    -(((Metric.unitSphereArea (N + 1) * (Real.sin (Real.arccos u)) ^ (N - 1))⁻¹) *
      ((1 + u) ^ ((N : ℝ) / 2) * nsphereGreenCosDerivAux N u)) / Real.sqrt (1 - u ^ 2)
  rw [Real.sin_arccos]
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have h1pu : 0 < 1 + u := by linarith [hu.1]
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsqrt := Real.sqrt_pos.mpr h1u2
  have hNm : (N - 1 : ℕ) + 1 = N := by omega
  have hpow_eq : (Real.sqrt (1 - u ^ 2)) ^ (N - 1) * Real.sqrt (1 - u ^ 2) =
      (1 - u) ^ ((N : ℝ) / 2) * (1 + u) ^ ((N : ℝ) / 2) := by
    rw [← pow_succ, hNm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1u2.le,
      show (1 / 2 : ℝ) * (N : ℝ) = (N : ℝ) / 2 by ring,
      show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.mul_rpow h1u.le h1pu.le]
  field_simp [(Metric.unitSphereArea_pos (Nat.succ_pos N)).ne',
    (Real.rpow_pos_of_pos h1u _).ne', (Real.rpow_pos_of_pos h1pu _).ne',
    pow_ne_zero (N - 1) hsqrt.ne', hsqrt.ne']
  rw [mul_assoc (nsphereGreenCosDerivAux N u), hpow_eq]; ring

/-- Fundamental theorem of calculus for `nsphereGreenCos N` on `(-2, 1)` (`2 ≤ N`). -/
theorem hasDerivAt_nsphereGreenCos {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 1) :
    HasDerivAt (nsphereGreenCos N) (nsphereGreenCosDeriv N u) u := by
  have hsub : Set.uIcc 0 u ⊆ Ioo (-2 : ℝ) 1 := fun x hx ↦ by
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hu.1, hu.2]
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuousOn_nsphereGreenCosDeriv hN).mono hsub).intervalIntegrable
    ((continuousOn_nsphereGreenCosDeriv hN).stronglyMeasurableAtFilter isOpen_Ioo u hu)
    ((continuousOn_nsphereGreenCosDeriv hN).continuousAt (Ioo_mem_nhds hu.1 hu.2))

/-- On `(-1, 1)` (`2 ≤ N`), `nsphereGreenCos N u = nsphereGreenRadial (arccos u) N`. -/
theorem nsphereGreenCos_eq_nsphereGreenRadial {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    nsphereGreenCos N u = nsphereGreenRadial (Real.arccos u) N := by
  have hderiv : ∀ v ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ nsphereGreenCos N t - nsphereGreenRadial (Real.arccos t) N) 0 v := by
    intro v hv
    have hθ : Real.arccos v ∈ Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr hv.2, Real.arccos_lt_pi.mpr hv.1⟩
    exact ((hasDerivAt_nsphereGreenCos hN ⟨by linarith [hv.1], hv.2⟩).sub
      ((hasDerivAt_nsphereGreenRadial hθ N).comp v
        (Real.hasDerivAt_arccos hv.1.ne' hv.2.ne))).congr_deriv
      (by rw [nsphereGreenCosDeriv_eq_neg_repulsiveForce_div hN hv]; ring)
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
    (fun v hv ↦ (hderiv v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ (hderiv v hv).deriv) hu (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
  have h0 : nsphereGreenCos N 0 - nsphereGreenRadial (Real.arccos 0) N = 0 := by
    simp [nsphereGreenCos_def, Real.arccos_zero]
  linarith

/-- Smooth radial Green ODE on `[-1, 1)` (`2 ≤ N`):
`(1 - u²) ψ'(u) - N u ψ(u) = -1 / A_N`, extending continuously across the antipode `u = -1`. -/
theorem nsphereGreenCosDeriv_ode {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu : u ∈ Ico (-1 : ℝ) 1) :
    (1 - u ^ 2) * deriv (nsphereGreenCosDeriv N) u - (N : ℝ) * u * nsphereGreenCosDeriv N u =
      -(Metric.unitSphereArea (N + 1))⁻¹ := by
  let Φ : ℝ → ℝ := fun v ↦
    (1 - v ^ 2) * deriv (nsphereGreenCosDeriv N) v - (N : ℝ) * v * nsphereGreenCosDeriv N v
  change Φ u = -(Metric.unitSphereArea (N + 1))⁻¹
  have hIoo : ∀ v ∈ Ioo (-1 : ℝ) 1, Φ v = -(Metric.unitSphereArea (N + 1))⁻¹ := by
    intro v hv
    have hθ : Real.arccos v ∈ Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr hv.2, Real.arccos_lt_pi.mpr hv.1⟩
    set θ : ℝ := Real.arccos v
    have hcos_θ : Real.cos θ = v := Real.cos_arccos hv.1.le hv.2.le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    have hlap := nsphereRadialLaplacian_nsphereGreenRadial 1 N hθ
    rw [nsphereRadialLaplacian_def] at hlap
    have hNm : (N - 1 : ℕ) + 1 = N := by omega
    have hev : (fun t ↦ (Real.sin t) ^ (N - 1) * deriv (fun s ↦ nsphereGreenRadial s N) t) =ᶠ[𝓝 θ]
        fun t ↦ -(Real.sin t) ^ N * nsphereGreenCosDeriv N (Real.cos t) := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      have ht_cos : Real.cos t ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2,
          by simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1⟩
      have hψ := nsphereGreenCosDeriv_eq_neg_repulsiveForce_div hN ht_cos
      rw [Real.arccos_cos ht.1.le ht.2.le, ← Real.sin_sq t,
        Real.sqrt_sq (Real.sin_pos_of_mem_Ioo ht).le] at hψ
      have hforce : nsphereRepulsiveForce t N =
        -Real.sin t * nsphereGreenCosDeriv N (Real.cos t) := by
        have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
        field_simp [hs] at hψ ⊢; linarith
      rw [(hasDerivAt_nsphereGreenRadial ht N).deriv, hforce]
      calc (Real.sin t) ^ (N - 1) * (-Real.sin t * nsphereGreenCosDeriv N (Real.cos t))
          = -((Real.sin t) ^ (N - 1) * Real.sin t) * nsphereGreenCosDeriv N (Real.cos t) := by ring
        _ = -(Real.sin t) ^ N * nsphereGreenCosDeriv N (Real.cos t) := by rw [← pow_succ, hNm]
    have hd1 : HasDerivAt (fun t ↦ (Real.sin t) ^ N)
        ((N : ℝ) * (Real.sin θ) ^ (N - 1) * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow N
    have hd2 : HasDerivAt (fun t ↦ nsphereGreenCosDeriv N (Real.cos t))
        (deriv (nsphereGreenCosDeriv N) (Real.cos θ) * (-Real.sin θ)) θ :=
      (differentiableAt_nsphereGreenCosDeriv hN
        (hcos_θ ▸ ⟨by linarith [hv.1], hv.2⟩)).hasDerivAt.comp θ (Real.hasDerivAt_cos θ)
    have hd_prod : HasDerivAt (fun t ↦ -(Real.sin t) ^ N * nsphereGreenCosDeriv N (Real.cos t))
        (-((N : ℝ) * (Real.sin θ) ^ (N - 1) * Real.cos θ) * nsphereGreenCosDeriv N (Real.cos θ) +
          -(Real.sin θ) ^ N * (deriv (nsphereGreenCosDeriv N) (Real.cos θ) * (-Real.sin θ))) θ :=
      hd1.neg.mul hd2
    rw [hev.deriv_eq, hd_prod.deriv] at hlap
    have hpowN : (Real.sin θ) ^ N = (Real.sin θ) ^ (N - 1) * Real.sin θ := by rw [← pow_succ, hNm]
    have hsimp : -((N : ℝ) * (Real.sin θ) ^ (N - 1) * Real.cos θ) *
          nsphereGreenCosDeriv N (Real.cos θ) +
        -(Real.sin θ) ^ N * (deriv (nsphereGreenCosDeriv N) (Real.cos θ) * (-Real.sin θ)) =
        (Real.sin θ) ^ (N - 1) * Φ v := by
      rw [hpowN, hcos_θ]; dsimp only [Φ]
      calc _ = (Real.sin θ) ^ (N - 1) * ((Real.sin θ) ^ 2 * deriv (nsphereGreenCosDeriv N) v -
              (N : ℝ) * v * nsphereGreenCosDeriv N v) := by ring
        _ = (Real.sin θ) ^ (N - 1) * Φ v := by rw [Real.sin_sq θ, hcos_θ]
    rw [hsimp] at hlap; simp only [one_zpow, one_mul] at hlap
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsin_pos.ne'), one_mul] at hlap
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · have hmem : Ioo (-2 : ℝ) 1 ∈ 𝓝 (-1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hΦ_cont : ContinuousAt Φ (-1) :=
      (((continuous_const.sub (continuous_id.pow 2)).continuousAt.mul
        ((continuousOn_deriv_nsphereGreenCosDeriv hN).continuousAt hmem)).sub
        ((continuous_const.mul continuous_id).continuousAt.mul
          ((continuousOn_nsphereGreenCosDeriv hN).continuousAt hmem)))
    have hlim2 : Tendsto Φ (𝓝[>] (-1 : ℝ)) (𝓝 (-(Metric.unitSphereArea (N + 1))⁻¹)) :=
      tendsto_const_nhds.congr' (Filter.Eventually.mono
        (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) fun _ hv ↦ (hIoo _ hv).symm)
    exact tendsto_nhds_unique (hΦ_cont.tendsto.mono_left nhdsWithin_le_nhds) hlim2
  · exact hIoo u ⟨hgt, hu.2⟩

/-! ### Uniform $S_{N-1}$ Shell Superposition Potential and Force -/

/-- Surface-average superposition potential of a uniformly charged `S_{N-1}` latitude subsphere
of total charge `Q` at polar angle `ϑ`, evaluated at polar angle `θ`. -/
def nsphereShellPotentialIntegral (θ ϑ Q : ℝ) (N : ℕ) : ℝ :=
  (Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
    ∫ α in (0 : ℝ)..Real.pi,
      nsphereGreenRadial
        (Real.arccos (Real.cos θ * Real.cos ϑ + Real.sin θ * Real.sin ϑ * Real.cos α)) N *
        (Real.sin α) ^ (N - 2)

/-- Definitional unfolding of `nsphereShellPotentialIntegral`. -/
theorem nsphereShellPotentialIntegral_def (θ ϑ Q : ℝ) (N : ℕ) :
    nsphereShellPotentialIntegral θ ϑ Q N =
      (Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
        ∫ α in (0 : ℝ)..Real.pi,
          nsphereGreenRadial
            (Real.arccos (Real.cos θ * Real.cos ϑ + Real.sin θ * Real.sin ϑ * Real.cos α)) N *
            (Real.sin α) ^ (N - 2) := by rfl

/-- Radial polar force `F_shell^int(θ, ϑ, Q, N) = ∂_θ V_shell^int(θ, ϑ, Q, N)` produced by
the uniform `S_{N-1}` shell Green-function superposition integral. -/
def nsphereShellForceIntegral (θ ϑ Q : ℝ) (N : ℕ) : ℝ :=
  deriv (fun t ↦ nsphereShellPotentialIntegral t ϑ Q N) θ

/-- Definitional unfolding of `nsphereShellForceIntegral`. -/
theorem nsphereShellForceIntegral_def (θ ϑ Q : ℝ) (N : ℕ) :
    nsphereShellForceIntegral θ ϑ Q N =
      deriv (fun t ↦ nsphereShellPotentialIntegral t ϑ Q N) θ := by rfl

private def cosArg (θ ϑ α : ℝ) : ℝ :=
  Real.cos θ * Real.cos ϑ + Real.sin θ * Real.sin ϑ * Real.cos α

private def cosArgDeriv (θ ϑ α : ℝ) : ℝ :=
  -Real.sin θ * Real.cos ϑ + Real.cos θ * Real.sin ϑ * Real.cos α

private def shellForceIntegrand (N : ℕ) (t ϑ α : ℝ) : ℝ :=
  nsphereGreenCosDeriv N (cosArg t ϑ α) * cosArgDeriv t ϑ α * (Real.sin α) ^ (N - 2)

private def shellForceIntegrand' (N : ℕ) (t ϑ α : ℝ) : ℝ :=
  (deriv (nsphereGreenCosDeriv N) (cosArg t ϑ α) * (cosArgDeriv t ϑ α) ^ 2 -
    nsphereGreenCosDeriv N (cosArg t ϑ α) * cosArg t ϑ α) * (Real.sin α) ^ (N - 2)

private lemma continuous_cosArg (θ ϑ : ℝ) : Continuous (cosArg θ ϑ) := by unfold cosArg; fun_prop
private lemma continuous_cosArgDeriv (θ ϑ : ℝ) : Continuous (cosArgDeriv θ ϑ) := by
  unfold cosArgDeriv; fun_prop

private lemma hasDerivAt_cosArg (t ϑ α : ℝ) : HasDerivAt (cosArg · ϑ α) (cosArgDeriv t ϑ α) t :=
  (((Real.hasDerivAt_cos t).mul_const _).add
    (((Real.hasDerivAt_sin t).mul_const _).mul_const _)).congr_deriv (by dsimp only [cosArgDeriv])

private lemma hasDerivAt_cosArgDeriv (t ϑ α : ℝ) :
    HasDerivAt (cosArgDeriv · ϑ α) (-cosArg t ϑ α) t :=
  (((Real.hasDerivAt_sin t).neg.mul_const _).add
    (((Real.hasDerivAt_cos t).mul_const _).mul_const _)).congr_deriv (by dsimp only [cosArg]; ring)

private lemma sin_pow_sub_two_integral_pos (N : ℕ) :
    0 < ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2) :=
  intervalIntegral.integral_pos Real.pi_pos (Real.continuous_sin.pow (N - 2)).continuousOn
    (fun α hα ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le hα.2) _)
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩

private lemma abs_sin_pow_le_one {α : ℝ} (hα : α ∈ Icc 0 Real.pi) (k : ℕ) :
    |(Real.sin α) ^ k| ≤ 1 :=
  (abs_of_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2) _)).symm ▸
    pow_le_one₀ (Real.sin_nonneg_of_nonneg_of_le_pi hα.1 hα.2) (Real.sin_le_one α)

private lemma neg_one_le_cosArg (θ ϑ α : ℝ) : -1 ≤ cosArg θ ϑ α := by
  have hid : cosArg θ ϑ α ^ 2 +
      (Real.cos θ * Real.sin ϑ * Real.cos α - Real.sin θ * Real.cos ϑ) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2 * Real.cos α ^ 2) := by
    dsimp only [cosArg]; ring
  rw [Real.cos_sq_add_sin_sq θ, one_mul] at hid
  have hu2 : cosArg θ ϑ α ^ 2 ≤ 1 ^ 2 := by
    nlinarith [Real.cos_sq_le_one α, Real.cos_sq_add_sin_sq ϑ, sq_nonneg (Real.sin ϑ),
      sq_nonneg (Real.cos θ * Real.sin ϑ * Real.cos α - Real.sin θ * Real.cos ϑ)]
  exact (abs_le_of_sq_le_sq' hu2 zero_le_one).1

private lemma abs_cosArgDeriv_le (θ ϑ α : ℝ) : |cosArgDeriv θ ϑ α| ≤ 2 := by
  have h1 := Real.abs_sin_le_one θ
  have h2 := Real.abs_cos_le_one ϑ
  have h3 := Real.abs_cos_le_one θ
  have h4 := Real.abs_sin_le_one ϑ
  have h5 := Real.abs_cos_le_one α
  calc |cosArgDeriv θ ϑ α| ≤ |-Real.sin θ * Real.cos ϑ| + |Real.cos θ * Real.sin ϑ * Real.cos α| :=
        abs_add_le _ _
    _ = |Real.sin θ| * |Real.cos ϑ| + |Real.cos θ| * |Real.sin ϑ| * |Real.cos α| := by
        simp only [abs_mul, abs_neg]
    _ ≤ 1 * 1 + 1 * 1 * 1 := by gcongr
    _ = 2 := by norm_num

private lemma exists_ball_cosArg_pole {θ₀ s ϑ : ℝ} (hcos_eq : Real.cos θ₀ = s)
    (hsin_eq : Real.sin θ₀ = 0) (hs : s = 1 ∨ s = -1) (hϑ : ϑ ∈ Ioo 0 Real.pi) :
    ∃ δ > 0, ∃ b < 1,
      (∀ t ∈ Metric.ball θ₀ δ, ∀ α ∈ Icc 0 Real.pi, cosArg t ϑ α ∈ Icc (-1) b) ∧
      (∀ t ∈ Metric.ball θ₀ δ, ∀ α ∈ Ico 0 Real.pi, cosArg t ϑ α ∈ Ioo (-1) 1) := by
  have hcosϑ_lt : Real.cos ϑ < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hϑ.2.le hϑ.1
  have hcosϑ_gt : -1 < Real.cos ϑ := by
    simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hϑ.1.le le_rfl hϑ.2
  have hs_lt : s * Real.cos ϑ < 1 := by rcases hs with rfl | rfl <;> linarith
  have hs_gt : -1 < s * Real.cos ϑ := by rcases hs with rfl | rfl <;> linarith
  let η : ℝ := min (1 - s * Real.cos ϑ) (s * Real.cos ϑ + 1) / 2
  have hη_pos : 0 < η := div_pos (lt_min (by linarith) (by linarith)) two_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((by fun_prop : Continuous (fun t : ℝ ↦ |Real.cos t - s| + |Real.sin t|)).continuousAt
      (x := θ₀)) η hη_pos
  have hle1 : η ≤ (1 - s * Real.cos ϑ) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hle2 : η ≤ (s * Real.cos ϑ + 1) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hb_lt : s * Real.cos ϑ + η < 1 := by linarith
  have hsub : ∀ t ∈ Metric.ball θ₀ δ, ∀ α : ℝ, cosArg t ϑ α ∈ Ioo (-1) (s * Real.cos ϑ + η) := by
    intro t ht α
    have hdist := hδ ht
    have hnn : 0 ≤ |Real.cos t - s| + |Real.sin t| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.dist_eq, hcos_eq, hsin_eq, sub_self, abs_zero, add_zero, sub_zero,
      abs_of_nonneg hnn] at hdist
    have h1 := Real.abs_cos_le_one ϑ
    have h2 := Real.abs_sin_le_one ϑ
    have h3 := Real.abs_cos_le_one α
    have herr : |cosArg t ϑ α - s * Real.cos ϑ| < η := calc
      |cosArg t ϑ α - s * Real.cos ϑ|
          = |(Real.cos t - s) * Real.cos ϑ + Real.sin t * (Real.sin ϑ * Real.cos α)| := by
            dsimp only [cosArg]; ring_nf
        _ ≤ |Real.cos t - s| * |Real.cos ϑ| + |Real.sin t| * (|Real.sin ϑ| * |Real.cos α|) := by
            simpa only [abs_mul] using
              abs_add_le ((Real.cos t - s) * Real.cos ϑ) (Real.sin t * (Real.sin ϑ * Real.cos α))
        _ ≤ |Real.cos t - s| * 1 + |Real.sin t| * (1 * 1) := by gcongr
        _ < η := by linarith
    exact ⟨by linarith [(abs_lt.mp herr).1], by linarith [(abs_lt.mp herr).2]⟩
  exact ⟨δ, hδ_pos, s * Real.cos ϑ + η, hb_lt,
    fun t ht α _ ↦ ⟨(hsub t ht α).1.le, (hsub t ht α).2.le⟩,
    fun t ht α _ ↦ ⟨(hsub t ht α).1, (hsub t ht α).2.trans hb_lt⟩⟩

private lemma exists_ball_cosArg_subset {θ₀ ϑ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 Real.pi)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (hne : θ₀ ≠ ϑ) :
    ∃ δ > 0, ∃ b < 1,
      (∀ t ∈ Metric.ball θ₀ δ, ∀ α ∈ Icc 0 Real.pi, cosArg t ϑ α ∈ Icc (-1) b) ∧
      (∀ t ∈ Metric.ball θ₀ δ, ∀ α ∈ Ico 0 Real.pi, cosArg t ϑ α ∈ Ioo (-1) 1) := by
  by_cases h0 : θ₀ = 0
  · subst h0; exact exists_ball_cosArg_pole Real.cos_zero Real.sin_zero (Or.inl rfl) hϑ
  · by_cases hpi : θ₀ = Real.pi
    · subst hpi; exact exists_ball_cosArg_pole Real.cos_pi Real.sin_pi (Or.inr rfl) hϑ
    · have hθ₀' : θ₀ ∈ Ioo 0 Real.pi :=
        ⟨lt_of_le_of_ne hθ₀.1 (Ne.symm h0), lt_of_le_of_ne hθ₀.2 hpi⟩
      let d₀ : ℝ := |θ₀ - ϑ| / 2
      have hd₀_pos : 0 < d₀ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
      have hd₀_le : d₀ ≤ Real.pi := by
        have hpi_pos := Real.pi_pos
        have : |θ₀ - ϑ| ≤ Real.pi := abs_le.mpr
          ⟨by linarith [hθ₀'.1, hθ₀'.2, hϑ.1, hϑ.2], by linarith [hθ₀'.1, hθ₀'.2, hϑ.1, hϑ.2]⟩
        dsimp only [d₀]; linarith
      let δ : ℝ := min (θ₀ / 2) (min ((Real.pi - θ₀) / 2) d₀)
      have hδ_pos : 0 < δ :=
        lt_min (div_pos hθ₀'.1 two_pos) (lt_min (div_pos (sub_pos.mpr hθ₀'.2) two_pos) hd₀_pos)
      have hb_lt : Real.cos d₀ < 1 := by
        simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hd₀_le hd₀_pos
      have hball : ∀ t ∈ Metric.ball θ₀ δ, t ∈ Ioo 0 Real.pi ∧ d₀ ≤ |t - ϑ| ∧
        |t - ϑ| ≤ Real.pi := by
        intro t ht; rw [Metric.mem_ball, Real.dist_eq] at ht
        have h1 := lt_of_lt_of_le ht (min_le_left _ _)
        have h2 := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
        have h3 := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
        have ht_ioo : t ∈ Ioo 0 Real.pi :=
          ⟨by linarith [(abs_lt.mp h1).1, hθ₀'.1], by linarith [(abs_lt.mp h2).2, hθ₀'.2]⟩
        have htri := abs_sub_le θ₀ t ϑ; rw [abs_sub_comm θ₀ t] at htri
        exact ⟨ht_ioo, by dsimp only [d₀] at h3 ⊢; linarith, abs_le.mpr
          ⟨by linarith [ht_ioo.1, ht_ioo.2, hϑ.1, hϑ.2],
           by linarith [ht_ioo.1, ht_ioo.2, hϑ.1, hϑ.2]⟩⟩
      have hupper : ∀ t ∈ Metric.ball θ₀ δ, ∀ α : ℝ, cosArg t ϑ α ≤ Real.cos d₀ := by
        intro t ht α; obtain ⟨ht_ioo, hdiff_ge, hdiff_le⟩ := hball t ht
        have hsin_prod :=
          mul_nonneg (Real.sin_pos_of_mem_Ioo ht_ioo).le (Real.sin_pos_of_mem_Ioo hϑ).le
        have hcos_le : Real.cos (t - ϑ) ≤ Real.cos d₀ := by
          rw [← Real.cos_abs (t - ϑ)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hd₀_pos.le hdiff_le hdiff_ge
        have hle_prod := mul_le_of_le_one_right hsin_prod (Real.cos_le_one α)
        have hsub := Real.cos_sub t ϑ; dsimp only [cosArg]; linarith
      refine ⟨δ, hδ_pos, Real.cos d₀, hb_lt,
        fun t ht α _ ↦ ⟨neg_one_le_cosArg t ϑ α, hupper t ht α⟩, fun t ht α hα ↦ ?_⟩
      obtain ⟨ht_ioo, _, _⟩ := hball t ht
      have hsin_prod := mul_pos (Real.sin_pos_of_mem_Ioo ht_ioo) (Real.sin_pos_of_mem_Ioo hϑ)
      have hcosα_gt : -1 < Real.cos α := by
        simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hα.1 le_rfl hα.2
      have hgt_prod : -(Real.sin t * Real.sin ϑ) < Real.sin t * Real.sin ϑ * Real.cos α := by
        nlinarith
      have hadd := Real.cos_add t ϑ
      exact ⟨by dsimp only [cosArg]; linarith [Real.neg_one_le_cos (t + ϑ)],
        lt_of_le_of_lt (hupper t ht α) hb_lt⟩

private lemma integral_nsphereGreenRadial_cosArg_eq {t ϑ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hIoo : ∀ α ∈ Ico 0 Real.pi, cosArg t ϑ α ∈ Ioo (-1) 1) :
    (∫ α in (0 : ℝ)..Real.pi,
        nsphereGreenRadial (Real.arccos (cosArg t ϑ α)) N * (Real.sin α) ^ (N - 2)) =
      ∫ α in (0 : ℝ)..Real.pi,
        nsphereGreenCos N (cosArg t ϑ α) * (Real.sin α) ^ (N - 2) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne_pi : ∀ᵐ α : ℝ ∂volume, α ≠ Real.pi := ae_iff.mpr (by simp)
  filter_upwards [hne_pi] with α hα_ne hα
  rw [Set.uIoc_of_le Real.pi_pos.le] at hα
  exact congrArg (· * (Real.sin α) ^ (N - 2)) (nsphereGreenCos_eq_nsphereGreenRadial hN
    (hIoo α ⟨hα.1.le, lt_of_le_of_ne hα.2 hα_ne⟩)).symm

/-- For `θ ∈ [0, π]`, `ϑ ∈ (0, π)`, `θ ≠ ϑ`, and `2 ≤ N`, the superposition potential equals
the cosine-variable integral `(Q / C_N) ∫_0^π nsphereGreenCos N (u(θ, ϑ, α)) sin^{N-2} α dα`. -/
theorem nsphereShellPotentialIntegral_eq_cosIntegral {θ ϑ Q : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (hne : θ ≠ ϑ) {N : ℕ} (hN : 2 ≤ N) :
    nsphereShellPotentialIntegral θ ϑ Q N =
      (Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
        ∫ α in (0 : ℝ)..Real.pi,
          nsphereGreenCos N
            (Real.cos θ * Real.cos ϑ + Real.sin θ * Real.sin ϑ * Real.cos α) *
            (Real.sin α) ^ (N - 2) := by
  obtain ⟨δ, hδ_pos, _, _, _, hIoo⟩ := exists_ball_cosArg_subset hθ hϑ hne
  rw [nsphereShellPotentialIntegral_def]
  exact congrArg _ (integral_nsphereGreenRadial_cosArg_eq hN (hIoo θ (Metric.mem_ball_self hδ_pos)))

private lemma continuousOn_comp_cosArg {θ ϑ : ℝ}
    (hmem : ∀ α ∈ Icc 0 Real.pi, cosArg θ ϑ α ∈ Ioo (-2 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo (-2 : ℝ) 1)) :
    ContinuousOn (fun α ↦ f (cosArg θ ϑ α)) (Icc 0 Real.pi) :=
  ContinuousOn.comp (f := cosArg θ ϑ) hf (continuous_cosArg θ ϑ).continuousOn hmem

private lemma shellPotential_and_force_ball {θ₀ ϑ Q : ℝ} (hθ₀ : θ₀ ∈ Icc 0 Real.pi)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (hne : θ₀ ≠ ϑ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ δ > 0, ∃ M M' : ℝ, 0 ≤ M ∧ 0 ≤ M' ∧
      (∀ t ∈ Metric.ball θ₀ δ, ∀ α ∈ Icc 0 Real.pi,
        cosArg t ϑ α ∈ Ioo (-2 : ℝ) 1 ∧
        |nsphereGreenCosDeriv N (cosArg t ϑ α)| ≤ M ∧
        |deriv (nsphereGreenCosDeriv N) (cosArg t ϑ α)| ≤ M') ∧
      (∀ s ∈ Metric.ball θ₀ δ, ContinuousOn (shellForceIntegrand N s ϑ) (Icc 0 Real.pi)) ∧
      (∀ t ∈ Metric.ball θ₀ δ,
        HasDerivAt (fun s ↦ nsphereShellPotentialIntegral s ϑ Q N)
          ((Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
            ∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N t ϑ α) t) ∧
      ContinuousAt (fun θ ↦ nsphereShellForceIntegral θ ϑ Q N) θ₀ := by
  obtain ⟨δ, hδ_pos, b, hb1, hIcc, hIoo⟩ := exists_ball_cosArg_subset hθ₀ hϑ hne
  have hsub : Icc (-1 : ℝ) b ⊆ Ioo (-2 : ℝ) 1 :=
    fun v hv ↦ ⟨by linarith [hv.1], lt_of_le_of_lt hv.2 hb1⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_nsphereGreenCosDeriv hN).mono hsub)
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_deriv_nsphereGreenCosDeriv hN).mono hsub)
  have h0 := hIcc θ₀ (Metric.mem_ball_self hδ_pos) 0 ⟨le_rfl, Real.pi_pos.le⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM _ h0)
  have hM'_nn : 0 ≤ M' := le_trans (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM' _ h0)
  have hBall : ∀ t ∈ Metric.ball θ₀ δ, ∀ α ∈ Icc 0 Real.pi, cosArg t ϑ α ∈ Ioo (-2 : ℝ) 1 ∧
      |nsphereGreenCosDeriv N (cosArg t ϑ α)| ≤ M ∧
      |deriv (nsphereGreenCosDeriv N) (cosArg t ϑ α)| ≤ M' := fun t ht α hα ↦
    ⟨hsub (hIcc t ht α hα), by simpa [Real.norm_eq_abs] using hM _ (hIcc t ht α hα),
      by simpa [Real.norm_eq_abs] using hM' _ (hIcc t ht α hα)⟩
  have hG_cont : ∀ s ∈ Metric.ball θ₀ δ, ContinuousOn (shellForceIntegrand N s ϑ) (Icc 0 Real.pi) :=
    fun s hs ↦ ((continuousOn_comp_cosArg (fun α hα ↦ (hBall s hs α hα).1)
      (continuousOn_nsphereGreenCosDeriv hN)).mul (continuous_cosArgDeriv s ϑ).continuousOn).mul
      (Real.continuous_sin.pow (N - 2)).continuousOn
  have hG_bound : ∀ s ∈ Metric.ball θ₀ δ, ∀ α ∈ Icc 0 Real.pi,
      |shellForceIntegrand N s ϑ α| ≤ M * 2 * 1 := by
    intro s hs α hα
    have hM1 := (hBall s hs α hα).2.1
    have hM2 := abs_cosArgDeriv_le s ϑ α
    have hM3 := abs_sin_pow_le_one hα (N - 2)
    have habs : |shellForceIntegrand N s ϑ α| = |nsphereGreenCosDeriv N (cosArg s ϑ α)| *
        |cosArgDeriv s ϑ α| * |(Real.sin α) ^ (N - 2)| := by
      dsimp only [shellForceIntegrand]; simp only [abs_mul]
    rw [habs]; gcongr
  let F : ℝ → ℝ → ℝ := fun s α ↦ nsphereGreenCos N (cosArg s ϑ α) * (Real.sin α) ^ (N - 2)
  have hF_cont : ∀ s ∈ Metric.ball θ₀ δ, ContinuousOn (F s) (Icc 0 Real.pi) := fun s hs ↦
    (continuousOn_comp_cosArg (fun α hα ↦ (hBall s hs α hα).1)
      fun v hv ↦ (hasDerivAt_nsphereGreenCos hN hv).continuousAt.continuousWithinAt).mul
      (Real.continuous_sin.pow (N - 2)).continuousOn
  have hdiff : ∀ s ∈ Metric.ball θ₀ δ, ∀ α ∈ Icc 0 Real.pi,
      HasDerivAt (F · α) (shellForceIntegrand N s ϑ α) s := fun s hs α hα ↦
    ((hasDerivAt_nsphereGreenCos hN (hBall s hs α hα).1).comp s
      (hasDerivAt_cosArg s ϑ α)).mul_const _
  have hderiv : ∀ t ∈ Metric.ball θ₀ δ, HasDerivAt (fun s ↦ nsphereShellPotentialIntegral s ϑ Q N)
      ((Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
        ∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N t ϑ α) t := by
    intro t ht
    have hparam := intervalIntegral_hasDerivAt_of_const_bound Real.pi_pos.le
      (Metric.isOpen_ball.mem_nhds ht) hF_cont (hG_cont t ht) hG_bound hdiff
    have hev : (fun s ↦ nsphereShellPotentialIntegral s ϑ Q N) =ᶠ[𝓝 t]
        fun s ↦ (Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
          ∫ α in (0 : ℝ)..Real.pi, F s α := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      rw [nsphereShellPotentialIntegral_def]
      exact congrArg _ (integral_nsphereGreenRadial_cosArg_eq hN (hIoo s hs))
    exact (hparam.const_mul _).congr_of_eventuallyEq hev
  have hint_cont : ContinuousAt (fun t ↦ ∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N t ϑ α) θ₀ :=
    intervalIntegral_continuousAt_of_const_bound Real.pi_pos.le
      (Metric.ball_mem_nhds θ₀ hδ_pos) hG_cont hG_bound fun α hα ↦ by
        have hu_mem := (hBall θ₀ (Metric.mem_ball_self hδ_pos) α hα).1
        have hψ : ContinuousAt (fun t ↦ nsphereGreenCosDeriv N (cosArg t ϑ α)) θ₀ :=
          ContinuousAt.comp (f := (cosArg · ϑ α))
            ((continuousOn_nsphereGreenCosDeriv hN).continuousAt (Ioo_mem_nhds hu_mem.1 hu_mem.2))
            (hasDerivAt_cosArg _ ϑ α).continuousAt
        exact (hψ.mul (hasDerivAt_cosArgDeriv _ ϑ α).continuousAt).mul continuousAt_const
  exact ⟨δ, hδ_pos, M, M', hM_nn, hM'_nn, hBall, hG_cont, hderiv,
    (continuousAt_const.mul hint_cont).congr (Filter.EventuallyEq.symm
      (Filter.Eventually.mono (Metric.ball_mem_nhds θ₀ hδ_pos) fun t ht ↦ (hderiv t ht).deriv))⟩

/-- Integral representation of `nsphereShellForceIntegral` for all `θ ∈ [0, π]` with `θ ≠ ϑ`
(`ϑ ∈ (0, π)`, `2 ≤ N`), including both poles `θ = 0` and `θ = π`. -/
theorem nsphereShellForceIntegral_eq {θ ϑ Q : ℝ} (hθ : θ ∈ Icc 0 Real.pi) (hϑ : ϑ ∈ Ioo 0 Real.pi)
    (hne : θ ≠ ϑ) {N : ℕ} (hN : 2 ≤ N) :
    nsphereShellForceIntegral θ ϑ Q N =
      (Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
        ∫ α in (0 : ℝ)..Real.pi,
          nsphereGreenCosDeriv N
            (Real.cos θ * Real.cos ϑ + Real.sin θ * Real.sin ϑ * Real.cos α) *
            (-Real.sin θ * Real.cos ϑ + Real.cos θ * Real.sin ϑ * Real.cos α) *
            (Real.sin α) ^ (N - 2) := by
  obtain ⟨δ, hδ_pos, _, _, _, _, _, _, hderiv, _⟩ :=
    shellPotential_and_force_ball (Q := Q) hθ hϑ hne hN
  exact (hderiv θ (Metric.mem_ball_self hδ_pos)).deriv

private lemma integral_cos_mul_sin_pow_eq_zero (k : ℕ) :
    (∫ α in (0 : ℝ)..Real.pi, Real.cos α * (Real.sin α) ^ k) = 0 := by
  have hrefl := intervalIntegral.integral_comp_sub_left
    (fun α : ℝ ↦ Real.cos α * (Real.sin α) ^ k) Real.pi (a := 0) (b := Real.pi)
  have hneg : (∫ α in (0 : ℝ)..Real.pi, Real.cos (Real.pi - α) * (Real.sin (Real.pi - α)) ^ k) =
      -(∫ α in (0 : ℝ)..Real.pi, Real.cos α * (Real.sin α) ^ k) := by
    simp only [Real.cos_pi_sub, Real.sin_pi_sub, neg_mul, intervalIntegral.integral_neg]
  simp only [sub_self, sub_zero] at hrefl; linarith

private lemma nsphereShellForceIntegral_pole {θ ϑ Q : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (hsin : Real.sin θ = 0) (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ} (hN : 2 ≤ N) :
    nsphereShellForceIntegral θ ϑ Q N = 0 := by
  have hne : θ ≠ ϑ := fun h ↦ by subst h; exact (Real.sin_pos_of_mem_Ioo hϑ).ne' hsin
  rw [nsphereShellForceIntegral_eq hθ hϑ hne hN]
  have hcongr : (∫ α in (0 : ℝ)..Real.pi,
      nsphereGreenCosDeriv N (Real.cos θ * Real.cos ϑ + Real.sin θ * Real.sin ϑ * Real.cos α) *
        (-Real.sin θ * Real.cos ϑ + Real.cos θ * Real.sin ϑ * Real.cos α) *
        (Real.sin α) ^ (N - 2)) =
      (nsphereGreenCosDeriv N (Real.cos θ * Real.cos ϑ) * (Real.cos θ * Real.sin ϑ)) *
        ∫ α in (0 : ℝ)..Real.pi, Real.cos α * (Real.sin α) ^ (N - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext α; simp only [hsin, zero_mul, neg_zero, zero_add, add_zero]; ring
  rw [hcongr, integral_cos_mul_sin_pow_eq_zero (N - 2), mul_zero, mul_zero]

/-- Vanishing of `nsphereShellForceIntegral` at the north Faraday point `θ = 0` (`2 ≤ N`). -/
theorem nsphereShellForceIntegral_zero {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ} (hN : 2 ≤ N) :
    nsphereShellForceIntegral 0 ϑ Q N = 0 :=
  nsphereShellForceIntegral_pole ⟨le_rfl, Real.pi_pos.le⟩ Real.sin_zero hϑ hN

/-- Vanishing of `nsphereShellForceIntegral` at the south Faraday point `θ = π` (`2 ≤ N`). -/
theorem nsphereShellForceIntegral_pi {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ} (hN : 2 ≤ N) :
    nsphereShellForceIntegral Real.pi ϑ Q N = 0 :=
  nsphereShellForceIntegral_pole ⟨Real.pi_pos.le, le_rfl⟩ Real.sin_pi hϑ hN

private lemma continuousAt_nsphereShellForceIntegral {θ₀ ϑ Q : ℝ} (hθ₀ : θ₀ ∈ Icc 0 Real.pi)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (hne : θ₀ ≠ ϑ) {N : ℕ} (hN : 2 ≤ N) :
    ContinuousAt (fun θ ↦ nsphereShellForceIntegral θ ϑ Q N) θ₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcont⟩ :=
    shellPotential_and_force_ball (Q := Q) hθ₀ hϑ hne hN
  exact hcont

/-- `nsphereShellForceIntegral · ϑ Q N` is continuous on `[0, ϑ)` for `ϑ ∈ (0, π)` and `2 ≤ N`. -/
theorem continuousOn_nsphereShellForceIntegral_Ico {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 2 ≤ N) :
    ContinuousOn (fun θ ↦ nsphereShellForceIntegral θ ϑ Q N) (Ico 0 ϑ) := fun _ hθ ↦
  (continuousAt_nsphereShellForceIntegral ⟨hθ.1, le_trans hθ.2.le hϑ.2.le⟩ hϑ hθ.2.ne
    hN).continuousWithinAt

/-- `nsphereShellForceIntegral · ϑ Q N` is continuous on `(ϑ, π]` for `ϑ ∈ (0, π)` and `2 ≤ N`. -/
theorem continuousOn_nsphereShellForceIntegral_Ioc {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 2 ≤ N) :
    ContinuousOn (fun θ ↦ nsphereShellForceIntegral θ ϑ Q N) (Ioc ϑ Real.pi) := fun _ hθ ↦
  (continuousAt_nsphereShellForceIntegral ⟨le_trans hϑ.1.le hθ.1.le, hθ.2⟩ hϑ hθ.1.ne'
    hN).continuousWithinAt

/-! ### Gauss's Law ODE and Headline Proposition (New Shell Theorem) -/

private lemma abs_sub_mul_sq_le {a b c d A B C D : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a * b ^ 2 - c * d| ≤ A * B ^ 2 + C * D := by
  calc |a * b ^ 2 - c * d| ≤ |a * b ^ 2| + |c * d| := abs_sub _ _
    _ = |a| * |b| ^ 2 + |c| * |d| := by simp only [abs_mul, abs_pow]
    _ ≤ A * B ^ 2 + C * D := by gcongr

private lemma hasDerivAt_nsphereShellForceIntegral {ϑ : ℝ} (Q : ℝ) (hϑ : ϑ ∈ Ioo 0 Real.pi)
    {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi) :
    HasDerivAt (fun t ↦ nsphereShellForceIntegral t ϑ Q N)
      ((Q / ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)) *
        ∫ α in (0 : ℝ)..Real.pi,
          (deriv (nsphereGreenCosDeriv N) (cosArg θ ϑ α) * (cosArgDeriv θ ϑ α) ^ 2 -
            nsphereGreenCosDeriv N (cosArg θ ϑ α) * cosArg θ ϑ α) *
            (Real.sin α) ^ (N - 2)) θ := by
  have hθ_icc : θ ∈ Icc 0 Real.pi := by
    rcases hθ with h | h <;> exact ⟨by linarith [h.1, hϑ.1], by linarith [h.2, hϑ.2]⟩
  have hne : θ ≠ ϑ := by rcases hθ with h | h <;> linarith [h.1, h.2]
  obtain ⟨δ, hδ_pos, M, M', hM_nn, hM'_nn, hBall, hG_cont, hderiv, _⟩ :=
    shellPotential_and_force_ball (Q := Q) hθ_icc hϑ hne hN
  have hmemθ : ∀ α ∈ Icc 0 Real.pi, cosArg θ ϑ α ∈ Ioo (-2 : ℝ) 1 :=
    fun α hα ↦ (hBall θ (Metric.mem_ball_self hδ_pos) α hα).1
  have hG'_cont : ContinuousOn (shellForceIntegrand' N θ ϑ) (Icc 0 Real.pi) :=
    (((continuousOn_comp_cosArg hmemθ (continuousOn_deriv_nsphereGreenCosDeriv hN)).mul
      ((continuous_cosArgDeriv θ ϑ).pow 2).continuousOn).sub
      ((continuousOn_comp_cosArg hmemθ (continuousOn_nsphereGreenCosDeriv hN)).mul
        (continuous_cosArg θ ϑ).continuousOn)).mul (Real.continuous_sin.pow (N - 2)).continuousOn
  have hbound : ∀ t ∈ Metric.ball θ δ, ∀ α ∈ Icc 0 Real.pi,
      |shellForceIntegrand' N t ϑ α| ≤ (M' * 2 ^ 2 + M * 1) * 1 := by
    intro t ht α hα
    have hb := hBall t ht α hα
    have hMu : |cosArg t ϑ α| ≤ 1 := abs_le.mpr ⟨neg_one_le_cosArg t ϑ α, hb.1.2.le⟩
    have hM3 := abs_sin_pow_le_one hα (N - 2)
    have hsub := abs_sub_mul_sq_le hM'_nn hM_nn hb.2.2 (abs_cosArgDeriv_le t ϑ α) hb.2.1 hMu
    have habs : |shellForceIntegrand' N t ϑ α| =
        |deriv (nsphereGreenCosDeriv N) (cosArg t ϑ α) * (cosArgDeriv t ϑ α) ^ 2 -
          nsphereGreenCosDeriv N (cosArg t ϑ α) * cosArg t ϑ α| * |(Real.sin α) ^ (N - 2)| := by
      dsimp only [shellForceIntegrand']; simp only [abs_mul]
    rw [habs]; gcongr
  have hdiff : ∀ t ∈ Metric.ball θ δ, ∀ α ∈ Icc 0 Real.pi,
      HasDerivAt (shellForceIntegrand N · ϑ α) (shellForceIntegrand' N t ϑ α) t :=
    fun t ht α hα ↦
      (((differentiableAt_nsphereGreenCosDeriv hN (hBall t ht α hα).1).hasDerivAt.comp
        t (hasDerivAt_cosArg t ϑ α)).mul (hasDerivAt_cosArgDeriv t ϑ α)).mul_const _ |>.congr_deriv
        (by dsimp only [Function.comp_def, shellForceIntegrand']; ring)
  have hparam := intervalIntegral_hasDerivAt_of_const_bound Real.pi_pos.le
    (Metric.ball_mem_nhds θ hδ_pos) hG_cont hG'_cont hbound hdiff
  exact (hparam.const_mul _).congr_of_eventuallyEq
    (Filter.Eventually.mono (Metric.ball_mem_nhds θ hδ_pos) fun t ht ↦ (hderiv t ht).deriv)

/-- For `ϑ ∈ (0, π)` and `2 ≤ N`, `nsphereShellForceIntegral · ϑ Q N` is differentiable on
`(0, ϑ) ∪ (ϑ, π)`. -/
theorem differentiableAt_nsphereShellForceIntegral {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi) :
    DifferentiableAt ℝ (fun t ↦ nsphereShellForceIntegral t ϑ Q N) θ :=
  (hasDerivAt_nsphereShellForceIntegral Q hϑ hN hθ).differentiableAt

private lemma shellForceIntegrand_ode_identity {N : ℕ} (hN : 2 ≤ N) {θ ϑ α : ℝ}
    (hu : cosArg θ ϑ α ∈ Ico (-1 : ℝ) 1) :
    ((N : ℝ) - 1) * Real.cos θ * shellForceIntegrand N θ ϑ α +
      Real.sin θ * shellForceIntegrand' N θ ϑ α +
      (Real.sin θ * (Real.sin ϑ * Real.sin α) ^ 2 *
          deriv (nsphereGreenCosDeriv N) (cosArg θ ϑ α) -
        ((N : ℝ) - 1) * Real.sin ϑ * Real.cos α * nsphereGreenCosDeriv N (cosArg θ ϑ α)) *
        (Real.sin α) ^ (N - 2) =
      -(Metric.unitSphereArea (N + 1))⁻¹ * Real.sin θ * (Real.sin α) ^ (N - 2) := by
  have hode := nsphereGreenCosDeriv_ode hN hu
  have htrig1 : (cosArgDeriv θ ϑ α) ^ 2 + (Real.sin ϑ * Real.sin α) ^ 2 =
      1 - (cosArg θ ϑ α) ^ 2 := by
    dsimp only [cosArg, cosArgDeriv]; ring_nf; simp only [Real.sin_sq]; ring
  have htrig2 : ((N : ℝ) - 1) * Real.cos θ * cosArgDeriv θ ϑ α - Real.sin θ * cosArg θ ϑ α -
      ((N : ℝ) - 1) * Real.sin ϑ * Real.cos α = -(N : ℝ) * Real.sin θ * cosArg θ ϑ α := by
    dsimp only [cosArg, cosArgDeriv]
    linear_combination ((N : ℝ) - 1) * Real.sin ϑ * Real.cos α * Real.sin_sq_add_cos_sq θ
  dsimp only [shellForceIntegrand, shellForceIntegrand']
  linear_combination Real.sin θ * (Real.sin α) ^ (N - 2) * hode +
    Real.sin θ * deriv (nsphereGreenCosDeriv N) (cosArg θ ϑ α) *
      (Real.sin α) ^ (N - 2) * htrig1 +
    nsphereGreenCosDeriv N (cosArg θ ϑ α) * (Real.sin α) ^ (N - 2) * htrig2

/-- Gauss's law ODE for `nsphereShellForceIntegral` on `(0, ϑ) ∪ (ϑ, π)` (`ϑ ∈ (0, π)`, `2 ≤ N`):
`∂_θ (sin^{N-1} θ * F_shell^int(θ, ϑ, Q, N)) = -(Q / A_N) * sin^{N-1} θ`. -/
theorem deriv_sin_pow_mul_nsphereShellForceIntegral {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi) :
    deriv (fun t ↦ (Real.sin t) ^ (N - 1) * nsphereShellForceIntegral t ϑ Q N) θ =
      -(Q / Metric.unitSphereArea (N + 1)) * (Real.sin θ) ^ (N - 1) := by
  have hθ_ioo : θ ∈ Ioo 0 Real.pi := by
    rcases hθ with h | h <;> exact ⟨by linarith [h.1, hϑ.1], by linarith [h.2, hϑ.2]⟩
  have hne : θ ≠ ϑ := by rcases hθ with h | h <;> linarith [h.1, h.2]
  have hNm1 : N - 1 - 1 = N - 2 := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hsin_deriv : HasDerivAt (fun t ↦ (Real.sin t) ^ (N - 1))
      (((N : ℝ) - 1) * (Real.sin θ) ^ (N - 2) * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).fun_pow (N - 1) using 2; simp [hNm1, hcast]
  have hprod : HasDerivAt
      (fun t ↦ (Real.sin t) ^ (N - 1) * nsphereShellForceIntegral t ϑ Q N) _ θ :=
    hsin_deriv.mul (hasDerivAt_nsphereShellForceIntegral Q hϑ hN hθ)
  rw [hprod.deriv]
  have hu_mem : ∀ α ∈ Icc 0 Real.pi, cosArg θ ϑ α ∈ Ico (-1 : ℝ) 1 := by
    obtain ⟨δ, hδ_pos, b, hb1, hIcc, _⟩ :=
      exists_ball_cosArg_subset ⟨hθ_ioo.1.le, hθ_ioo.2.le⟩ hϑ hne
    intro α hα; have hm := hIcc θ (Metric.mem_ball_self hδ_pos) α hα
    exact ⟨hm.1, lt_of_le_of_lt hm.2 hb1⟩
  have hu_mem2 : ∀ α ∈ Icc 0 Real.pi, cosArg θ ϑ α ∈ Ioo (-2 : ℝ) 1 :=
    fun α hα ↦ ⟨by linarith [(hu_mem α hα).1], (hu_mem α hα).2⟩
  let B : ℝ → ℝ := fun α ↦
    -(Real.sin ϑ) * nsphereGreenCosDeriv N (cosArg θ ϑ α) * (Real.sin α) ^ (N - 1)
  let B' : ℝ → ℝ := fun α ↦
    (Real.sin θ * (Real.sin ϑ * Real.sin α) ^ 2 *
        deriv (nsphereGreenCosDeriv N) (cosArg θ ϑ α) -
      ((N : ℝ) - 1) * Real.sin ϑ * Real.cos α * nsphereGreenCosDeriv N (cosArg θ ϑ α)) *
      (Real.sin α) ^ (N - 2)
  have hB_deriv : ∀ α ∈ Set.uIcc 0 Real.pi, HasDerivAt B (B' α) α := by
    intro α hα; rw [Set.uIcc_of_le Real.pi_pos.le] at hα
    have huα : HasDerivAt (cosArg θ ϑ) (-Real.sin θ * Real.sin ϑ * Real.sin α) α :=
      (((Real.hasDerivAt_cos α).const_mul (Real.sin θ * Real.sin ϑ)).const_add
        (Real.cos θ * Real.cos ϑ)).congr_deriv (by ring)
    have hψα := (differentiableAt_nsphereGreenCosDeriv hN (hu_mem2 α hα)).hasDerivAt.comp α huα
    have hsinα : HasDerivAt (fun β ↦ (Real.sin β) ^ (N - 1))
        (((N : ℝ) - 1) * (Real.sin α) ^ (N - 2) * Real.cos α) α := by
      convert (Real.hasDerivAt_sin α).fun_pow (N - 1) using 2; simp [hNm1, hcast]
    refine ((hψα.const_mul (-(Real.sin ϑ))).mul hsinα).congr_deriv ?_
    have hpow_sin : (Real.sin α) ^ (N - 1) = (Real.sin α) ^ (N - 2) * Real.sin α := by
      rw [← pow_succ, show (N - 2 : ℕ) + 1 = N - 1 by omega]
    dsimp only [Function.comp_def, B']; rw [hpow_sin]; ring
  have hψ_cont := continuousOn_comp_cosArg hu_mem2 (continuousOn_nsphereGreenCosDeriv hN)
  have hψ'_cont := continuousOn_comp_cosArg hu_mem2 (continuousOn_deriv_nsphereGreenCosDeriv hN)
  have hB'_cont : ContinuousOn B' (Icc 0 Real.pi) :=
    (((by fun_prop : Continuous
        (fun α : ℝ ↦ Real.sin θ * (Real.sin ϑ * Real.sin α) ^ 2)).continuousOn.mul hψ'_cont).sub
      ((by fun_prop : Continuous
        (fun α : ℝ ↦ ((N : ℝ) - 1) * Real.sin ϑ * Real.cos α)).continuousOn.mul hψ_cont)).mul
      (Real.continuous_sin.pow (N - 2)).continuousOn
  have hB_int : (∫ α in (0 : ℝ)..Real.pi, B' α) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv
      (hB'_cont.intervalIntegrable_of_Icc Real.pi_pos.le)]
    simp [B, zero_pow (by omega : N - 1 ≠ 0)]
  rw [nsphereShellForceIntegral_eq (Q := Q) ⟨hθ_ioo.1.le, hθ_ioo.2.le⟩ hϑ hne hN]
  set C_N : ℝ := ∫ α in (0 : ℝ)..Real.pi, (Real.sin α) ^ (N - 2)
  have hCN_ne : C_N ≠ 0 := (sin_pow_sub_two_integral_pos N).ne'
  have hg₁_int : IntervalIntegrable (shellForceIntegrand N θ ϑ) volume 0 Real.pi :=
    ((hψ_cont.mul (continuous_cosArgDeriv θ ϑ).continuousOn).mul
      (Real.continuous_sin.pow (N - 2)).continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
  have hg₂_int : IntervalIntegrable (shellForceIntegrand' N θ ϑ) volume 0 Real.pi :=
    (((hψ'_cont.mul ((continuous_cosArgDeriv θ ϑ).pow 2).continuousOn).sub
      (hψ_cont.mul (continuous_cosArg θ ϑ).continuousOn)).mul
      (Real.continuous_sin.pow (N - 2)).continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
  have hcomb : ((N : ℝ) - 1) * Real.cos θ *
        (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N θ ϑ α) +
      Real.sin θ * (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand' N θ ϑ α) =
      -(Metric.unitSphereArea (N + 1))⁻¹ * Real.sin θ * C_N := by
    have hadd0 : ((N : ℝ) - 1) * Real.cos θ *
          (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N θ ϑ α) +
        Real.sin θ * (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand' N θ ϑ α) =
        ((N : ℝ) - 1) * Real.cos θ *
          (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N θ ϑ α) +
        Real.sin θ * (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand' N θ ϑ α) +
        ∫ α in (0 : ℝ)..Real.pi, B' α := by rw [hB_int, add_zero]
    rw [hadd0, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hg₁_int.const_mul _) (hg₂_int.const_mul _),
      ← intervalIntegral.integral_add ((hg₁_int.const_mul _).add (hg₂_int.const_mul _))
        (hB'_cont.intervalIntegrable_of_Icc Real.pi_pos.le)]
    have hcongr : (∫ α in (0 : ℝ)..Real.pi,
        (((N : ℝ) - 1) * Real.cos θ * shellForceIntegrand N θ ϑ α +
          Real.sin θ * shellForceIntegrand' N θ ϑ α) + B' α) =
        ∫ α in (0 : ℝ)..Real.pi,
          -(Metric.unitSphereArea (N + 1))⁻¹ * Real.sin θ * (Real.sin α) ^ (N - 2) :=
      intervalIntegral.integral_congr fun α hα ↦
        shellForceIntegrand_ode_identity hN (hu_mem α (Set.uIcc_of_le Real.pi_pos.le ▸ hα))
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hpow_θ : (Real.sin θ) ^ (N - 1) = (Real.sin θ) ^ (N - 2) * Real.sin θ := by
    rw [← pow_succ, show (N - 2 : ℕ) + 1 = N - 1 by omega]
  change ((N : ℝ) - 1) * (Real.sin θ) ^ (N - 2) * Real.cos θ *
      ((Q / C_N) * ∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N θ ϑ α) +
      (Real.sin θ) ^ (N - 1) * ((Q / C_N) * ∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand' N θ ϑ α) =
    -(Q / Metric.unitSphereArea (N + 1)) * (Real.sin θ) ^ (N - 1)
  calc _ = (Q / C_N) * (Real.sin θ) ^ (N - 2) *
          (((N : ℝ) - 1) * Real.cos θ *
            (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand N θ ϑ α) +
            Real.sin θ * (∫ α in (0 : ℝ)..Real.pi, shellForceIntegrand' N θ ϑ α)) := by
          rw [hpow_θ]; ring
    _ = (Q / C_N) * (Real.sin θ) ^ (N - 2) *
          (-(Metric.unitSphereArea (N + 1))⁻¹ * Real.sin θ * C_N) := by rw [hcomb]
    _ = -(Q / Metric.unitSphereArea (N + 1)) * ((Real.sin θ) ^ (N - 2) * Real.sin θ) := by
          field_simp [hCN_ne]
    _ = -(Q / Metric.unitSphereArea (N + 1)) * (Real.sin θ) ^ (N - 1) := by rw [← hpow_θ]

/-- Identification of the `S_{N-1}`-shell superposition force `nsphereShellForceIntegral` with
`nsphereShellForce` on `(0, ϑ) ∪ (ϑ, π)` (`ϑ ∈ (0, π)`, `2 ≤ N`) via Gauss's law uniqueness. -/
theorem nsphereShellForceIntegral_eq_nsphereShellForce {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi)
    {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi) :
    nsphereShellForceIntegral θ ϑ Q N = nsphereShellForce θ ϑ Q N := by
  have hcont_sin : Continuous (fun t : ℝ ↦ (Real.sin t) ^ (N - 1)) :=
    Real.continuous_sin.pow (N - 1)
  have hne0 : N - 1 ≠ 0 := by omega
  refine nsphereShellForce_unique_of_gauss_law hϑ (by omega)
    (fun t ht ↦ differentiableAt_nsphereShellForceIntegral hϑ hN (Or.inl ht))
    (fun t ht ↦ differentiableAt_nsphereShellForceIntegral hϑ hN (Or.inr ht))
    (fun t ht ↦ deriv_sin_pow_mul_nsphereShellForceIntegral hϑ hN (Or.inl ht))
    (fun t ht ↦ deriv_sin_pow_mul_nsphereShellForceIntegral hϑ hN (Or.inr ht)) ?_ ?_ θ hθ
  · have ht : Tendsto (fun t ↦ nsphereShellForceIntegral t ϑ Q N) (𝓝[Ico 0 ϑ] 0)
        (𝓝 (nsphereShellForceIntegral 0 ϑ Q N)) :=
      (continuousOn_nsphereShellForceIntegral_Ico hϑ hN 0 ⟨le_rfl, hϑ.1⟩).tendsto
    rw [nsphereShellForceIntegral_zero hϑ hN] at ht
    simpa [zero_pow hne0] using ((hcont_sin.tendsto 0).mono_left nhdsWithin_le_nhds).mul
      (ht.mono_left ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hϑ.1)).trans
        (nhdsWithin_mono 0 Ioo_subset_Ico_self)))
  · have ht : Tendsto (fun t ↦ nsphereShellForceIntegral t ϑ Q N) (𝓝[Ioc ϑ Real.pi] Real.pi)
        (𝓝 (nsphereShellForceIntegral Real.pi ϑ Q N)) :=
      (continuousOn_nsphereShellForceIntegral_Ioc hϑ hN Real.pi ⟨hϑ.2, le_rfl⟩).tendsto
    rw [nsphereShellForceIntegral_pi hϑ hN] at ht
    simpa [zero_pow hne0] using ((hcont_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds).mul
      (ht.mono_left ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hϑ.2)).trans
        (nhdsWithin_mono Real.pi Ioo_subset_Ioc_self)))

/-- **Proposition (New Shell Theorem)** (lines 251–256): for `2 ≤ N`, `0 < R`, `ϑ ∈ (0, π)`, and
any test particle `p ∈ S_N(R) \ (latitudeSubsphere R u ϑ ∪ {northFaradayPoint, southFaradayPoint})`,
the radial force exerted by the uniform `S_{N-1}` shell Green-function superposition integral of
total charge `Q` at latitude `ϑ` equals the radial force exerted by a point charge `Q` relocated to
`opposingFaradayPoint R u ϑ p`. -/
theorem new_shell_theorem {R ϑ Q : ℝ} (hR : 0 < R) (hϑ : ϑ ∈ Ioo 0 Real.pi) {N : ℕ}
    (hN : 2 ≤ N) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∉ latitudeSubsphere R u ϑ)
    (hpN : p ≠ northFaradayPoint hR.le u)
    (hpS : p ≠ southFaradayPoint hR.le u) :
    nsphereShellForceIntegral
        (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R) ϑ Q N =
      pointChargePolarForce
        (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R)
        (Metric.sphericalDist R (northFaradayPoint hR.le u)
          (opposingFaradayPoint hR.le u ϑ p) / R) Q N := by
  set θ : ℝ := Metric.sphericalDist R (northFaradayPoint hR.le u) p / R
  have hθ_pos : 0 < θ := by
    by_contra! hle
    have hθ0 : θ = 0 := le_antisymm hle (div_nonneg (Metric.sphericalDist_nonneg hR.le _ _) hR.le)
    exact hpN ((Metric.sphericalDist_eq_zero_iff hR _ _).mp (by simpa [θ, hR.ne'] using hθ0)).symm
  have hθ_lt_pi : θ < Real.pi := by
    by_contra! hge
    have hang_pi : InnerProductGeometry.angle (R • (u : EuclideanSpace ℝ (Fin (N + 1))))
        (p : EuclideanSpace ℝ (Fin (N + 1))) = Real.pi := by
      have hθ_le : θ ≤ Real.pi :=
        (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact Metric.sphericalDist_le_mul_pi hR.le _ _)
      simpa [θ, Metric.sphericalDist_apply, northFaradayPoint_coe, hR.ne'] using
        le_antisymm hθ_le hge
    rcases (InnerProductGeometry.angle_eq_pi_iff.mp hang_pi).2 with ⟨c, hc_neg, hp_smul⟩
    have hnorm : ‖c • (R • (u : EuclideanSpace ℝ (Fin (N + 1))))‖ = R :=
      hp_smul ▸ mem_sphere_zero_iff_norm.mp p.2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2,
      mul_one, Real.norm_eq_abs, abs_of_neg hc_neg] at hnorm
    exact hpS (Subtype.ext (by
      rw [hp_smul, (by nlinarith : c = -1), southFaradayPoint_coe, neg_one_smul, ← neg_smul]))
  have hp_mem : p ∈ northernSphericalCap R u ϑ ∪ southernSphericalCap R u ϑ := by
    rw [northernSphericalCap_union_southernSphericalCap]; exact hp
  have hθ_mem : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi := by
    rcases hp_mem with hpN_cap | hpS_cap
    · exact Or.inl ⟨hθ_pos, sphericalDist_northFaradayPoint_lt_of_mem_northernSphericalCap
        hR hϑ hpN_cap⟩
    · exact Or.inr ⟨sphericalDist_northFaradayPoint_gt_of_mem_southernSphericalCap
        hR hϑ hpS_cap, hθ_lt_pi⟩
  rw [nsphereShellForceIntegral_eq_nsphereShellForce hϑ hN hθ_mem,
    nsphereShellForce_eq_opposing_pointCharge hR hϑ u hp]

/-- Lines 234–237: For `2 ≤ N`, `0 < R`, `ϑ ∈ (0, π)`, and nonzero charge `Q ≠ 0`, a test particle
`p ∈ S_N(R) \ latitudeSubsphere R u ϑ` experiences zero radial shell superposition force if and
only if `p` is one of the two antipodal Faraday points (`northFaradayPoint` or
`southFaradayPoint`). -/
theorem nsphereShellForceIntegral_eq_zero_iff_faradayPoint {R ϑ Q : ℝ} (hR : 0 < R)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (hQ : Q ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R}
    (hp : p ∉ latitudeSubsphere R u ϑ) :
    nsphereShellForceIntegral
        (Metric.sphericalDist R (northFaradayPoint hR.le u) p / R) ϑ Q N = 0 ↔
      p = northFaradayPoint hR.le u ∨ p = southFaradayPoint hR.le u := by
  constructor
  · intro hf0
    by_contra! hne
    rcases hne with ⟨hpN, hpS⟩
    have hnew := new_shell_theorem (Q := Q) hR hϑ hN u hp hpN hpS
    rw [← nsphereShellForce_eq_opposing_pointCharge hR hϑ u hp] at hnew
    set θ : ℝ := Metric.sphericalDist R (northFaradayPoint hR.le u) p / R
    have hθ_pos : 0 < θ := by
      by_contra! hle
      have hθ0 : θ = 0 :=
        le_antisymm hle (div_nonneg (Metric.sphericalDist_nonneg hR.le _ _) hR.le)
      exact hpN ((Metric.sphericalDist_eq_zero_iff hR _ _).mp (by simpa [θ, hR.ne'] using hθ0)).symm
    have hθ_lt_pi : θ < Real.pi := by
      by_contra! hge
      have hang_pi : InnerProductGeometry.angle (R • (u : EuclideanSpace ℝ (Fin (N + 1))))
          (p : EuclideanSpace ℝ (Fin (N + 1))) = Real.pi := by
        have hθ_le : θ ≤ Real.pi :=
          (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact Metric.sphericalDist_le_mul_pi hR.le _ _)
        simpa [θ, Metric.sphericalDist_apply, northFaradayPoint_coe, hR.ne'] using
          le_antisymm hθ_le hge
      rcases (InnerProductGeometry.angle_eq_pi_iff.mp hang_pi).2 with ⟨c, hc_neg, hp_smul⟩
      have hnorm : ‖c • (R • (u : EuclideanSpace ℝ (Fin (N + 1))))‖ = R :=
        hp_smul ▸ mem_sphere_zero_iff_norm.mp p.2
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp u.2,
        mul_one, Real.norm_eq_abs, abs_of_neg hc_neg] at hnorm
      exact hpS (Subtype.ext (by
        rw [hp_smul, (by nlinarith : c = -1), southFaradayPoint_coe, neg_one_smul, ← neg_smul]))
    have hp_mem : p ∈ northernSphericalCap R u ϑ ∪ southernSphericalCap R u ϑ := by
      rw [northernSphericalCap_union_southernSphericalCap]; exact hp
    have hθ_mem : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi := by
      rcases hp_mem with hpN_cap | hpS_cap
      · exact Or.inl ⟨hθ_pos, sphericalDist_northFaradayPoint_lt_of_mem_northernSphericalCap
          hR hϑ hpN_cap⟩
      · exact Or.inr ⟨sphericalDist_northFaradayPoint_gt_of_mem_southernSphericalCap
          hR hϑ hpS_cap, hθ_lt_pi⟩
    exact nsphereShellForce_ne_zero_of_mem_Ioo hϑ hQ (by omega) hθ_mem (hnew.symm.trans hf0)
  · rintro (rfl | rfl)
    · rw [Metric.sphericalDist_self hR.le, zero_div, nsphereShellForceIntegral_zero hϑ hN]
    · rw [sphericalDist_northFaradayPoint_southFaradayPoint hR u, mul_div_cancel_left₀ _ hR.ne',
        nsphereShellForceIntegral_pi hϑ hN]

private lemma arcsin_div_mem_Ioo {x R : ℝ} (hx : 0 < x) (hxR : x < R) :
    Real.arcsin (x / R) ∈ Ioo 0 Real.pi :=
  ⟨Real.arcsin_pos.mpr (div_pos hx (by linarith)),
    lt_of_le_of_lt (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos])⟩

private lemma arcsin_div_lt_arcsin_div {x y R : ℝ} (hx : 0 < x) (hxy : x < y) (hyR : y < R) :
    Real.arcsin (x / R) < Real.arcsin (y / R) := by
  have hR : 0 < R := by linarith
  exact Real.strictMonoOn_arcsin ⟨by nlinarith [div_pos hx hR], (div_le_one hR).mpr (by linarith)⟩
    ⟨by nlinarith [div_pos (by linarith : 0 < y) hR], (div_le_one hR).mpr hyR.le⟩
    (div_lt_div_of_pos_right hxy hR)

/-- **Euclidean Space Shell Theorem — Interior (`0 < r < r₀`)** (lines 269–277) directly for
`nsphereShellForceIntegral` (`2 ≤ N`). -/
theorem tendsto_euclidean_shell_force_interior_integral {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (Q : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Tendsto
      (fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForceIntegral (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N)
      atTop (𝓝 0) := by
  have hev : (fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForceIntegral (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N) =ᶠ[atTop]
      fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N := by
    filter_upwards [eventually_gt_atTop r₀] with R hR
    rw [nsphereShellForceIntegral_eq_nsphereShellForce (arcsin_div_mem_Ioo (by linarith) hR) hN
      (Or.inl ⟨(arcsin_div_mem_Ioo hr (by linarith)).1, arcsin_div_lt_arcsin_div hr hrr₀ hR⟩)]
  exact (Filter.tendsto_congr' hev).mpr
    (tendsto_euclidean_shell_force_interior hr hrr₀ Q (by omega))

/-- **Euclidean Space Shell Theorem — Exterior (`0 < r₀ < r`)** (lines 266–269, 275–277) directly
for `nsphereShellForceIntegral` (`2 ≤ N`). -/
theorem tendsto_euclidean_shell_force_exterior_integral {r r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (Q : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Tendsto
      (fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForceIntegral (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N)
      atTop (𝓝 (Q / (Metric.unitSphereArea N * r ^ (N - 1)))) := by
  have hev : (fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForceIntegral (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N) =ᶠ[atTop]
      fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N := by
    filter_upwards [eventually_gt_atTop r] with R hR
    rw [nsphereShellForceIntegral_eq_nsphereShellForce (arcsin_div_mem_Ioo hr₀ (by linarith)) hN
      (Or.inr ⟨arcsin_div_lt_arcsin_div hr₀ hr₀r hR, (arcsin_div_mem_Ioo (by linarith) hR).2⟩)]
  exact (Filter.tendsto_congr' hev).mpr
    (tendsto_euclidean_shell_force_exterior hr₀ hr₀r Q (by omega))

end Papers.arxiv_2211_08236
